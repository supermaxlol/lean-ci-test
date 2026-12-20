/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GridCapacityInvestment

/-!
# Choosing hardware, energy, cooling and network together (Stage 1136)

Stage 1125 let owners choose hardware with the other inputs fixed. Here an operator chooses all
inputs at once.

Setting: inputs `k` with requirements `a k > 0` per unit of compute and prices `q k ≥ 0` (for a
capacity, its holding cost, as in Stages 1125 and 1134). A plan `(Q, X)` is feasible when
`a k Q ≤ X k` for every `k`; this is `Q ≤ min_k X k / a k`, Stage 205's technology. Demand caps
output at `D ≥ 0`. Compute sells at `p`. Unit cost is `c = Σ q k a k`.

* `cost_bound`: a feasible plan costs at least `c Q`.
* `joint_optimal`: when `c ≤ p`, the plan `Q = D`, `X k = a k D` maximises profit
  `p Q - Σ q k X k` among feasible plans with `Q ≤ D`.
* `joint_unique`: when every price is positive and `c < p`, it is the only optimal plan: every
  input is bought in exact proportion and none is left idle.
* `no_production` (NEGATIVE): when `p ≤ c`, producing nothing is optimal.
* `nonbinding_no_return` (NEGATIVE): adding `ε > 0` to an input `k0` while another input `j`
  binds leaves the largest feasible output at `X j / a j` and costs `q k0 ε`. A non-binding
  input has zero marginal product.
* `long_run_price`: with these unit costs the market price is `c` and output is `M / c`
  (Stage 1133). At the optimum every input binds, so no input earns Stage 1135's bottleneck
  rent in the long run.

**Built on.** Stage 1125 (`hardware_optimal`, one input), Stage 1133 (`long_run_iff`),
Stage 1134 (energy at its unit cost), Stage 1135 (`slack_free`, `unique_bottleneck`),
Stage 205 (the `min` technology).

**Status: PROVED. Stated minimum technology, given input prices and demand cap. No bottleneck rent result is proved.
prices are the inputs' holding costs.

**Not claimed.** Substitution between inputs. Any number about real data centres.
-/

namespace JointComputeFactorChoice

open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι] {a q X : ι → ℝ} {Q D p : ℝ}

def Feasible (a : ι → ℝ) (Q : ℝ) (X : ι → ℝ) : Prop := ∀ k, a k * Q ≤ X k

def profit (p : ℝ) (q : ι → ℝ) (Q : ℝ) (X : ι → ℝ) : ℝ := p * Q - ∑ k, q k * X k

def unitCost (q a : ι → ℝ) : ℝ := ∑ k, q k * a k

/-- **A feasible plan costs at least `c Q`.** -/
theorem cost_bound (hq : ∀ k, 0 ≤ q k) (hF : Feasible a Q X) :
    unitCost q a * Q ≤ ∑ k, q k * X k := by
  unfold unitCost; rw [sum_mul]
  exact sum_le_sum fun k _ => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hF k) (hq k)

theorem profit_prop (D : ℝ) : profit p q D (fun k => a k * D) = (p - unitCost q a) * D := by
  unfold profit unitCost; rw [sub_mul, sum_mul]; congr 1; exact sum_congr rfl fun k _ => by ring

/-- **The proportional plan is optimal.** -/
theorem joint_optimal (hq : ∀ k, 0 ≤ q k) (hc : unitCost q a ≤ p)
    (hF : Feasible a Q X) (hQD : Q ≤ D) :
    profit p q Q X ≤ profit p q D (fun k => a k * D) := by
  rw [profit_prop]
  have := cost_bound hq hF
  unfold profit
  nlinarith [mul_le_mul_of_nonneg_left hQD (sub_nonneg.2 hc)]

/-- **It is the only optimal plan.** -/
theorem joint_unique (hq : ∀ k, 0 < q k) (hc : unitCost q a < p)
    (hF : Feasible a Q X) (hQD : Q ≤ D)
    (heq : profit p q Q X = profit p q D (fun k => a k * D)) :
    Q = D ∧ ∀ k, X k = a k * D := by
  have hcost := cost_bound (fun k => (hq k).le) hF
  rw [profit_prop] at heq
  unfold profit at heq
  have hQD' : Q = D := by
    by_contra hne
    have hlt : Q < D := lt_of_le_of_ne hQD hne
    nlinarith [mul_lt_mul_of_pos_left hlt (sub_pos.2 hc)]
  refine ⟨hQD', fun k => ?_⟩
  subst hQD'
  have hsum : ∑ j, q j * X j = ∑ j, q j * (a j * Q) := by
    unfold unitCost at heq
    have : ∑ j, q j * (a j * Q) = (∑ j, q j * a j) * Q := by
      rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
    rw [this]; linarith
  have hle : ∀ j ∈ univ, q j * (a j * Q) ≤ q j * X j := fun j _ =>
    mul_le_mul_of_nonneg_left (hF j) (hq j).le
  have := (sum_eq_sum_iff_of_le hle).1 hsum.symm k (mem_univ k)
  exact (mul_left_cancel₀ (hq k).ne' this).symm

/-- **NEGATIVE: when cost exceeds price, produce nothing.** -/
theorem no_production (hq : ∀ k, 0 ≤ q k) (hc : p ≤ unitCost q a) (hF : Feasible a Q X)
    (hQ : 0 ≤ Q) : profit p q Q X ≤ profit p q 0 (fun _ => 0) := by
  have := cost_bound hq hF
  unfold profit; simp
  nlinarith

/-- **NEGATIVE: a non-binding input has zero marginal product.** -/
theorem nonbinding_no_return [DecidableEq ι] {j k0 : ι} (hjk : j ≠ k0) (ha : 0 < a j) {ε : ℝ}
    (Q' : ℝ) (hF : Feasible a Q' (Function.update X k0 (X k0 + ε))) :
    Q' ≤ X j / a j ∧
      ∑ k, q k * Function.update X k0 (X k0 + ε) k = ∑ k, q k * X k + q k0 * ε := by
  constructor
  · have := hF j
    rw [Function.update_of_ne hjk] at this
    rw [le_div_iff₀ ha]; linarith
  · have e : ∀ k, q k * Function.update X k0 (X k0 + ε) k =
        q k * X k + if k = k0 then q k0 * ε else 0 := by
      intro k
      by_cases h : k = k0
      · subst h; simp; ring
      · simp [h]
    simp_rw [e, sum_add_distrib]; simp

/-- **The long-run price is the unit cost.** -/
theorem long_run_price {M p Q : ℝ} (hc : 0 < unitCost q a) (hM : 0 < M) :
    ComputeDemandClearing.LongRunEq (unitCost q a) M p Q ↔
      p = unitCost q a ∧ Q = M / unitCost q a :=
  ComputeDemandClearing.long_run_iff hc hM

end JointComputeFactorChoice

#print axioms JointComputeFactorChoice.cost_bound
#print axioms JointComputeFactorChoice.joint_optimal
#print axioms JointComputeFactorChoice.joint_unique
#print axioms JointComputeFactorChoice.no_production
#print axioms JointComputeFactorChoice.nonbinding_no_return
#print axioms JointComputeFactorChoice.long_run_price
