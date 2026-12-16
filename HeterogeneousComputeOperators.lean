/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeIndustryGE
import JointComputeFactorChoice
import ComputeAssetRegister

/-!
# Heterogeneous compute operators (Stage 1153)

Stage 1137 has many operators but one technology: every operator faces the same input
requirements `a k`, the same unit cost, and no capacity limit, so any demand split clears
and `split_free` records that the split is not pinned. Stage 1148 gives each operator a
dated physical register, but no technology or cost structure. This stage removes the
identical-technology assumption and nothing else.

Each operator `j` has its own input requirements `a j k` (lower is more productive in
input `k`; a scalar productivity `θ j` with `a j k = a₀ k / θ j` is the proportional
special case, `proportional_productivity`), its own dated capacity `cap j t` bounded by
its serviceable register stock, and hence its own unit cost `c j = ∑ k, q k * a j k` at
common input prices `q`. Requirements are not dated; capacity is, because the register
is. Technology change over time is obsolescence and replacement territory (1138/1150).

**Supplied:** the operator and input sets, the requirement matrix, common input prices,
dated capacities with the register bound, and the output price and allocations where
stated. **Derived:** per-operator unit costs and their order, feasible sets, the
cost-minimising frontier with uniqueness, supply regimes at a common price, capacity
rent, aggregate cost and input accounting, cost bounds for any allocation, the
merit-order inclusion, and the identical-technology recovery of Stage 1137.

* `frontier_cost`, `frontier_unique`: output `Q` within capacity costs at least
  `c j * Q` in inputs, attained only by the proportional plan `X k = a j k * Q`
  (Stage 1136 `cost_bound`/`joint_unique` at `a := a j`).
* `supply_regimes`, `supply_strict`: at price `p` the operator produces at capacity if
  `c j < p` (capacity binds, positive margin on every unit — a regime Stages 1136/1137
  cannot state, having no capacity bound), nothing if `p < c j`, and anything within
  capacity at zero frontier profit if `p = c j`.
* `capacity_rent`: in the binding regime the operator earns `(p - c j) * cap j t`, and
  relaxing capacity by `ε` adds exactly `(p - c j) * ε` to frontier profit; at
  `p ≤ c j` relaxing capacity adds nothing to maximal profit. This names the scarcity
  rent Stage 1137's zero-profit result assumes away; allocating it is Stage 1154/1160.
* `aggregate_cost`: total frontier cost `∑ j, c j * Q j` equals the input bill
  `∑ k, q k * (∑ j, a j k * Q j)`. Unlike Stage 1137, `a j k` does not factor out of
  the sum over operators; who produces matters for input use.
* `cost_order_bounds`: total cost lies between `cmin * Qtot` and `cmax * Qtot`, strictly
  inside when a cheaper-than-`cmax` operator produces a positive amount.
* `cheaper_operator_dominates`: at a price above `c j` and below `c j'`, operator `j`
  produces at capacity in every maximising plan and `j'` produces nothing at a profit;
  positive production at non-negative profit requires `c j ≤ p`. The merit-order shape
  Stage 1154 formalises as dispatch; demand does not appear here.
* `identical_recovers_1137`: one technology and non-binding capacities recover Stage
  1137 exactly — `outputs_clear`, `inputs_clear`, `zero_profits` — so Stage 1137 is the
  identical-technology, non-binding-capacity special case. Its silence on capacity is
  the honest price of the recovery.
* `equal_cost_split_free` (NEGATIVE): equal costs with arbitrary heterogeneous
  capacities still do not pin the split; any two feasible allocations with the same
  total output have the same total cost. Capacity heterogeneity alone does not remove
  Stage 1137's indeterminacy.
* `cheapest_cannot_serve_all` (NEGATIVE): if the cheapest operator's capacity is below
  required total output, some other operator must produce and total cost is strictly
  above `c j₀ * Qtot`. Industry cost is not `min_j c j * Qtot` once capacity binds.
  Together the two negatives are why Stage 1154 is a dispatch problem, not a sort.
* `register_capacity_consistency`: capacities bounded by the register's serviceable
  stock aggregate to at most `Kreg t`, and no feasible allocation exceeds it; the
  capacities here are the same hardware Stage 1147 accumulates and Stage 1148 registers.

**Built on:** Stage 1136 (`cost_bound`, `joint_unique`, `joint_optimal`, `profit_prop`,
`no_production`, cited by name at `a := a j`), Stage 1137 (recovered, not restated),
Stage 1148 (`Register.serviceable`, `Register.Valid`, `Register.Kreg`).

**Status: PARTIAL.** The operator technology, frontier, regimes and bounds are exact
for the stated requirements, prices and capacities, but prices are given, capacities
are inherited from the register, and no allocation, clearing or entry is derived.

**Not claimed:** dispatch (1154), market clearing or price formation (1155), entry or
exit (1157), strategic behaviour (1158), rationing (1159), tied-rent allocation (1160),
capacity investment choice (1163), ownership of capacity rent, real-economy numbers.
-/

namespace HeterogeneousComputeOperators

open scoped BigOperators
open Finset JointComputeFactorChoice

variable {J ι : Type*} [Fintype J] [Fintype ι]
variable {a : J → ι → ℝ} {q : ι → ℝ} {cap : J → ℕ → ℝ}

/-- Operator `j`'s unit cost at common input prices. -/
def unitCostOp (q : ι → ℝ) (a : J → ι → ℝ) (j : J) : ℝ :=
  JointComputeFactorChoice.unitCost q (a j)

/-- Operator `j`'s feasible set at date `t`: output within capacity, inputs covering
its own requirements. -/
def FeasibleOp (a : J → ι → ℝ) (cap : J → ℕ → ℝ)
    (j : J) (t : ℕ) (Q : ℝ) (X : ι → ℝ) : Prop :=
  0 ≤ Q ∧ Q ≤ cap j t ∧ JointComputeFactorChoice.Feasible (a j) Q X

omit [Fintype J] in
/-- **The frontier is cheapest.** Feasible output `Q` costs at least `c j * Q`. -/
theorem frontier_cost (hq : ∀ k, 0 ≤ q k) {j : J} {t : ℕ} {Q : ℝ} {X : ι → ℝ}
    (hF : FeasibleOp a cap j t Q X) :
    unitCostOp q a j * Q ≤ ∑ k, q k * X k :=
  JointComputeFactorChoice.cost_bound hq hF.2.2

omit [Fintype J] in
/-- **The frontier plan is the only cheapest plan** (strict input prices). -/
theorem frontier_unique (hq : ∀ k, 0 < q k) {j : J} {t : ℕ} {Q : ℝ} {X : ι → ℝ}
    (hF : FeasibleOp a cap j t Q X)
    (heq : ∑ k, q k * X k = unitCostOp q a j * Q) :
    ∀ k, X k = a j k * Q := by
  have h := JointComputeFactorChoice.joint_unique (a := a j) (q := q)
    (p := unitCostOp q a j + 1) (Q := Q) (D := Q) (X := X) hq (by simp [unitCostOp])
    hF.2.2 le_rfl ?_
  · exact h.2
  · rw [JointComputeFactorChoice.profit_prop]
    unfold JointComputeFactorChoice.profit unitCostOp at *
    linarith

omit [Fintype J] in
/-- **Supply regimes at a common price.** Capacity binds above cost, shutdown below
cost, indifference at cost. -/
theorem supply_regimes (hq : ∀ k, 0 ≤ q k) {p : ℝ} {j : J} {t : ℕ} {Q : ℝ}
    {X : ι → ℝ} (hF : FeasibleOp a cap j t Q X) :
    (unitCostOp q a j < p →
      JointComputeFactorChoice.profit p q Q X ≤
        JointComputeFactorChoice.profit p q (cap j t) (fun k => a j k * cap j t)) ∧
    (p < unitCostOp q a j →
      JointComputeFactorChoice.profit p q Q X ≤
        JointComputeFactorChoice.profit p q 0 (fun _ => 0)) ∧
    (p = unitCostOp q a j →
      JointComputeFactorChoice.profit p q Q X ≤ 0) := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · exact JointComputeFactorChoice.joint_optimal hq hc.le hF.2.2 hF.2.1
  · exact JointComputeFactorChoice.no_production hq hc.le hF.2.2 hF.1
  · have h := frontier_cost hq hF
    unfold JointComputeFactorChoice.profit
    rw [← hc] at h
    linarith

omit [Fintype J] in
/-- **The regimes are strict off the optimum.** Below capacity is strictly worse when
price exceeds cost; positive output is strictly loss-making below cost. -/
theorem supply_strict (hq : ∀ k, 0 ≤ q k) {p : ℝ} {j : J} {t : ℕ} {Q : ℝ}
    {X : ι → ℝ} (hF : FeasibleOp a cap j t Q X) :
    (unitCostOp q a j < p → Q < cap j t →
      JointComputeFactorChoice.profit p q Q X <
        JointComputeFactorChoice.profit p q (cap j t) (fun k => a j k * cap j t)) ∧
    (p < unitCostOp q a j → 0 < Q →
      JointComputeFactorChoice.profit p q Q X < 0) := by
  constructor
  · intro hc hQ
    have h := frontier_cost hq hF
    rw [JointComputeFactorChoice.profit_prop]
    unfold JointComputeFactorChoice.profit unitCostOp at *
    nlinarith [mul_lt_mul_of_pos_left hQ (sub_pos.2 hc)]
  · intro hc hQ
    have h := frontier_cost hq hF
    unfold JointComputeFactorChoice.profit
    nlinarith [mul_pos (sub_pos.2 hc) hQ]

omit [Fintype J] in
/-- **Capacity rent.** In the binding regime the operator earns `(p - c j) * cap j t`,
and relaxing capacity by `ε ≥ 0` adds exactly `(p - c j) * ε` to frontier profit; at
`p ≤ c j` no feasible plan beats zero, so extra capacity is worth nothing. -/
theorem capacity_rent (hq : ∀ k, 0 ≤ q k) {p : ℝ} {j : J} {t : ℕ} {ε : ℝ}
    (_hε : 0 ≤ ε) (_hcap : 0 ≤ cap j t) :
    JointComputeFactorChoice.profit p q (cap j t) (fun k => a j k * cap j t)
      = (p - unitCostOp q a j) * cap j t ∧
    JointComputeFactorChoice.profit p q (cap j t + ε)
        (fun k => a j k * (cap j t + ε))
      - JointComputeFactorChoice.profit p q (cap j t) (fun k => a j k * cap j t)
      = (p - unitCostOp q a j) * ε ∧
    (p ≤ unitCostOp q a j → ∀ {Q : ℝ} {X : ι → ℝ},
      FeasibleOp a cap j t Q X → JointComputeFactorChoice.profit p q Q X ≤ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [JointComputeFactorChoice.profit_prop]; rfl
  · unfold unitCostOp
    rw [JointComputeFactorChoice.profit_prop, JointComputeFactorChoice.profit_prop]
    ring
  · intro hc Q X hF
    have h := frontier_cost hq hF
    unfold JointComputeFactorChoice.profit
    nlinarith [mul_nonneg (sub_nonneg.2 hc) hF.1]

/-- **Aggregate cost accounting.** Total frontier cost equals the input bill; the
requirement matrix does not factor out of the operator sum. -/
theorem aggregate_cost {Q : J → ℝ} :
    ∑ j, unitCostOp q a j * Q j = ∑ k, q k * (∑ j, a j k * Q j) := by
  calc ∑ j, unitCostOp q a j * Q j
      = ∑ j, ∑ k, q k * (a j k * Q j) := by
        refine sum_congr rfl fun j _ => ?_
        unfold unitCostOp JointComputeFactorChoice.unitCost
        rw [Finset.sum_mul]
        exact sum_congr rfl fun k _ => by ring
    _ = ∑ k, ∑ j, q k * (a j k * Q j) := Finset.sum_comm
    _ = ∑ k, q k * (∑ j, a j k * Q j) := by
        exact sum_congr rfl fun k _ => (Finset.mul_sum univ (fun j => a j k * Q j) (q k)).symm

/-- **Cost-order bounds.** Total cost lies between cheapest and dearest unit cost times
total output, strictly below the top when a cheaper operator produces. -/
theorem cost_order_bounds {Q : J → ℝ} {cmin cmax : ℝ}
    (hQ : ∀ j, 0 ≤ Q j)
    (hb : ∀ j, cmin ≤ unitCostOp q a j ∧ unitCostOp q a j ≤ cmax) :
    cmin * (∑ j, Q j) ≤ ∑ j, unitCostOp q a j * Q j ∧
    ∑ j, unitCostOp q a j * Q j ≤ cmax * (∑ j, Q j) ∧
    (∀ j₀ : J, unitCostOp q a j₀ < cmax → 0 < Q j₀ →
      ∑ j, unitCostOp q a j * Q j < cmax * (∑ j, Q j)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb j).1 (hQ j)
  · rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hb j).2 (hQ j)
  · intro j₀ hc hpos
    rw [Finset.mul_sum]
    refine sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hb j).2 (hQ j)) ⟨j₀, mem_univ j₀, ?_⟩
    exact mul_lt_mul_of_pos_right hc hpos

omit [Fintype J] in
/-- **Merit-order inclusion.** Positive production at non-negative profit requires
`c j ≤ p`; below a rival's cost the cheaper operator produces at capacity in every
maximising plan while the rival loses money on any positive output. -/
theorem cheaper_operator_dominates (hq : ∀ k, 0 < q k) {p : ℝ} {j j' : J} {t : ℕ} :
    (∀ {Q : ℝ} {X : ι → ℝ}, FeasibleOp a cap j t Q X → 0 < Q →
      0 ≤ JointComputeFactorChoice.profit p q Q X → unitCostOp q a j ≤ p) ∧
    (unitCostOp q a j < p → ∀ {Q : ℝ} {X : ι → ℝ}, FeasibleOp a cap j t Q X →
      JointComputeFactorChoice.profit p q Q X =
        JointComputeFactorChoice.profit p q (cap j t) (fun k => a j k * cap j t) →
      Q = cap j t ∧ ∀ k, X k = a j k * cap j t) ∧
    (p < unitCostOp q a j' → ∀ {Q : ℝ} {X : ι → ℝ}, FeasibleOp a cap j' t Q X →
      0 < Q → JointComputeFactorChoice.profit p q Q X < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q X hF hQ hπ
    by_contra hc
    push Not at hc
    have := (supply_strict (fun k => (hq k).le) hF).2 hc hQ
    linarith
  · intro hc Q X hF heq
    exact JointComputeFactorChoice.joint_unique hq hc hF.2.2 hF.2.1 heq
  · intro hc Q X hF hQ
    exact (supply_strict (fun k => (hq k).le) hF).2 hc hQ

/-- **Identical operators recover Stage 1137.** One technology, capacities not binding
for the Stage 1137 allocation: unit costs coincide, outputs and inputs clear, profits
are zero, and aggregate cost collapses to the single-technology form. -/
theorem identical_recovers_1137 {a₀ : ι → ℝ} {σ : J → ℝ} {M : ℝ} {t : ℕ}
    (ha : ∀ j, a j = a₀) (hσ : ∑ j, σ j = 1)
    (_hcap : ∀ j, ComputeIndustryGE.out q a₀ M σ j ≤ cap j t) :
    (∀ j, unitCostOp q a j = JointComputeFactorChoice.unitCost q a₀) ∧
    (∑ j, ComputeIndustryGE.out q a₀ M σ j
      = M / JointComputeFactorChoice.unitCost q a₀) ∧
    (∀ k, ∑ j, a₀ k * ComputeIndustryGE.out q a₀ M σ j
      = a₀ k * (M / JointComputeFactorChoice.unitCost q a₀)) ∧
    (∀ j, JointComputeFactorChoice.profit (JointComputeFactorChoice.unitCost q a₀) q
        (ComputeIndustryGE.out q a₀ M σ j)
        (fun k => a₀ k * ComputeIndustryGE.out q a₀ M σ j) = 0) ∧
    (∑ j, unitCostOp q a j * ComputeIndustryGE.out q a₀ M σ j
      = JointComputeFactorChoice.unitCost q a₀
        * (M / JointComputeFactorChoice.unitCost q a₀)) := by
  have hcost : ∀ j, unitCostOp q a j = JointComputeFactorChoice.unitCost q a₀ :=
    fun j => by unfold unitCostOp; rw [ha j]
  refine ⟨hcost, ComputeIndustryGE.outputs_clear hσ,
    fun k => ComputeIndustryGE.inputs_clear hσ k,
    fun j => ComputeIndustryGE.zero_profits j, ?_⟩
  calc ∑ j, unitCostOp q a j * ComputeIndustryGE.out q a₀ M σ j
      = ∑ j, JointComputeFactorChoice.unitCost q a₀
          * ComputeIndustryGE.out q a₀ M σ j :=
        sum_congr rfl fun j _ => by rw [hcost j]
    _ = JointComputeFactorChoice.unitCost q a₀
          * (∑ j, ComputeIndustryGE.out q a₀ M σ j) := by
        rw [Finset.mul_sum]
    _ = JointComputeFactorChoice.unitCost q a₀
          * (M / JointComputeFactorChoice.unitCost q a₀) := by
        rw [ComputeIndustryGE.outputs_clear hσ]

omit [Fintype J] in
/-- **Scalar productivity is the proportional special case.** If `a j k = a₀ k / θ j`
then unit cost is `unitCost q a₀ / θ j`: cost order is productivity order. -/
theorem proportional_productivity {a₀ : ι → ℝ} {θ : J → ℝ} {j : J}
    (ha : ∀ k, a j k = a₀ k / θ j) :
    unitCostOp q a j = JointComputeFactorChoice.unitCost q a₀ / θ j := by
  unfold unitCostOp JointComputeFactorChoice.unitCost
  rw [Finset.sum_div]
  exact sum_congr rfl fun k _ => by rw [ha k]; ring

/-- **NEGATIVE: equal costs do not pin the split.** With one unit cost `c` for all
operators, any two allocations with the same total output have the same total frontier
cost, however heterogeneous their capacities and shares. -/
theorem equal_cost_split_free {Q Q' : J → ℝ} {c : ℝ}
    (hc : ∀ j, unitCostOp q a j = c) (htot : ∑ j, Q j = ∑ j, Q' j) :
    ∑ j, unitCostOp q a j * Q j = c * (∑ j, Q j) ∧
    ∑ j, unitCostOp q a j * Q j = ∑ j, unitCostOp q a j * Q' j := by
  have e : ∀ R : J → ℝ, ∑ j, unitCostOp q a j * R j = c * (∑ j, R j) := by
    intro R
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [hc j]
  exact ⟨e Q, by rw [e Q, e Q', htot]⟩

/-- **NEGATIVE: the cheapest operator cannot serve everyone.** If the unique cheapest
operator's capacity is below required total output, another operator must produce a
positive amount and total cost is strictly above cheapest-cost times total output. -/
theorem cheapest_cannot_serve_all {Q : J → ℝ} {j₀ : J} {t : ℕ}
    (hQ : ∀ j, 0 ≤ Q j) (hcapQ : ∀ j, Q j ≤ cap j t)
    (hcheap : ∀ j, j ≠ j₀ → unitCostOp q a j₀ < unitCostOp q a j)
    (hshort : cap j₀ t < ∑ j, Q j) :
    (∃ j, j ≠ j₀ ∧ 0 < Q j) ∧
    unitCostOp q a j₀ * (∑ j, Q j) < ∑ j, unitCostOp q a j * Q j := by
  have hex : ∃ j, j ≠ j₀ ∧ 0 < Q j := by
    by_contra h
    push Not at h
    have hsum : ∑ j, Q j = Q j₀ := by
      rw [Finset.sum_eq_single j₀]
      · intro j _ hj
        exact le_antisymm (h j hj) (hQ j)
      · intro hmem
        exact absurd (mem_univ j₀) hmem
    have := hcapQ j₀
    linarith
  refine ⟨hex, ?_⟩
  obtain ⟨j₁, hj₁, hpos⟩ := hex
  have hterm : ∀ j, unitCostOp q a j₀ * Q j ≤ unitCostOp q a j * Q j := by
    intro j
    by_cases hj : j = j₀
    · subst hj; exact le_rfl
    · exact mul_le_mul_of_nonneg_right (hcheap j hj).le (hQ j)
  rw [Finset.mul_sum]
  refine sum_lt_sum (fun j _ => hterm j) ⟨j₁, mem_univ j₁, ?_⟩
  exact mul_lt_mul_of_pos_right (hcheap j₁ hj₁) hpos

/-- **Capacities are the register's hardware.** Capacities bounded by serviceable stock
aggregate to at most `Kreg t`, and no feasible allocation's total output exceeds it. -/
theorem register_capacity_consistency {r : ComputeAssetRegister.Register J} {t : ℕ}
    {Q : J → ℝ}
    (hbound : ∀ j, cap j t ≤ r.serviceable j t)
    (hQ : ∀ j, Q j ≤ cap j t) :
    ∑ j, cap j t ≤ r.Kreg t ∧ ∑ j, Q j ≤ r.Kreg t := by
  unfold ComputeAssetRegister.Register.Kreg
  exact ⟨sum_le_sum fun j _ => hbound j,
    le_trans (sum_le_sum fun j _ => hQ j) (sum_le_sum fun j _ => hbound j)⟩

end HeterogeneousComputeOperators

#print axioms HeterogeneousComputeOperators.frontier_cost
#print axioms HeterogeneousComputeOperators.frontier_unique
#print axioms HeterogeneousComputeOperators.supply_regimes
#print axioms HeterogeneousComputeOperators.supply_strict
#print axioms HeterogeneousComputeOperators.capacity_rent
#print axioms HeterogeneousComputeOperators.aggregate_cost
#print axioms HeterogeneousComputeOperators.cost_order_bounds
#print axioms HeterogeneousComputeOperators.cheaper_operator_dominates
#print axioms HeterogeneousComputeOperators.identical_recovers_1137
#print axioms HeterogeneousComputeOperators.proportional_productivity
#print axioms HeterogeneousComputeOperators.equal_cost_split_free
#print axioms HeterogeneousComputeOperators.cheapest_cannot_serve_all
#print axioms HeterogeneousComputeOperators.register_capacity_consistency
