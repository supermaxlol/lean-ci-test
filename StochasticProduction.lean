/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticEconomy
import EnterpriseInvest
import LabourConverge
import CRRAValueIteration

/-!
Status: PARTIAL. Log utility and full depreciation in this stage. Euler pinning and transversality are stated. Owner worker equilibrium with partial depreciation is OPEN. Worker optimality with partial depreciation is OPEN. The planner problem with partial depreciation is OPEN.
# A stochastic economy with production and saving (Stage 1108)

Setting: finitely many shock states `s` with any Markov kernel `P` (Stage 1040,
`Stochastic`). Productivity `Z s > 0`. One unit of labour, Cobb-Douglas output
`Z k^α` (Stage 1005), capital used up in production (`δ = 1`). Households have log utility
and discount factor `β`. The economy keeps a share `s` of output as next period's capital,
financed by issuing ownership claims.

**Results.**
* `euler_rhs`: whatever the kernel, the expected marginal return term
  `E[r' / c']` equals `α / ((1 - s) k')`.
* `euler_iff`: households' stochastic Euler equation `1 / c = β E[r' / c']` holds in every
  state exactly when `s = α β`.
* `sstar_full`: `α β` is Stage 1009's `s*` at `δ = 1`. So household choice pins the saving
  share under shocks too, and the kernel does not move it (the log result of Stage 1042).
* `path_pos`, `log_linear`: along any shock history the capital path stays positive and
  `log k_{t+1} = log s + log Z + α log k_t`.
* `band_invariant`, `path_band`: with productivity between `Zlo` and `Zhi`, the band
  `[(s Zlo)^{1/(1-α)}, (s Zhi)^{1/(1-α)}]` is invariant: a path that starts in it never leaves.
* `transversality`: `β^t k_{t+1} / c_t → 0` along every history.
* `income_exhausts`, `resources`, `investment_financed`: rent plus wage is output in every
  state, consumption plus investment is output, and investment is the saved share of output.
* `euler_without_kernel_NEGATIVE` (NEGATIVE): without a stochastic kernel, `s = α β` need
  not satisfy the Euler equation.

**What this closes.** Stage 1046 had exchange only. This stage puts production and saving
under shocks, with the saving share derived from the Euler equation.

**Built on.** Stage 1040 (`Stochastic`, `expect`, `expect_const`), Stage 1005 (`output`,
`rent`, `wage`), Stage 1012 (`rent_mul`, `wage_mul`, `invest`), Stage 1009 (`sstar`),
Stage 768 (`root_pow`).

**Not claimed here.** Optimality against every history-dependent plan (only the Euler
equation and transversality). Partial depreciation `δ < 1`, which has no closed form. Other
CRRA levels. A stationary law for capital (capital takes a continuum of values).
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology FactorPrices

namespace StochasticProduction

variable {S : Type*}

lemma output_one (Z α k : ℝ) : output Z α k 1 = Z * k ^ α := by
  simp [output, Real.one_rpow]

/-- Next period's capital. -/
def next (Z α s k : ℝ) : ℝ := s * output Z α k 1

lemma next_pos {Z α s k : ℝ} (hZ : 0 < Z) (hs : 0 < s) (hk : 0 < k) : 0 < next Z α s k := by
  unfold next
  rw [output_one]
  have := Real.rpow_pos_of_pos hk α
  positivity

/-- The expected marginal return over next consumption does not depend on the kernel. -/
theorem euler_rhs [Fintype S] {P : S → S → ℝ} (hP : StochasticEconomy.Stochastic P) {Z : S → ℝ}
    (hZ : ∀ s, 0 < Z s) {α s K : ℝ} (hK : 0 < K) (hs1 : s < 1) (st : S) :
    StochasticEconomy.expect P
        (fun s' => rent (Z s') α K 1 / ((1 - s) * output (Z s') α K 1)) st =
      α / ((1 - s) * K) := by
  have e : (fun s' => rent (Z s') α K 1 / ((1 - s) * output (Z s') α K 1)) =
      fun _ => α / ((1 - s) * K) := by
    funext s'
    have hZs := (hZ s').ne'
    have h1s : (1 : ℝ) - s ≠ 0 := by linarith
    have hKa := (Real.rpow_pos_of_pos hK α).ne'
    simp only [rent, output, Real.one_rpow, mul_one]
    rw [Real.rpow_sub_one hK.ne']
    field_simp
  rw [e, StochasticEconomy.expect_const hP]

/-- The stochastic Euler equation holds exactly at `s = α β`. -/
theorem euler_iff [Fintype S] {P : S → S → ℝ} (hP : StochasticEconomy.Stochastic P) {Z : S → ℝ}
    (hZ : ∀ s, 0 < Z s) {α β s k : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : 0 < k) (hs0 : 0 < s)
    (hs1 : s < 1) (st : S) :
    1 / ((1 - s) * output (Z st) α k 1) =
        β * StochasticEconomy.expect P (fun s' => rent (Z s') α (next (Z st) α s k) 1 /
          ((1 - s) * output (Z s') α (next (Z st) α s k) 1)) st ↔ s = α * β := by
  rw [euler_rhs hP hZ (next_pos (hZ st) hs0 hk) hs1 st]
  unfold next
  set y := output (Z st) α k 1 with hy
  have hy0 : 0 < y := by
    rw [hy, output_one]
    have := Real.rpow_pos_of_pos hk α
    have := hZ st
    positivity
  have h1s : 0 < 1 - s := by linarith
  have hX : 0 < 1 / ((1 - s) * y) := by positivity
  have e : β * (α / ((1 - s) * (s * y))) = (α * β / s) * (1 / ((1 - s) * y)) := by
    field_simp
  rw [e]
  constructor
  · intro h
    have h2 : (α * β / s) * (1 / ((1 - s) * y)) = 1 * (1 / ((1 - s) * y)) := by
      rw [one_mul]; exact h.symm
    have h3 := mul_right_cancel₀ hX.ne' h2
    field_simp at h3
    linarith
  · intro h
    subst h
    rw [div_self (by positivity), one_mul]

/-- `α β` is Stage 1009's `s*` at full depreciation. -/
theorem sstar_full (α β : ℝ) : LabourConverge.sstar α β 1 = α * β := by
  simp [LabourConverge.sstar]

/-- The capital path along a shock history `h`. -/
def path (Z : S → ℝ) (α s : ℝ) (h : ℕ → S) (k0 : ℝ) : ℕ → ℝ
  | 0 => k0
  | t + 1 => next (Z (h t)) α s (path Z α s h k0 t)

theorem path_pos {Z : S → ℝ} (hZ : ∀ s, 0 < Z s) {α s k0 : ℝ} (hs : 0 < s) (hk0 : 0 < k0)
    (h : ℕ → S) : ∀ t, 0 < path Z α s h k0 t
  | 0 => hk0
  | t + 1 => next_pos (hZ _) hs (path_pos hZ hs hk0 h t)

/-- Log capital follows a linear recursion driven by the shock. -/
theorem log_linear {Z : S → ℝ} (hZ : ∀ s, 0 < Z s) {α s k0 : ℝ} (hs : 0 < s) (hk0 : 0 < k0)
    (h : ℕ → S) (t : ℕ) :
    Real.log (path Z α s h k0 (t + 1)) =
      Real.log s + Real.log (Z (h t)) + α * Real.log (path Z α s h k0 t) := by
  have hk := path_pos (α := α) hZ hs hk0 h t
  show Real.log (next (Z (h t)) α s (path Z α s h k0 t)) = _
  unfold next
  rw [output_one, Real.log_mul hs.ne' (by have := Real.rpow_pos_of_pos hk α; have := hZ (h t); positivity),
    Real.log_mul (hZ _).ne' (Real.rpow_pos_of_pos hk α).ne', Real.log_rpow hk]
  ring

/-- The band `[(s Zlo)^{1/(1-α)}, (s Zhi)^{1/(1-α)}]` is invariant. -/
theorem band_invariant {α s Zlo Zhi Z k : ℝ} (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (hZlo : 0 < Zlo) (hlo : Zlo ≤ Z) (hhi : Z ≤ Zhi)
    (hk : (s * Zlo) ^ (1 / (1 - α)) ≤ k ∧ k ≤ (s * Zhi) ^ (1 / (1 - α))) :
    (s * Zlo) ^ (1 / (1 - α)) ≤ next Z α s k ∧ next Z α s k ≤ (s * Zhi) ^ (1 / (1 - α)) := by
  have hγ : 0 < 1 - α := by linarith
  have hZhi : 0 < Zhi := by linarith
  have key : ∀ X : ℝ, 0 < X → (X ^ (1 / (1 - α))) = X * (X ^ (1 / (1 - α))) ^ α := by
    intro X hX
    have hK := Real.rpow_pos_of_pos hX (1 / (1 - α))
    have e1 : (X ^ (1 / (1 - α))) ^ ((1 - α) + α) = (X ^ (1 / (1 - α))) ^ (1 - α) * (X ^ (1 / (1 - α))) ^ α :=
      Real.rpow_add hK _ _
    rw [show (1 - α) + α = (1 : ℝ) by ring, Real.rpow_one, CRRAValueIteration.root_pow hγ hX] at e1
    exact e1
  have hKlo := Real.rpow_pos_of_pos (mul_pos hs hZlo) (1 / (1 - α))
  have hk0 : 0 < k := lt_of_lt_of_le hKlo hk.1
  unfold next
  rw [output_one]
  constructor
  · rw [key _ (mul_pos hs hZlo)]
    have h1 : ((s * Zlo) ^ (1 / (1 - α))) ^ α ≤ k ^ α := Real.rpow_le_rpow hKlo.le hk.1 hα.le
    have h2 : s * Zlo ≤ s * Z := mul_le_mul_of_nonneg_left hlo hs.le
    have h3 := mul_le_mul h2 h1 (Real.rpow_nonneg hKlo.le _) (mul_nonneg hs.le (hZlo.le.trans hlo))
    linarith
  · rw [key _ (mul_pos hs hZhi)]
    have h1 : k ^ α ≤ ((s * Zhi) ^ (1 / (1 - α))) ^ α := Real.rpow_le_rpow hk0.le hk.2 hα.le
    have h2 : s * Z ≤ s * Zhi := mul_le_mul_of_nonneg_left hhi hs.le
    have h3 := mul_le_mul h2 h1 (Real.rpow_nonneg hk0.le _) (mul_nonneg hs.le hZhi.le)
    linarith

/-- A path that starts in the band stays in it. -/
theorem path_band {Z : S → ℝ} {α s Zlo Zhi k0 : ℝ} (hα : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    (hZlo : 0 < Zlo) (hlo : ∀ x, Zlo ≤ Z x) (hhi : ∀ x, Z x ≤ Zhi) (h : ℕ → S)
    (hk0 : (s * Zlo) ^ (1 / (1 - α)) ≤ k0 ∧ k0 ≤ (s * Zhi) ^ (1 / (1 - α))) :
    ∀ t, (s * Zlo) ^ (1 / (1 - α)) ≤ path Z α s h k0 t ∧
      path Z α s h k0 t ≤ (s * Zhi) ^ (1 / (1 - α))
  | 0 => hk0
  | t + 1 => band_invariant hα hα1 hs hZlo (hlo _) (hhi _)
      (path_band hα hα1 hs hZlo hlo hhi h hk0 t)

/-- Transversality: `β^t k_{t+1} / c_t → 0`. -/
theorem transversality {Z : S → ℝ} (hZ : ∀ s, 0 < Z s) {α β s k0 : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hs : 0 < s) (hs1 : s < 1) (hk0 : 0 < k0) (h : ℕ → S) :
    Tendsto (fun t => β ^ t * (path Z α s h k0 (t + 1) /
      ((1 - s) * output (Z (h t)) α (path Z α s h k0 t) 1))) atTop (𝓝 0) := by
  have e : ∀ t, β ^ t * (path Z α s h k0 (t + 1) /
      ((1 - s) * output (Z (h t)) α (path Z α s h k0 t) 1)) = β ^ t * (s / (1 - s)) := by
    intro t
    have hk := path_pos (α := α) hZ hs hk0 h t
    have hy : 0 < output (Z (h t)) α (path Z α s h k0 t) 1 := by
      rw [output_one]; have := Real.rpow_pos_of_pos hk α; have := hZ (h t); positivity
    have h1s : (1 : ℝ) - s ≠ 0 := by linarith
    show β ^ t * (next (Z (h t)) α s (path Z α s h k0 t) / _) = _
    unfold next
    field_simp
  simp_rw [e]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul_const (s / (1 - s))

/-- Rent plus wage is output in every state. -/
theorem income_exhausts (Z α k : ℝ) (hk : 0 < k) :
    rent Z α k 1 * k + wage Z α k 1 * 1 = output Z α k 1 := by
  rw [EnterpriseInvest.rent_mul Z α k 1 hk, EnterpriseInvest.wage_mul Z α k 1 one_pos]
  ring

/-- Consumption plus investment is output. -/
theorem resources (Z α s k : ℝ) : (1 - s) * output Z α k 1 + next Z α s k = output Z α k 1 := by
  unfold next; ring

/-- With full depreciation, investment is the saved share of output. -/
theorem investment_financed (Z α s k : ℝ) :
    EnterpriseInvest.invest 1 k (next Z α s k) = s * output Z α k 1 := by
  unfold EnterpriseInvest.invest next; ring

/-- NEGATIVE. Drop the stochastic kernel in `euler_iff`.
There is one state. The kernel is zero. Its row sum is zero.
Take `Z = 1`, `α = β = 1 / 2`, `s = 1 / 4` and `k = 1`.
Then `s = α β`. The expected return term is zero.
The Euler equation still has a positive left side. -/
theorem euler_without_kernel_NEGATIVE :
    ¬ StochasticEconomy.Stochastic (fun _ _ : Unit => (0 : ℝ)) ∧
      ¬ (1 / ((1 - (1 / 4 : ℝ)) * output ((fun _ => (1 : ℝ)) ()) (1 / 2) 1 1) =
          (1 / 2 : ℝ) * StochasticEconomy.expect (fun _ _ : Unit => (0 : ℝ))
            (fun s' => rent ((fun _ => (1 : ℝ)) s') (1 / 2)
              (next ((fun _ => (1 : ℝ)) ()) (1 / 2) (1 / 4) 1) 1 /
              ((1 - (1 / 4 : ℝ)) * output ((fun _ => (1 : ℝ)) s') (1 / 2)
                (next ((fun _ => (1 : ℝ)) ()) (1 / 2) (1 / 4) 1) 1)) () ↔
        (1 / 4 : ℝ) = (1 / 2) * (1 / 2)) := by
  refine ⟨fun hP => ?_, fun hiff => ?_⟩
  · have hrow := hP.2 ()
    simp at hrow
  · have he := hiff.mpr (by norm_num)
    norm_num [StochasticEconomy.expect, output_one] at he

end StochasticProduction

#print axioms StochasticProduction.euler_without_kernel_NEGATIVE
#print axioms StochasticProduction.next_pos
#print axioms StochasticProduction.euler_rhs
#print axioms StochasticProduction.euler_iff
#print axioms StochasticProduction.sstar_full
#print axioms StochasticProduction.path_pos
#print axioms StochasticProduction.log_linear
#print axioms StochasticProduction.band_invariant
#print axioms StochasticProduction.path_band
#print axioms StochasticProduction.transversality
#print axioms StochasticProduction.income_exhausts
#print axioms StochasticProduction.resources
#print axioms StochasticProduction.investment_financed
