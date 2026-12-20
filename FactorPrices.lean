/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourCapitalCRS

/-!
# Factor prices away from the stationary state (Stage 1005)

Output is `Y = A K^α L^(1-α)` with `0 < α < 1`, `A > 0`, capital `K > 0` and labour `L > 0`.
Stage 966 worked with capital per unit of labour `k = K / L` at the stationary state. Here `K`
and `L` are any positive numbers. The wage and the rent are

  `wage = (1 - α) A K^α L^(-α)` and `rent = α A K^(α-1) L^(1-α)`.

* `hasDerivAt_L`: the wage is the derivative of output in `L`.
* `hasDerivAt_K`: the rent is the derivative of output in `K`.
* `euler`: `wage · L + rent · K = Y`. Paying each factor its marginal product uses all output.
* `prices_pos`: the wage and the rent are positive.
* `wage_strictAntiOn_L`: with `K` fixed, the wage falls strictly as labour rises.
* `wage_strictMonoOn_K`: with `L` fixed, the wage rises strictly with capital.
* `homogeneous`: scaling `K` and `L` by the same `c > 0` leaves the wage and the rent unchanged.
  So both depend on `K` and `L` only through `K / L`.

Stage 966 (`LabourCapitalCRS.exhaust`) has the exhaustion identity written in terms of `k`. The
derivatives, and the identity written directly in `K` and `L`, are new here.

**Not claimed here.** Any choice of `K` or `L`. Both are given. Stage 1006 sets `L` by the labour
market for a given `K`.
-/

noncomputable section
open Set

namespace FactorPrices

/-- Output. -/
def output (A α K L : ℝ) : ℝ := A * K ^ α * L ^ (1 - α)

/-- Output is the Cobb-Douglas map of Stage 966, written in `(K, L)` form. -/
theorem output_eq (A α K L : ℝ) : output A α K L = LabourCapitalCRS.out α A K L := rfl

/-- The wage: the marginal product of labour. -/
def wage (A α K L : ℝ) : ℝ := (1 - α) * A * K ^ α * L ^ (-α)

/-- The rent: the marginal product of capital. -/
def rent (A α K L : ℝ) : ℝ := α * A * K ^ (α - 1) * L ^ (1 - α)

theorem hasDerivAt_L (A α K L : ℝ) (hL : 0 < L) :
    HasDerivAt (fun x => output A α K x) (wage A α K L) L := by
  have h := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hL.ne')).const_mul (A * K ^ α)
  rw [show (1 : ℝ) - α - 1 = -α by ring] at h
  unfold output wage
  exact h.congr_deriv (by ring)

theorem hasDerivAt_K (A α K L : ℝ) (hK : 0 < K) :
    HasDerivAt (fun x => output A α x L) (rent A α K L) K := by
  have h := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul A).mul_const
    (L ^ (1 - α))
  unfold output rent
  exact h.congr_deriv (by ring)

theorem euler (A α K L : ℝ) (hK : 0 < K) (hL : 0 < L) :
    wage A α K L * L + rent A α K L * K = output A α K L := by
  have hK' : K ^ (α - 1) * K = K ^ α := by
    rw [Real.rpow_sub_one hK.ne', div_mul_cancel₀ _ hK.ne']
  have hL' : L ^ (-α) * L = L ^ (1 - α) := by
    rw [← Real.rpow_add_one hL.ne']
    congr 1
    ring
  unfold wage rent output
  calc (1 - α) * A * K ^ α * L ^ (-α) * L + α * A * K ^ (α - 1) * L ^ (1 - α) * K
      = (1 - α) * A * K ^ α * (L ^ (-α) * L) + α * A * (K ^ (α - 1) * K) * L ^ (1 - α) := by
        ring
    _ = A * K ^ α * L ^ (1 - α) := by
        rw [hK', hL']
        ring

theorem prices_pos (A α K L : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) : 0 < wage A α K L ∧ 0 < rent A α K L := by
  have h1 : 0 < 1 - α := by linarith
  constructor
  · unfold wage
    exact mul_pos (mul_pos (mul_pos h1 hA) (Real.rpow_pos_of_pos hK α))
      (Real.rpow_pos_of_pos hL (-α))
  · unfold rent
    exact mul_pos (mul_pos (mul_pos hα hA) (Real.rpow_pos_of_pos hK (α - 1)))
      (Real.rpow_pos_of_pos hL (1 - α))

theorem wage_strictAntiOn_L (A α K : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hK : 0 < K) :
    StrictAntiOn (fun L => wage A α K L) (Ioi 0) := by
  intro a ha b _ hab
  have hc : 0 < (1 - α) * A * K ^ α :=
    mul_pos (mul_pos (by linarith) hA) (Real.rpow_pos_of_pos hK α)
  have hp : b ^ (-α) < a ^ (-α) := Real.rpow_lt_rpow_of_neg (Set.mem_Ioi.mp ha) hab (by linarith)
  show (1 - α) * A * K ^ α * b ^ (-α) < (1 - α) * A * K ^ α * a ^ (-α)
  exact mul_lt_mul_of_pos_left hp hc

theorem wage_strictMonoOn_K (A α L : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hL : 0 < L) :
    StrictMonoOn (fun K => wage A α K L) (Ioi 0) := by
  intro a ha b _ hab
  have hc : 0 < (1 - α) * A := mul_pos (by linarith) hA
  have hp : a ^ α < b ^ α := Real.rpow_lt_rpow (Set.mem_Ioi.mp ha).le hab hα
  show (1 - α) * A * a ^ α * L ^ (-α) < (1 - α) * A * b ^ α * L ^ (-α)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hp hc) (Real.rpow_pos_of_pos hL (-α))

theorem homogeneous (A α K L c : ℝ) (hc : 0 < c) (hK : 0 < K) (hL : 0 < L) :
    wage A α (c * K) (c * L) = wage A α K L ∧ rent A α (c * K) (c * L) = rent A α K L := by
  have hc1 : c ^ α * c ^ (-α) = 1 := by
    rw [← Real.rpow_add hc, show α + -α = (0 : ℝ) by ring, Real.rpow_zero]
  have hc2 : c ^ (α - 1) * c ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hc, show α - 1 + (1 - α) = (0 : ℝ) by ring, Real.rpow_zero]
  constructor
  · unfold wage
    rw [Real.mul_rpow hc.le hK.le, Real.mul_rpow hc.le hL.le]
    calc (1 - α) * A * (c ^ α * K ^ α) * (c ^ (-α) * L ^ (-α))
        = (1 - α) * A * K ^ α * L ^ (-α) * (c ^ α * c ^ (-α)) := by ring
      _ = (1 - α) * A * K ^ α * L ^ (-α) := by rw [hc1, mul_one]
  · unfold rent
    rw [Real.mul_rpow hc.le hK.le, Real.mul_rpow hc.le hL.le]
    calc α * A * (c ^ (α - 1) * K ^ (α - 1)) * (c ^ (1 - α) * L ^ (1 - α))
        = α * A * K ^ (α - 1) * L ^ (1 - α) * (c ^ (α - 1) * c ^ (1 - α)) := by ring
      _ = α * A * K ^ (α - 1) * L ^ (1 - α) := by rw [hc2, mul_one]

/-- Connect witness (Stage 1005): `euler` and `prices_pos` at `α = 1 / 2`,
`A = 2`, `K = L = 1`: wage and rent are positive and factor payments exhaust
output. -/
theorem witness_euler :
    0 < wage 2 (1 / 2) 1 1 ∧ 0 < rent 2 (1 / 2) 1 1 ∧
      wage 2 (1 / 2) 1 1 * 1 + rent 2 (1 / 2) 1 1 * 1 = output 2 (1 / 2) 1 1 := by
  obtain ⟨hw, hr⟩ := prices_pos 2 (1 / 2) 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hw, hr, euler 2 (1 / 2) 1 1 (by norm_num) (by norm_num)⟩

/-- Connect NEGATIVE (Stage 1005): dropping the named hypothesis `hα1`
(`α < 1`) in the same model breaks `prices_pos`: at `α = 2` the wage is
`-1`, not positive. -/
theorem prices_pos_NEGATIVE : ¬ (0 : ℝ) < wage 1 2 1 1 := by
  norm_num [wage]

end FactorPrices

#print axioms FactorPrices.hasDerivAt_L
#print axioms FactorPrices.hasDerivAt_K
#print axioms FactorPrices.output_eq
#print axioms FactorPrices.euler
#print axioms FactorPrices.prices_pos
#print axioms FactorPrices.wage_strictAntiOn_L
#print axioms FactorPrices.wage_strictMonoOn_K
#print axioms FactorPrices.homogeneous
#print axioms FactorPrices.witness_euler
#print axioms FactorPrices.prices_pos_NEGATIVE
