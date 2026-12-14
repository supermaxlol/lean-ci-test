/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverReduce

/-!
# Many savers: the ownership map is a positive linear map, rescaled (Stage 984)

There are `n` households. Household `i` saves the fixed fraction `κ_i`. New issuance grows the
share base by `γ`, and the part `1 - λ` of it is shared equally (Stage 909). The share map of
Stage 909 with fixed saving fractions is `stepK γ λ κ`. Write `M(s) = ∑ κ_j s_j` (the saving
mass), `a = 1 + λγ` and `c = (1 - λ)γ / n` as in Stage 967. Define the linear map

  `lin(x)_i = a κ_i x_i + c ∑_j κ_j x_j`,

whose matrix is `mat_ij = a κ_i [i = j] + c κ_j`.

* `lin_eq_mulVec`: `lin x` is the matrix `mat` applied to `x`.
* `mat_pos`: if `κ_i > 0`, `γ > 0` and `0 ≤ λ < 1`, every entry of `mat` is positive.
* `lin_sum`: the entries of `lin x` add up to `(1 + γ) M(x)`.
* `step_lin`: if `M(s) > 0`, the share map is `lin s` divided by its total:
  `stepK s = lin s / ((1 + γ) M(s))`.
* `step_sum`: if `M(s) > 0`, the new shares add up to `1`. So the map is defined wherever the
  saving mass is positive and it preserves total ownership.
* `step_smul`: the map does not change when all holdings are scaled by the same `r > 0`.

So the `n`-household ownership transition is a positive matrix followed by rescaling to total
ownership one.

**Not claimed here.** Invariance of the simplex and the bridge to Stages 967–969 (Stage 985).
Convergence (Stages 986–990).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverMap
open VotedOwnership ConstrainedShares ManySaverReduce

variable {I : Type*} [Fintype I]

/-- The linear map behind the share step. -/
def lin (γ lam : ℝ) (κ x : I → ℝ) : I → ℝ :=
  fun i => (1 + lam * γ) * κ i * x i + cc I γ lam * ∑ j, κ j * x j

/-- Its matrix. -/
def mat [DecidableEq I] (γ lam : ℝ) (κ : I → ℝ) : Matrix I I ℝ :=
  fun i j => (if i = j then (1 + lam * γ) * κ i else 0) + cc I γ lam * κ j

theorem lin_eq_mulVec [DecidableEq I] (γ lam : ℝ) (κ x : I → ℝ) :
    lin γ lam κ x = (mat γ lam κ).mulVec x := by
  funext i
  simp only [lin, mat, Matrix.mulVec, dotProduct, add_mul, sum_add_distrib, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl (fun j _ => by ring)

theorem mat_pos [DecidableEq I] [Nonempty I] (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (i j : I) : 0 < mat γ lam κ i j := by
  have hc := cc_pos (I := I) γ lam hγ hl1
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  unfold mat
  have hd : 0 ≤ (if i = j then (1 + lam * γ) * κ i else 0) := by
    split_ifs
    · exact (mul_pos ha (hκ i)).le
    · exact le_rfl
  exact add_pos_of_nonneg_of_pos hd (mul_pos hc (hκ j))

theorem card_mul_cc (γ lam : ℝ) [Nonempty I] :
    (Fintype.card I : ℝ) * cc I γ lam = (1 - lam) * γ := by
  have hn := card_pos_real (I := I)
  unfold cc
  field_simp

theorem lin_sum [Nonempty I] (γ lam : ℝ) (κ x : I → ℝ) :
    ∑ i, lin γ lam κ x i = (1 + γ) * ∑ j, κ j * x j := by
  unfold lin
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, card_mul_cc]
  have h : ∑ i, (1 + lam * γ) * κ i * x i = (1 + lam * γ) * ∑ j, κ j * x j := by
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [h]
  ring

theorem step_lin (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 ≤ γ) (hM : 0 < ∑ j, κ j * s j) (i : I) :
    stepK γ lam κ s i = lin γ lam κ s i / ((1 + γ) * ∑ j, κ j * s j) := by
  have hb : (0 : ℝ) < 1 + γ := by linarith
  rw [step_eq]
  unfold lin
  field_simp

theorem step_sum [Nonempty I] (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 ≤ γ)
    (hM : 0 < ∑ j, κ j * s j) : ∑ i, stepK γ lam κ s i = 1 := by
  have hb : (0 : ℝ) < 1 + γ := by linarith
  rw [sum_congr rfl (fun i _ => step_lin γ lam κ s hγ hM i), ← sum_div, lin_sum]
  exact div_self (mul_pos hb hM).ne'

theorem step_smul (γ lam : ℝ) (κ s : I → ℝ) (r : ℝ) (hr : 0 < r) :
    stepK γ lam κ (fun i => r * s i) = stepK γ lam κ s := by
  funext i
  rw [step_eq, step_eq]
  congr 3
  have e : ∑ j, κ j * (r * s j) = r * ∑ j, κ j * s j := by
    rw [mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  rw [e]
  by_cases h : ∑ j, κ j * s j = 0
  · rw [h, mul_zero, div_zero, div_zero]
  · field_simp

end ManySaverMap

#print axioms ManySaverMap.lin_eq_mulVec
#print axioms ManySaverMap.mat_pos
#print axioms ManySaverMap.card_mul_cc
#print axioms ManySaverMap.lin_sum
#print axioms ManySaverMap.step_lin
#print axioms ManySaverMap.step_sum
#print axioms ManySaverMap.step_smul
