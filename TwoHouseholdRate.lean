/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TwoHouseholdJoint

/-!
# How fast the two-household joint path converges (Stage 892)

Stage 888 proved that the two-household joint path converges to one resting share. It gave no
speed. Here we bound the speed.

Let `m > 0` be at most both patience weights, `ρ = (1 + λγ)/(1 + γ)`, and
`q = ρ · β₁β₂ / m²`.

* `g_diff`: `g x - g y = β₁β₂ (x - y) / (D x · D y)`.
* `g_lip`, `F_lip`: `|F x - F y| ≤ q |x - y|` on `[0,1]`.
* `path_rate`: `|x_t - L| ≤ q^t |x₀ - L|` for any resting share `L`.
* `path_geometric`: if `q < 1`, the path converges to `L` at geometric rate `q`.
* `equal_patience_q`: with equal patience and `m = β`, `q = ρ`, which is below 1 when `γ > 0`
  and `λ < 1`.

The condition `q < 1` says the patience gap is small next to the pull of the equal grant. With a
large patience gap the bound says nothing, though Stage 888 still gives convergence.

**Not claimed.** A sharp rate; rates for three or more households with unequal patience.
-/

noncomputable section

open Filter Topology

namespace TwoHouseholdRate

open TwoHouseholdJoint

theorem D_ge {b1 b2 m x : ℝ} (hm1 : m ≤ b1) (hm2 : m ≤ b2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    m ≤ b1 * x + b2 * (1 - x) := by
  nlinarith [mul_le_mul_of_nonneg_right hm1 hx0,
    mul_le_mul_of_nonneg_right hm2 (sub_nonneg.2 hx1)]

theorem g_diff {b1 b2 x y : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    g b1 b2 x - g b1 b2 y
      = b1 * b2 * (x - y) / ((b1 * x + b2 * (1 - x)) * (b1 * y + b2 * (1 - y))) := by
  have hx := (D_pos hb1 hb2 hx0 hx1).ne'
  have hy := (D_pos hb1 hb2 hy0 hy1).ne'
  unfold g
  rw [div_sub_div _ _ hx hy]
  congr 1
  ring

theorem g_lip {b1 b2 m x y : ℝ} (hb1 : 0 < b1) (hb2 : 0 < b2) (hm0 : 0 < m) (hm1 : m ≤ b1)
    (hm2 : m ≤ b2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |g b1 b2 x - g b1 b2 y| ≤ b1 * b2 / m ^ 2 * |x - y| := by
  have hDx := D_pos hb1 hb2 hx0 hx1
  have hDy := D_pos hb1 hb2 hy0 hy1
  have hDD : m ^ 2 ≤ (b1 * x + b2 * (1 - x)) * (b1 * y + b2 * (1 - y)) := by
    rw [pow_two]
    exact mul_le_mul (D_ge hm1 hm2 hx0 hx1) (D_ge hm1 hm2 hy0 hy1) hm0.le hDx.le
  have hc : 0 ≤ b1 * b2 * |x - y| := mul_nonneg (mul_pos hb1 hb2).le (abs_nonneg _)
  calc |g b1 b2 x - g b1 b2 y|
      = b1 * b2 * |x - y| / ((b1 * x + b2 * (1 - x)) * (b1 * y + b2 * (1 - y))) := by
        rw [g_diff hb1 hb2 hx0 hx1 hy0 hy1, abs_div, abs_mul, abs_of_pos (mul_pos hb1 hb2),
          abs_of_pos (mul_pos hDx hDy)]
    _ ≤ b1 * b2 * |x - y| / m ^ 2 := div_le_div₀ hc le_rfl (by positivity) hDD
    _ = b1 * b2 / m ^ 2 * |x - y| := by ring

theorem F_diff (γ lam b1 b2 x y : ℝ) :
    F γ lam b1 b2 x - F γ lam b1 b2 y
      = (1 + lam * γ) / (1 + γ) * (g b1 b2 x - g b1 b2 y) := by
  unfold F
  ring

theorem F_lip {γ lam b1 b2 m x y : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hb1 : 0 < b1)
    (hb2 : 0 < b2) (hm0 : 0 < m) (hm1 : m ≤ b1) (hm2 : m ≤ b2) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |F γ lam b1 b2 x - F γ lam b1 b2 y|
      ≤ (1 + lam * γ) / (1 + γ) * (b1 * b2 / m ^ 2) * |x - y| := by
  have hr : 0 ≤ (1 + lam * γ) / (1 + γ) := div_nonneg (by nlinarith) (by linarith)
  rw [F_diff, abs_mul, abs_of_nonneg hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (g_lip hb1 hb2 hm0 hm1 hm2 hx0 hx1 hy0 hy1) hr

/-- **Geometric bound on the distance to a resting share.** -/
theorem path_rate {γ lam b1 b2 m x0 L : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hm0 : 0 < m) (hm1 : m ≤ b1) (hm2 : m ≤ b2)
    (h0 : 0 ≤ x0) (h1 : x0 ≤ 1) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hFL : F γ lam b1 b2 L = L)
    (t : ℕ) :
    |path γ lam b1 b2 x0 t - L|
      ≤ ((1 + lam * γ) / (1 + γ) * (b1 * b2 / m ^ 2)) ^ t * |x0 - L| := by
  have hq : 0 ≤ (1 + lam * γ) / (1 + γ) * (b1 * b2 / m ^ 2) :=
    mul_nonneg (div_nonneg (by nlinarith) (by linarith)) (by positivity)
  induction t with
  | zero => simp [path]
  | succ t ih =>
    have hm := path_mem hγ hl0 hl1 hb1 hb2 h0 h1 t
    have hlip := F_lip hγ hl0 hb1 hb2 hm0 hm1 hm2 hm.1 hm.2 hL0 hL1
    show |F γ lam b1 b2 (path γ lam b1 b2 x0 t) - L| ≤ _
    rw [pow_succ]
    calc |F γ lam b1 b2 (path γ lam b1 b2 x0 t) - L|
        = |F γ lam b1 b2 (path γ lam b1 b2 x0 t) - F γ lam b1 b2 L| := by rw [hFL]
      _ ≤ (1 + lam * γ) / (1 + γ) * (b1 * b2 / m ^ 2) * |path γ lam b1 b2 x0 t - L| := hlip
      _ ≤ (1 + lam * γ) / (1 + γ) * (b1 * b2 / m ^ 2)
            * (((1 + lam * γ) / (1 + γ) * (b1 * b2 / m ^ 2)) ^ t * |x0 - L|) :=
          mul_le_mul_of_nonneg_left ih hq
      _ = _ := by ring

/-- **Geometric convergence when `q < 1`.** -/
theorem path_geometric {γ lam b1 b2 m x0 L : ℝ} (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hb1 : 0 < b1) (hb2 : 0 < b2) (hm0 : 0 < m) (hm1 : m ≤ b1) (hm2 : m ≤ b2)
    (h0 : 0 ≤ x0) (h1 : x0 ≤ 1) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hFL : F γ lam b1 b2 L = L)
    (hq1 : (1 + lam * γ) / (1 + γ) * (b1 * b2 / m ^ 2) < 1) :
    Tendsto (path γ lam b1 b2 x0) atTop (𝓝 L) := by
  have hq : 0 ≤ (1 + lam * γ) / (1 + γ) * (b1 * b2 / m ^ 2) :=
    mul_nonneg (div_nonneg (by nlinarith) (by linarith)) (by positivity)
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const |x0 - L|
  rw [zero_mul] at h
  have hz : Tendsto (fun t => path γ lam b1 b2 x0 t - L) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by
      rw [Real.norm_eq_abs]
      exact path_rate hγ hl0 hl1 hb1 hb2 hm0 hm1 hm2 h0 h1 hL0 hL1 hFL t) h
  simpa using hz.add_const L

theorem equal_patience_q (γ lam b : ℝ) (hb : 0 < b) :
    (1 + lam * γ) / (1 + γ) * (b * b / b ^ 2) = (1 + lam * γ) / (1 + γ) := by
  field_simp

theorem equal_patience_q_lt_one (γ lam : ℝ) (hγ : 0 < γ) (hl1 : lam < 1) :
    (1 + lam * γ) / (1 + γ) < 1 := by
  rw [div_lt_one (by linarith)]
  nlinarith


/-- Batch H witness and composition: equal patience weights `1`,
issue size `1` and sold fraction `1 / 2`. `F_lip` bounds the step
between shares `1` and `0`, and `equal_patience_q` with
`equal_patience_q_lt_one` identifies the rate below one. -/
theorem rate_witness_composition :
    |F 1 (1 / 2) 1 1 1 - F 1 (1 / 2) 1 1 0| ≤
        (1 + 1 / 2 * 1) / (1 + 1) * (1 * 1 / 1 ^ 2) * |(1 : ℝ) - 0| ∧
      ((1 : ℝ) + 1 / 2 * 1) / (1 + 1) * (1 * 1 / 1 ^ 2) =
        ((1 : ℝ) + 1 / 2 * 1) / (1 + 1) ∧
      ((1 : ℝ) + 1 / 2 * 1) / (1 + 1) < 1 := by
  refine ⟨F_lip (by norm_num) (by norm_num) one_pos one_pos one_pos
    le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    equal_patience_q 1 (1 / 2) 1 one_pos,
    equal_patience_q_lt_one 1 (1 / 2) one_pos (by norm_num)⟩

/-- Batch H NEGATIVE: dropping `lam < 1` in the same rate formula,
at `lam = 1` the equal-patience rate is `1`, not below one. -/
theorem rate_not_below_one_without_lam_bound_NEGATIVE :
    ¬ (1 + 1 * (1 : ℝ)) / (1 + 1) < 1 := by
  norm_num

#print axioms TwoHouseholdRate.rate_witness_composition
#print axioms TwoHouseholdRate.rate_not_below_one_without_lam_bound_NEGATIVE

end TwoHouseholdRate

end

#print axioms TwoHouseholdRate.D_ge
#print axioms TwoHouseholdRate.g_diff
#print axioms TwoHouseholdRate.g_lip
#print axioms TwoHouseholdRate.F_diff
#print axioms TwoHouseholdRate.F_lip
#print axioms TwoHouseholdRate.path_rate
#print axioms TwoHouseholdRate.path_geometric
#print axioms TwoHouseholdRate.equal_patience_q
#print axioms TwoHouseholdRate.equal_patience_q_lt_one
