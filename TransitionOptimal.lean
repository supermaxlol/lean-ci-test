/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TransitionEuler

/-!
# No feasible path does better, horizon by horizon (Stage 947)

Stage 946 showed that the transition path meets the Euler equation and transversality. This
stage proves that those conditions are enough to rule out any better path.

Take any other feasible path from the same start: `k'_0 = K_0`, `k'_t > 0`, and consumption
`c'_t = A k'_t^α - k'_{t+1} > 0` at every date.

* `rpow_concave`: `a^α ≤ b^α + α b^(α-1) (a - b)` for `a, b > 0`, `0 ≤ α ≤ 1`.
* `log_diff_le`: `log x - log y ≤ (x - y) / y`.
* `gain_bound`: for every horizon `T`,
  `∑_{t ≤ T} β^t (log c'_t - log c_t) ≤ -β^T (k'_{T+1} - K_{T+1}) / c_T`.
* `gain_le_tail`: so the utility gain of any feasible path is at most `β^T · α β / (1 - α β)`.

The right side is the transversality term of Stage 946 and goes to zero. The proof uses only
concavity of `log` and of `K^α`, and the Euler equation to telescope the sum.

**Not claimed here.** The limit statement is Stage 948.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace TransitionOptimal
open DepreciationGolden ModifiedGoldenRule TransitionPath TransitionEuler

theorem rpow_concave (a b α : ℝ) (ha : 0 < a) (hb : 0 < b) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    a ^ α ≤ b ^ α + α * b ^ (α - 1) * (a - b) := by
  have hs : -1 ≤ a / b - 1 := by have := div_pos ha hb; linarith
  have h := rpow_one_add_le_one_add_mul_self hs h0 h1
  have e : 1 + (a / b - 1) = a / b := by ring
  rw [e, Real.div_rpow ha.le hb.le] at h
  have hbα := Real.rpow_pos_of_pos hb α
  rw [div_le_iff₀ hbα] at h
  rw [Real.rpow_sub_one hb.ne']
  calc a ^ α ≤ (1 + α * (a / b - 1)) * b ^ α := h
    _ = b ^ α + α * (b ^ α / b) * (a - b) := by field_simp <;> ring

theorem log_diff_le (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  rw [← Real.log_div hx.ne' hy.ne']
  have := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have e : (x - y) / y = x / y - 1 := by rw [sub_div, div_self hy.ne']
  linarith

theorem gain_bound (α A β K0 : ℝ) (kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hK0 : 0 < K0) (hab : α * β < 1) (hkk0 : kk 0 = K0) (hkk : ∀ t, 0 < kk t)
    (hcc : ∀ t, 0 < A * kk t ^ α - kk (t + 1)) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t *
        (Real.log (A * kk t ^ α - kk (t + 1)) - Real.log (cpath α A β K0 t)) ≤
      -(β ^ T * (kk (T + 1) - kpath α A β K0 (T + 1)) / cpath α A β K0 T) := by
  induction T with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul]
    have hc0 := cons_pos α A β K0 hα hA hβ hK0 hab 0
    have hl := log_diff_le _ _ (hcc 0) hc0
    have hr := TransitionEuler.resources α A β K0 0
    simp only [zero_add] at hr hl
    have e : kpath α A β K0 0 = K0 := rfl
    rw [e] at hr
    rw [hkk0] at hl ⊢
    have key : A * K0 ^ α - kk 1 - cpath α A β K0 0 = -(kk 1 - kpath α A β K0 1) := by
      linarith
    rw [key, neg_div] at hl
    exact hl
  | succ T ih =>
    rw [sum_range_succ]
    have hk : 0 < kpath α A β K0 (T + 1) := path_pos α A β K0 hα hA hβ hK0 (T + 1)
    have hx := cons_pos α A β K0 hα hA hβ hK0 hab T
    have hy := cons_pos α A β K0 hα hA hβ hK0 hab (T + 1)
    have heu := euler α A β K0 hα hA hβ hK0 T
    have hr := TransitionEuler.resources α A β K0 (T + 1)
    have hm : 0 < mpk α A (kpath α A β K0 (T + 1)) := by
      unfold mpk; exact mul_pos (mul_pos hα hA) (Real.rpow_pos_of_pos hk _)
    have hconc := rpow_concave (kk (T + 1)) (kpath α A β K0 (T + 1)) α (hkk (T + 1)) hk hα.le hα1.le
    have hdiff : A * kk (T + 1) ^ α - kk (T + 1 + 1) - cpath α A β K0 (T + 1) ≤
        mpk α A (kpath α A β K0 (T + 1)) * (kk (T + 1) - kpath α A β K0 (T + 1)) - (kk (T + 1 + 1) - kpath α A β K0 (T + 1 + 1)) := by
      have hA' := mul_le_mul_of_nonneg_left hconc hA.le
      unfold mpk
      nlinarith [hA', hr]
    have hl := log_diff_le _ _ (hcc (T + 1)) hy
    have hbp : 0 ≤ β ^ (T + 1) := pow_nonneg hβ.le _
    have h1 : β ^ (T + 1) * (Real.log (A * kk (T + 1) ^ α - kk (T + 1 + 1)) -
        Real.log (cpath α A β K0 (T + 1))) ≤
        β ^ (T + 1) * ((mpk α A (kpath α A β K0 (T + 1)) * (kk (T + 1) - kpath α A β K0 (T + 1)) -
          (kk (T + 1 + 1) - kpath α A β K0 (T + 1 + 1))) / cpath α A β K0 (T + 1)) := by
      apply mul_le_mul_of_nonneg_left _ hbp
      exact hl.trans (div_le_div_of_nonneg_right hdiff hy.le)
    have h2 : β ^ (T + 1) * ((mpk α A (kpath α A β K0 (T + 1)) * (kk (T + 1) - kpath α A β K0 (T + 1)) -
          (kk (T + 1 + 1) - kpath α A β K0 (T + 1 + 1))) / cpath α A β K0 (T + 1)) =
        β ^ T * (kk (T + 1) - kpath α A β K0 (T + 1)) / cpath α A β K0 T -
          β ^ (T + 1) * (kk (T + 1 + 1) - kpath α A β K0 (T + 1 + 1)) /
            cpath α A β K0 (T + 1) := by
      have h3 := hm.ne'
      have h4 := hx.ne'
      have h5 := hβ.ne'
      rw [heu]
      field_simp
      ring
    linarith

theorem gain_le_tail (α A β K0 : ℝ) (kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hK0 : 0 < K0) (hab : α * β < 1) (hkk0 : kk 0 = K0) (hkk : ∀ t, 0 < kk t)
    (hcc : ∀ t, 0 < A * kk t ^ α - kk (t + 1)) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t *
        (Real.log (A * kk t ^ α - kk (t + 1)) - Real.log (cpath α A β K0 t)) ≤
      β ^ T * (α * β / (1 - α * β)) := by
  have hg := gain_bound α A β K0 kk hα hα1 hA hβ hK0 hab hkk0 hkk hcc T
  have hx := cons_pos α A β K0 hα hA hβ hK0 hab T
  have hpos : 0 ≤ β ^ T * kk (T + 1) / cpath α A β K0 T :=
    div_nonneg (mul_nonneg (pow_nonneg hβ.le _) (hkk _).le) hx.le
  have hkey : β ^ T * kpath α A β K0 (T + 1) / cpath α A β K0 T =
      β ^ T * (α * β / (1 - α * β)) := by
    have hp := Real.rpow_pos_of_pos (path_pos α A β K0 hα hA hβ hK0 T) α
    have h1 : (1 - α * β) ≠ 0 := by linarith
    show β ^ T * (α * A * β * kpath α A β K0 T ^ α) /
      ((1 - α * β) * A * kpath α A β K0 T ^ α) = _
    field_simp
  have e : -(β ^ T * (kk (T + 1) - kpath α A β K0 (T + 1)) / cpath α A β K0 T) =
      β ^ T * kpath α A β K0 (T + 1) / cpath α A β K0 T -
        β ^ T * kk (T + 1) / cpath α A β K0 T := by ring
  linarith

end TransitionOptimal

#print axioms TransitionOptimal.rpow_concave
#print axioms TransitionOptimal.log_diff_le
#print axioms TransitionOptimal.gain_bound
#print axioms TransitionOptimal.gain_le_tail
