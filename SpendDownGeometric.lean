/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedEuler

/-!
# Spending down over many dates (Stage 920)

Stage 915 proved a one-date spend-down plan optimal. Here the household may save for any number
`n` of dates before it lives on its grant `y`, and `β R ≤ 1`.

* `budget`: for every plan, the present value of consumption to date `n` equals starting wealth
  plus the present value of grants to date `n`, minus the present value of what is still saved
  at `n`.
* `geometric_spend_down`: take a no-borrowing plan that saves nothing from date `n` on, whose
  consumption is `c0 (β R)^t` up to date `n` and `y` after. If `c0 (β R)^(n+1) ≤ y`, the plan
  beats every no-borrowing plan at every horizon from `n` on.
* `geometric_budget`: such a plan has `c0 (1 + β + ... + β^n) = W0 + y/R + ... + y/R^n`. So the
  first consumption `c0` is pinned down by wealth, grants and patience.

So the saving rule is derived for any length of spend-down: consumption falls at the factor
`β R` while the household runs its wealth down, then it lives on its grant and holds nothing.

**Not claimed here.** That a plan with nonnegative savings exists for every starting wealth
(it is assumed through the hypotheses on `b`), and the choice of `n` itself.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace SpendDownGeometric
open ConstrainedEuler

/-- **The budget identity in present value.** -/
theorem budget (R W0 : ℝ) (g a : ℕ → ℝ) (hR : R ≠ 0) (n : ℕ) :
    ∑ t ∈ range (n + 1), cons R W0 g a t / R ^ t =
      W0 + ∑ t ∈ range n, g (t + 1) / R ^ (t + 1) - a n / R ^ n := by
  induction n with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, div_one, cons_zero, range_zero,
      sum_empty]
    ring
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, cons_succ]
    have h1 : R ^ n ≠ 0 := pow_ne_zero _ hR
    rw [pow_succ]
    field_simp
    ring

/-- **A spend-down plan of any length is optimal.** -/
theorem geometric_spend_down (β R W0 y c0 : ℝ) (n : ℕ) (b a : ℕ → ℝ) (hβ : 0 < β)
    (hR : 0 < R) (hq : β * R ≤ 1) (hc0 : 0 < c0) (hy : 0 < y)
    (hb : ∀ t, 0 ≤ b t) (hbz : ∀ t, n ≤ t → b t = 0)
    (hcons : ∀ t, t ≤ n → cons R W0 (fun _ => y) b t = c0 * (β * R) ^ t)
    (hlate : ∀ t, n < t → cons R W0 (fun _ => y) b t = y)
    (hlast : c0 * (β * R) ^ (n + 1) ≤ y)
    (ha : ∀ t, 0 ≤ a t) (hca : ∀ t, 0 < cons R W0 (fun _ => y) a t) (T : ℕ) (hT : n ≤ T) :
    ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R W0 (fun _ => y) a t) ≤
      ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R W0 (fun _ => y) b t) := by
  have hq0 : 0 < β * R := mul_pos hβ hR
  have hpos : ∀ t, 0 < cons R W0 (fun _ => y) b t := by
    intro t
    rcases le_or_gt t n with h | h
    · rw [hcons t h]; positivity
    · rw [hlate t h]; exact hy
  have heqgeo : ∀ t, t < n → β * R / cons R W0 (fun _ => y) b (t + 1) =
      1 / cons R W0 (fun _ => y) b t := by
    intro t ht
    rw [hcons (t + 1) (by omega), hcons t (by omega),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have heu : ∀ t, β * R / cons R W0 (fun _ => y) b (t + 1) ≤
      1 / cons R W0 (fun _ => y) b t := by
    intro t
    rcases lt_trichotomy t n with h | h | h
    · exact (heqgeo t h).le
    · subst h
      rw [hlate (t + 1) (by omega), hcons t le_rfl,
        div_le_div_iff₀ hy (by positivity), one_mul]
      have e : c0 * (β * R) ^ (t + 1) = β * R * (c0 * (β * R) ^ t) := by ring
      linarith
    · rw [hlate (t + 1) (by omega), hlate t h]
      exact (div_le_div_iff_of_pos_right hy).2 hq
  have hslack : ∀ t, 0 < b t → β * R / cons R W0 (fun _ => y) b (t + 1) =
      1 / cons R W0 (fun _ => y) b t := by
    intro t ht
    have : t < n := by
      by_contra h
      have := hbz t (not_lt.1 h)
      linarith
    exact heqgeo t this
  have h := kkt_bound β R W0 (fun _ => y) a b hβ hb ha hpos hca heu hslack T
  rw [hbz T hT, mul_zero, zero_div, add_zero] at h
  exact h

/-- **The first consumption level is pinned down by the budget.** -/
theorem geometric_budget (β R W0 y c0 : ℝ) (n : ℕ) (b : ℕ → ℝ) (hR : 0 < R)
    (hbn : b n = 0)
    (hcons : ∀ t, t ≤ n → cons R W0 (fun _ => y) b t = c0 * (β * R) ^ t) :
    c0 * ∑ t ∈ range (n + 1), β ^ t = W0 + ∑ t ∈ range n, y / R ^ (t + 1) := by
  have h := budget R W0 (fun _ => y) b hR.ne' n
  rw [hbn, zero_div, sub_zero] at h
  rw [← h, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have htn : t ≤ n := Nat.lt_succ_iff.1 (mem_range.1 ht)
  have hRt : R ^ t ≠ 0 := pow_ne_zero _ hR.ne'
  rw [hcons t htn, mul_pow, ← mul_assoc, mul_div_assoc, div_self hRt, mul_one]

end SpendDownGeometric

#print axioms SpendDownGeometric.budget
#print axioms SpendDownGeometric.geometric_spend_down
#print axioms SpendDownGeometric.geometric_budget
