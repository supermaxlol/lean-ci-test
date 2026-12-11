/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import SolowStep

/-!
# The saving share that maximises rest consumption (Stage 960)

At the rest stock `K_s` of Stage 951, consumption is `c(s) = (1 - s) A K_s^α`.

* `log_cons`: `log c(s) = log(1 - s) + log A + α/(1-α) · log(s A / δ)`.
* `golden_share`: for every share `0 < s < 1`, `c(s) ≤ c(α)`. Investing the capital share `α`
  gives the most consumption at rest.
* `optimal_share_below`: the optimal path of Stage 945 invests `αβ < α`, so it does not maximise
  rest consumption. Patience below one makes waiting costly.

**Not claimed here.** Anything about welfare along the path to the rest stock.
-/

noncomputable section

namespace SolowGoldenSaving
open SolowStep

def crest (α A δ s : ℝ) : ℝ := (1 - s) * A * kss α A δ s ^ α

variable {α A δ : ℝ}

theorem log_cons (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) :
    Real.log (crest α A δ s) =
      Real.log (1 - s) + Real.log A + α / (1 - α) * Real.log (s * A / δ) := by
  have hx : 0 < s * A / δ := div_pos (mul_pos hs hA) hδ
  have hk : 0 < kss α A δ s := kss_pos hA hδ hs
  unfold crest
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hk _).ne',
    Real.log_mul (by linarith) hA.ne', Real.log_rpow hk]
  unfold kss
  rw [Real.log_rpow hx]
  have : (1 - α) ≠ 0 := by linarith
  field_simp

theorem golden_share (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) (s : ℝ)
    (hs : 0 < s) (hs1 : s < 1) : crest α A δ s ≤ crest α A δ α := by
  have hp : ∀ x, 0 < x → x < 1 → 0 < crest α A δ x := fun x hx hx1 => by
    unfold crest
    exact mul_pos (mul_pos (by linarith) hA) (Real.rpow_pos_of_pos (kss_pos hA hδ hx) _)
  rw [← Real.log_le_log_iff (hp s hs hs1) (hp α hα hα1), log_cons hα1 hA hδ s hs hs1,
    log_cons hα1 hA hδ α hα hα1]
  have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0:ℝ) < 1 - s)
    (by linarith : (0:ℝ) < 1 - α))
  have h2 := Real.log_le_sub_one_of_pos (div_pos hs hα)
  rw [Real.log_div (by linarith) (by linarith)] at h1
  rw [Real.log_div hs.ne' hα.ne'] at h2
  have e1 : Real.log (s * A / δ) = Real.log s + Real.log (A / δ) := by
    rw [mul_div_assoc, Real.log_mul hs.ne' (div_pos hA hδ).ne']
  have e2 : Real.log (α * A / δ) = Real.log α + Real.log (A / δ) := by
    rw [mul_div_assoc, Real.log_mul hα.ne' (div_pos hA hδ).ne']
  rw [e1, e2]
  have h1' : (1 - α) * (Real.log (1 - s) - Real.log (1 - α)) ≤ (1 - s) - (1 - α) := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - α)
    have e : (1 - α) * ((1 - s) / (1 - α) - 1) = (1 - s) - (1 - α) := by
      field_simp
    linarith
  have h2' : α * (Real.log s - Real.log α) ≤ s - α := by
    have := mul_le_mul_of_nonneg_left h2 hα.le
    have e : α * (s / α - 1) = s - α := by field_simp
    linarith
  have hsum : (1 - α) * (Real.log (1 - s) - Real.log (1 - α)) +
      α * (Real.log s - Real.log α) ≤ 0 := by linarith
  have hq : 0 < 1 - α := by linarith
  have key : Real.log (1 - s) - Real.log (1 - α) + α / (1 - α) * (Real.log s - Real.log α) ≤ 0 := by
    have e : Real.log (1 - s) - Real.log (1 - α) + α / (1 - α) * (Real.log s - Real.log α) =
        ((1 - α) * (Real.log (1 - s) - Real.log (1 - α)) +
          α * (Real.log s - Real.log α)) / (1 - α) := by
      field_simp
    rw [e]
    exact div_nonpos_of_nonpos_of_nonneg hsum hq.le
  have e3 : Real.log (1 - s) + Real.log A + α / (1 - α) * (Real.log s + Real.log (A / δ)) -
      (Real.log (1 - α) + Real.log A + α / (1 - α) * (Real.log α + Real.log (A / δ))) =
      Real.log (1 - s) - Real.log (1 - α) + α / (1 - α) * (Real.log s - Real.log α) := by ring
  linarith

theorem optimal_share_below (hα : 0 < α) (β : ℝ) (hβ1 : β < 1) : α * β < α := by
  nlinarith

end SolowGoldenSaving

#print axioms SolowGoldenSaving.log_cons
#print axioms SolowGoldenSaving.golden_share
#print axioms SolowGoldenSaving.optimal_share_below
