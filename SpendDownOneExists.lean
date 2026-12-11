/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import SpendDownOne

/-!
# When the one-date spend-down applies (Stage 926)

Stage 915 proved the one-date plan optimal under conditions on the saving `s`. Here the
conditions are stated in terms of starting wealth alone, with `s` given by Stage 915's formula
`s = (β R W0 - y) / (R (1 + β))`.

* `first_cons`: the plan's first consumption is `(R W0 + y) / (R (1 + β))`, always positive.
* `spend_down_exists`: if `y ≤ β R W0` (wealth is large enough to save) and
  `(β R)^2 (R W0 + y) ≤ y R (1 + β)` (not so large that saving for two dates is better), the
  one-date plan with that `s` is optimal among all no-borrowing plans at every horizon.

So for a whole interval of starting wealth the optimal no-borrowing plan is known in closed form.
Below the interval the household consumes its wealth and then its grant (Stage 907). Above it,
Stage 920 covers longer plans.

**Not claimed here.** That the intervals for all lengths `n` cover every starting wealth.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace SpendDownOneExists
open ConstrainedEuler SpendDownOne

theorem first_cons (β R W0 y : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    W0 - (β * R * W0 - y) / (R * (1 + β)) = (R * W0 + y) / (R * (1 + β)) := by
  have hne : R * (1 + β) ≠ 0 := by positivity
  field_simp
  ring

/-- **The one-date plan is optimal on an explicit interval of starting wealth.** -/
theorem spend_down_exists (β R W0 y : ℝ) (a : ℕ → ℝ) (hβ : 0 < β) (hR : 0 < R)
    (hβR : β * R ≤ 1) (hy : 0 < y) (hlow : y ≤ β * R * W0)
    (hcap : (β * R) ^ 2 * (R * W0 + y) ≤ y * (R * (1 + β)))
    (ha : ∀ t, 0 ≤ a t) (hca : ∀ t, 0 < cons R W0 (fun _ => y) a t) (T : ℕ) :
    ∑ t ∈ range (T + 2), β ^ t * Real.log (cons R W0 (fun _ => y) a t) ≤
      ∑ t ∈ range (T + 2), β ^ t * Real.log
        (cons R W0 (fun _ => y) (plan ((β * R * W0 - y) / (R * (1 + β)))) t) := by
  have hq : 0 < β * R := mul_pos hβ hR
  have hW0 : 0 < W0 := by
    by_contra h
    have h := not_lt.1 h
    nlinarith
  have hden : 0 < R * (1 + β) := by positivity
  set s := (β * R * W0 - y) / (R * (1 + β)) with hsdef
  have hs : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hc0eq : W0 - s = (R * W0 + y) / (R * (1 + β)) := first_cons β R W0 y hβ hR
  have hc0 : 0 < W0 - s := by rw [hc0eq]; positivity
  obtain ⟨key, heu0⟩ := explicit_saving β R W0 y hβ hR hc0
  have hc1 : 0 < R * s + y := by rw [key]; positivity
  have heu1 : β * R * (R * s + y) ≤ y := by
    rw [key, hc0eq]
    have e : β * R * (β * R * ((R * W0 + y) / (R * (1 + β)))) =
        (β * R) ^ 2 * (R * W0 + y) / (R * (1 + β)) := by ring
    rw [e, div_le_iff₀ hden]
    exact hcap
  exact spend_down_optimal β R W0 y s a hβ hβR hs hy hc0 hc1 heu0 heu1 ha hca T

end SpendDownOneExists

#print axioms SpendDownOneExists.first_cons
#print axioms SpendDownOneExists.spend_down_exists
