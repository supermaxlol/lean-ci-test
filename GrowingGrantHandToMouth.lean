/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedEuler

/-!
# Hand-to-mouth under growing grants (Stage 913)

In the issuance economy the equal part of new shares grows with the stock, so a household's
grant can grow over time. This stage takes grants `g_t = y (1 + γ)^t` with `y > 0`, `γ ≥ 0`.

* `growing_grant_hand_to_mouth`: under the no-borrowing limit, if `β R ≤ 1 + γ`, then consuming
  each grant and saving nothing is optimal at every horizon.
* `growing_grant_value`: the value of that plan is `Σ β^t (log y + t log (1 + γ))`.
* `growth_widens_hand_to_mouth`: the condition gets weaker as `γ` grows. A household that is
  hand-to-mouth at growth `γ` stays hand-to-mouth at any faster growth.

So faster growth of grants makes more households choose to hold no capital.

**Not claimed here.** That grants in the issuance economy grow at exactly `γ` (that needs the
equal part priced at a constant value per share), and what happens when `β R > 1 + γ`.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace GrowingGrantHandToMouth
open ConstrainedEuler

def grant (y γ : ℝ) (t : ℕ) : ℝ := y * (1 + γ) ^ t

theorem grant_pos (y γ : ℝ) (hy : 0 < y) (hγ : 0 ≤ γ) (t : ℕ) : 0 < grant y γ t := by
  unfold grant; positivity

theorem htm_cons (R y γ : ℝ) (t : ℕ) :
    cons R y (grant y γ) (fun _ => 0) t = grant y γ t := by
  cases t with
  | zero => rw [cons_zero]; unfold grant; ring
  | succ t => rw [cons_succ]; ring

/-- **Consuming each growing grant is optimal when `β R ≤ 1 + γ`.** -/
theorem growing_grant_hand_to_mouth (β R y γ : ℝ) (a : ℕ → ℝ) (hβ : 0 < β) (hy : 0 < y)
    (hγ : 0 ≤ γ) (hβR : β * R ≤ 1 + γ) (ha : ∀ t, 0 ≤ a t)
    (hca : ∀ t, 0 < cons R y (grant y γ) a t) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R y (grant y γ) a t) ≤
      ∑ t ∈ range (T + 1), β ^ t * Real.log (grant y γ t) := by
  have hg : ∀ t, 0 < grant y γ (t + 1) := fun t => grant_pos y γ hy hγ (t + 1)
  have hstep : ∀ t, β * R * grant y γ t ≤ grant y γ (t + 1) := fun t => by
    have hp := grant_pos y γ hy hγ t
    have : grant y γ (t + 1) = (1 + γ) * grant y γ t := by unfold grant; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hβR hp.le
  have hgrow0 : β * R * y ≤ grant y γ 1 := by
    have := hstep 0
    simpa [grant] using this
  have h := hand_to_mouth_optimal β R y (grant y γ) a hβ hy hg hgrow0
    (fun t => hstep (t + 1)) ha hca T
  have hc : ∀ t, cons R y (grant y γ) (fun _ => 0) t = grant y γ t := htm_cons R y γ
  simpa [hc] using h

theorem growing_grant_value (y γ : ℝ) (β : ℝ) (hy : 0 < y) (hγ : 0 ≤ γ) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * Real.log (grant y γ t) =
      ∑ t ∈ range (T + 1), β ^ t * (Real.log y + t * Real.log (1 + γ)) := by
  refine sum_congr rfl fun t _ => ?_
  unfold grant
  rw [Real.log_mul hy.ne' (by positivity), Real.log_pow]

theorem growth_widens_hand_to_mouth (β R γ γ' : ℝ) (h : β * R ≤ 1 + γ) (hγ : γ ≤ γ') :
    β * R ≤ 1 + γ' := by linarith

end GrowingGrantHandToMouth

#print axioms GrowingGrantHandToMouth.grant_pos
#print axioms GrowingGrantHandToMouth.htm_cons
#print axioms GrowingGrantHandToMouth.growing_grant_hand_to_mouth
#print axioms GrowingGrantHandToMouth.growing_grant_value
#print axioms GrowingGrantHandToMouth.growth_widens_hand_to_mouth
