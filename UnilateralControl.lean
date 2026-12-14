/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import VotingPower
import GrantKeepsEveryone
import ShareFloor

/-!
# Mechanisms against unilateral control (Stage 1084)

Weights and decisive coalitions as in Stage 1081.

* `no_dictator_of_bound`: if every member's weight is at most `q W`, no member decides alone.
* `cap_blocks`: counting votes as `min (w i) κ` with a cap `κ` no larger than `q` times the
  counted total leaves no member decisive alone, whatever the holdings.
* `cap_dictator_contrast` (NEGATIVE without the cap): a member with more than `q W` decides alone.

**Built on earlier stages.** The equal grant keeps every household's share above a positive floor
(Stage 904, `floor_pos_904`, `not_vanish_904`), and the voted pooling rate keeps a share floor
(Stage 781, `share_floor_781`), so no holder is pushed out. Properness of the quota is
Stage 1081 (`quota_proper_1081`).

**Not claimed here.** That caps cannot be evaded by splitting holdings among nominees.
-/

noncomputable section
open scoped BigOperators

namespace UnilateralControl

open VotingPower

variable {ι : Type*} [Fintype ι]

theorem no_dictator_of_bound {w : ι → ℝ} {q : ℝ} (h : ∀ i, w i ≤ q * weight w Finset.univ)
    (i : ι) : ¬ Decisive w q {i} := by
  rw [single_decisive_iff]; exact not_lt.mpr (h i)

def capped (w : ι → ℝ) (κ : ℝ) : ι → ℝ := fun i => min (w i) κ

theorem cap_blocks {w : ι → ℝ} {q κ : ℝ} (hκ : κ ≤ q * weight (capped w κ) Finset.univ)
    (i : ι) : ¬ Decisive (capped w κ) q {i} :=
  no_dictator_of_bound (fun _ => (min_le_right _ _).trans hκ) i

/-- **NEGATIVE without the cap.** -/
theorem cap_dictator_contrast {w : ι → ℝ} {q : ℝ} {i : ι} (h : q * weight w Finset.univ < w i) :
    Decisive w q {i} := (single_decisive_iff w q i).mpr h

alias quota_proper_1081 := VotingPower.quota_proper
alias floor_pos_904 := GrantKeepsEveryone.floor_pos
alias not_vanish_904 := GrantKeepsEveryone.not_vanish
alias share_floor_781 := ShareFloor.share_floor

end UnilateralControl

#print axioms UnilateralControl.no_dictator_of_bound
#print axioms UnilateralControl.cap_blocks
#print axioms UnilateralControl.cap_dictator_contrast
