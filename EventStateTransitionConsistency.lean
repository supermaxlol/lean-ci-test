/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EventsToStates

/-!
# EventStateTransitionConsistency (Stage 1551)

TEER roadmap 1517--1616, Stage 1551: `EventStateTransitionConsistency`. Separate draft, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `EventsToStates.state_valid` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `EventsToStates.state_valid`)
* `inclusion_not_symmetric_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace EventStateTransitionConsistency

noncomputable section

theorem headline {A K : Type*} {h : List (EscPrimitives.Event K)}
    {auth : Finset A} {k w : ℕ} {r : ℕ → A → Bool} {tf : ℕ → ℕ}
    {upholds closed : ℕ → Prop} {s : DisputeFinality.St}
    (hs : DisputeFinality.Reach (EscTransition.admRule h auth k w r tf)
      upholds closed s) :
    s.paid ⊆ s.recog := by
  have hv := EventsToStates.state_valid hs
  exact hv.1.trans hv.2.1

/-- NEGATIVE boundary for the bridge statement. -/
theorem inclusion_not_symmetric_NEGATIVE :
    ({0} : Finset ℕ) ⊆ {0, 1} ∧ ¬ (({0, 1} : Finset ℕ) ⊆ {0}) := by
  decide

theorem witness_concrete {A K : Type*} {h : List (EscPrimitives.Event K)}
    {auth : Finset A} {k w : ℕ} {r : ℕ → A → Bool} {tf : ℕ → ℕ}
    {upholds closed : ℕ → Prop} {s : DisputeFinality.St}
    (hs : DisputeFinality.Reach (EscTransition.admRule h auth k w r tf)
      upholds closed s) :
    s.paid ⊆ s.fin ∧ s.fin ⊆ s.recog := by
  have hv := EventsToStates.state_valid hs
  exact ⟨hv.1, hv.2.1⟩

#print axioms EventStateTransitionConsistency.headline
#print axioms EventStateTransitionConsistency.inclusion_not_symmetric_NEGATIVE
#print axioms EventStateTransitionConsistency.witness_concrete

end

end EventStateTransitionConsistency
