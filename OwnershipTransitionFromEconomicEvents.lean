/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RecognitionTransitions

/-!
# Ownership transition from economic events (Stage 1544)

TEER roadmap 1517--1616, Milestone 33 (1537--1546), productive ownership, Stage 1544: `OwnershipTransitionFromEconomicEvents`.
Separate draft in `workspace/drafts-1517-1616/`; not integrated into the
formal library, and neighbouring draft stages are prose-cited only, not
imported. Roadmap requirement: Connect recognised production and investment events to changes in rights.

Overlap: landed `RecognitionTransitions`, `EventsToStates` and `EconomicEventRecognition` already connect events to recognised states; this file is a bridge/interface layer joining a scalar rights increment to the landed recognised-set step.

**Results.**

* `rightsIncrement`
* `shareAfterEvent`
* `share_after_event_eq`
* `increment_mono`
* `unrecognised_event_no_rights_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal result of this layer with `cited_leg`,
the landed result cited whole and not re-derived.

**Supplied:** the initial share, the recognised quantity, the unit price, and the recognised-set step in the cited leg.
**Derived:** the rights increment, the post-event share, monotonicity in the recognised quantity, and the NEGATIVE.

**Built on.** `RecognitionTransitions`: `RecognitionTransitions.step_card`, cited whole through
`cited_leg` and composed in `headline`.

**Status: PARTIAL.** The stated layer above is complete as stated. Not
yet joined: the full canonical TEER state and transition, derivation of
the supplied quantities from earlier TEER stages, empirical measurement,
and integration with neighbouring stages.

**Not claimed.** No claim that recognition is truthful, that the unit price is fair, or that unrecognised production creates no moral claim. Witness numbers are stated numbers, not measurements.
-/

namespace OwnershipTransitionFromEconomicEvents

noncomputable section

def rightsIncrement (recognised price : ℝ) : ℝ := recognised * price

def shareAfterEvent (share recognised price : ℝ) : ℝ :=
  share + rightsIncrement recognised price

theorem share_after_event_eq (share recognised price : ℝ) :
    shareAfterEvent share recognised price = share + recognised * price := by
  unfold shareAfterEvent rightsIncrement; ring

theorem increment_mono (r₁ r₂ price : ℝ) (hr : r₁ ≤ r₂) (hp : 0 ≤ price) :
    rightsIncrement r₁ price ≤ rightsIncrement r₂ price := by
  unfold rightsIncrement
  exact mul_le_mul_of_nonneg_right hr hp

/-- NEGATIVE: with nothing recognised the rights increment is zero,
however much was actually produced; recognition gates the transition. -/
theorem unrecognised_event_no_rights_NEGATIVE :
    rightsIncrement 0 7 = 0 ∧ shareAfterEvent 10 0 7 = 10 ∧ (0 : ℝ) < 100 := by
  unfold shareAfterEvent rightsIncrement; norm_num

/-- Cited landed leg: one recognition step adds exactly one recognised
event (`RecognitionTransitions.step_card`), cited whole. -/
theorem cited_leg {adm : ℕ → Prop} {s t : List ℕ}
    (h : RecognitionTransitions.Step adm s t) :
    t.toFinset.card = s.toFinset.card + 1 :=
  RecognitionTransitions.step_card h

theorem headline {adm : ℕ → Prop} {s t : List ℕ}
    (h : RecognitionTransitions.Step adm s t)
    (share recognised price : ℝ) :
    shareAfterEvent share recognised price = share + recognised * price ∧
    t.toFinset.card = s.toFinset.card + 1 :=
  ⟨share_after_event_eq share recognised price, cited_leg h⟩

theorem witness_concrete :
    rightsIncrement 12 3 = 36 ∧ shareAfterEvent 10 12 3 = 46 := by
  unfold shareAfterEvent rightsIncrement; norm_num

#print axioms OwnershipTransitionFromEconomicEvents.rightsIncrement
#print axioms OwnershipTransitionFromEconomicEvents.shareAfterEvent
#print axioms OwnershipTransitionFromEconomicEvents.share_after_event_eq
#print axioms OwnershipTransitionFromEconomicEvents.increment_mono
#print axioms OwnershipTransitionFromEconomicEvents.unrecognised_event_no_rights_NEGATIVE
#print axioms OwnershipTransitionFromEconomicEvents.cited_leg
#print axioms OwnershipTransitionFromEconomicEvents.headline
#print axioms OwnershipTransitionFromEconomicEvents.witness_concrete

end

end OwnershipTransitionFromEconomicEvents
