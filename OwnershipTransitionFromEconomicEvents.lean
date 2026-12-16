/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StatesToRights
import ComputeEventStateContracts

/-!
# Ownership transition from economic events (Stage 1544)

TEER roadmap 1517--1616, Milestone 33 (1537--1546), productive ownership, Stage 1544: `OwnershipTransitionFromEconomicEvents`.
Integrated stage in `workspace/drafts-1517-1616/`; integrated into the
formal library, and neighbouring stages are prose-cited only, not
imported. Roadmap requirement: Connect recognised production and investment events to changes in rights.

Overlap: landed `RecognitionTransitions`, `EventsToStates` and `EconomicEventRecognition` already connect events to recognised states; this file is a bridge/interface layer joining a scalar rights increment to the landed recognised-set step.

**Results.**

* `rightsIncrement`
* `shareAfterEvent`
* `share_after_event_eq`
* `increment_mono`
* `unrecognised_event_no_rights_NEGATIVE`
* `headline` (proof uses `StatesToRights.rights_balance`)
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above.

**Supplied:** the initial share, the recognised quantity, the unit price, and the recognised-set step in the headline.
**Derived:** the rights increment, the post-event share, monotonicity in the recognised quantity, and the NEGATIVE.

**Built on.** `StatesToRights.rights_balance`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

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
however much was actually produced; recognition gates the transition.
The recognised contrast at the same price is positive. -/
theorem unrecognised_event_no_rights_NEGATIVE :
    rightsIncrement 0 7 = 0 ∧ shareAfterEvent 10 0 7 = 10 ∧
    rightsIncrement 100 7 = 700 := by
  unfold shareAfterEvent rightsIncrement; norm_num

theorem headline {P K : Type*} [DecidableEq K] [DecidableEq P] [Fintype P]
    (cs : List (EscPrimitives.Contract P K)) (h : List (EscPrimitives.Event K))
    (R : Finset ℕ) :
    rightsIncrement (((∑ p, RightsObligations.duty (RightsObligations.book cs h R) p) : ℕ) : ℝ) 1 =
      (((∑ p, RightsObligations.right (RightsObligations.book cs h R) p) : ℕ) : ℝ) := by
  unfold rightsIncrement
  rw [StatesToRights.rights_balance cs h R]
  simp


theorem witness_concrete :
    rightsIncrement
        (((∑ p, RightsObligations.duty
          (RightsObligations.book
            ([⟨0, 1, ComputeEventStateContracts.JobKind.done, 5⟩] :
              List (EscPrimitives.Contract (Fin 2)
                ComputeEventStateContracts.JobKind))
            ([⟨7, 0, ComputeEventStateContracts.JobKind.done⟩] :
              List (EscPrimitives.Event
                ComputeEventStateContracts.JobKind))
            {7}) p) : ℕ) : ℝ) 1 =
      (((∑ p, RightsObligations.right
          (RightsObligations.book
            ([⟨0, 1, ComputeEventStateContracts.JobKind.done, 5⟩] :
              List (EscPrimitives.Contract (Fin 2)
                ComputeEventStateContracts.JobKind))
            ([⟨7, 0, ComputeEventStateContracts.JobKind.done⟩] :
              List (EscPrimitives.Event
                ComputeEventStateContracts.JobKind))
            {7}) p) : ℕ) : ℝ) ∧
    (∑ p, RightsObligations.duty
      (RightsObligations.book
        ([⟨0, 1, ComputeEventStateContracts.JobKind.done, 5⟩] :
          List (EscPrimitives.Contract (Fin 2)
            ComputeEventStateContracts.JobKind))
        ([⟨7, 0, ComputeEventStateContracts.JobKind.done⟩] :
          List (EscPrimitives.Event
            ComputeEventStateContracts.JobKind))
        {7}) p) = 5 ∧
    rightsIncrement 12 3 = 36 ∧ shareAfterEvent 10 12 3 = 46 := by
  have h := headline (P := Fin 2)
    (K := ComputeEventStateContracts.JobKind)
    [⟨0, 1, ComputeEventStateContracts.JobKind.done, 5⟩]
    [⟨7, 0, ComputeEventStateContracts.JobKind.done⟩] {7}
  refine ⟨h, by decide, by norm_num [rightsIncrement],
    by norm_num [shareAfterEvent, rightsIncrement]⟩

#print axioms OwnershipTransitionFromEconomicEvents.rightsIncrement
#print axioms OwnershipTransitionFromEconomicEvents.shareAfterEvent
#print axioms OwnershipTransitionFromEconomicEvents.share_after_event_eq
#print axioms OwnershipTransitionFromEconomicEvents.increment_mono
#print axioms OwnershipTransitionFromEconomicEvents.unrecognised_event_no_rights_NEGATIVE
#print axioms OwnershipTransitionFromEconomicEvents.headline
#print axioms OwnershipTransitionFromEconomicEvents.witness_concrete

end

end OwnershipTransitionFromEconomicEvents
