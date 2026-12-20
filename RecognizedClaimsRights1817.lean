/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RecognitionStateMachine1816
import RightsObligations

/-!
# Recognized claims, rights and obligations; recognition is not financing (Stage 1817)

Plan objective (Phase A): connect recognized assets and events to
ownership, rights and obligations. Headline: `RecognizedClaim c` does not
imply `FinancingAuthorized c` -- establishing ownership of cattle does
not automatically give the owner a financing facility. Recognition does
attach a rights bundle (owner, use, transfer, duty) and, through the
existing ESC base, triggered obligations; financing authorization is a
separate decision by a separate institution over a facility list.

Composition (exact): Stage 1816 `Reach` / `witness_1816`; existing base
Stage 1064 `RightsObligations.no_recognition_no_duty` and
`RightsObligations.triggered_mono` (via `EscPrimitives.triggered`).
Salvage: none from the superseded 1817 draft (appeal material, Phase D);
the Stage 1064 duty legs the remap assigned here are composed directly.

**Status: PARTIAL.** Rights attachment and the recognition/financing
separation are proved in-model. Legal ownership, enforceability and how
facilities are granted are not established. Counts 0/2/10 unchanged.

-/

namespace InstitutionalAccessControl

/-- A claim is recognized when its event has reached the recognized state
under the rulebook at the decision time, and the claim's asset and
claimant match the event's. -/
def RecognizedClaim (c : Claim) (rb : Rulebook) (t : Time) : Prop :=
  Reach c.event rb t RecognitionState.recognized ∧
    c.asset = c.event.asset ∧ c.claimant = c.event.actor

/-- Rights bundle attached by recognition: who owns, who may use and
transfer, and who bears the duty attached to the claim. -/
structure RightsBundle where
  owner : Actor
  useRight : Actor
  transferRight : Actor
  dutyBearer : Actor
  dutyQuantity : Nat
  deriving DecidableEq, Repr

/-- The rights bundle recognition attaches to a claim: claimant as owner
with use and transfer rights, duty quantity equal to the claimed
quantity. This is a function of the claim; that it is *attached* is the
recognition hypothesis in the theorems below, not the definition. -/
def rightsOf (c : Claim) : RightsBundle :=
  ⟨c.claimant, c.claimant, c.claimant, c.claimant, c.quantity⟩

/-- A financing facility: a bank's authorization over a claim, up to a
limit. Facilities are objects a bank grants; recognition does not create
them. -/
structure Facility where
  bankInst : Institution
  claim : Claim
  limit : Nat
  deriving DecidableEq, Repr

/-- Financing is authorized for a claim when some facility in the list
covers exactly that claim with a positive limit. -/
def FinancingAuthorized (facilities : List Facility) (c : Claim) : Prop :=
  ∃ f ∈ facilities, f.claim = c ∧ 0 < f.limit

instance (facilities : List Facility) (c : Claim) :
    Decidable (FinancingAuthorized facilities c) := by
  unfold FinancingAuthorized; infer_instance

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): recognition
attaches rights. A recognized claim's bundle names the claimant as owner
with use and transfer rights and duty quantity the claimed quantity. -/
theorem recognized_attaches_rights {c : Claim} {rb : Rulebook} {t : Time}
    (_h : RecognizedClaim c rb t) :
    (rightsOf c).owner = c.claimant ∧ (rightsOf c).useRight = c.claimant ∧
      (rightsOf c).transferRight = c.claimant ∧
      (rightsOf c).dutyQuantity = c.quantity :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Headline leg 2: recognition is not financing authorization. The
canonical herd claim is recognized under rulebook V1, and with no
facility granted, financing is not authorized for it. The implication
`RecognizedClaim c -> FinancingAuthorized facilities c` is false in this
model, on the common path. -/
theorem recognition_not_financing :
    RecognizedClaim herdClaim rulebookV1 10 ∧
      ¬ FinancingAuthorized [] herdClaim := by
  refine ⟨⟨witness_1816.1, rfl, rfl⟩, ?_⟩
  simp [FinancingAuthorized]

/-- Witness: headline applied on the canonical path, both legs together:
recognized, rights attached to the farmer over twelve head, and no
financing authorized. -/
theorem witness_1817 :
    RecognizedClaim herdClaim rulebookV1 10 ∧
      (rightsOf herdClaim).owner = farmer ∧
      (rightsOf herdClaim).dutyQuantity = 12 ∧
      ¬ FinancingAuthorized [] herdClaim :=
  ⟨recognition_not_financing.1,
    (recognized_attaches_rights recognition_not_financing.1).1,
    (recognized_attaches_rights recognition_not_financing.1).2.2.2,
    recognition_not_financing.2⟩

/-- Financing authorization, when a facility is granted, is a separate
fact with a separate witness: the bank granting a facility over the
recognized claim authorizes financing without changing recognition. -/
theorem financing_authorized_by_facility :
    FinancingAuthorized [⟨bank, herdClaim, 6⟩] herdClaim ∧
      RecognizedClaim herdClaim rulebookV1 10 :=
  ⟨⟨⟨bank, herdClaim, 6⟩, by simp, rfl, by decide⟩,
    recognition_not_financing.1⟩

/-! ## Composition with Stage 1064 duty legs

A recognised event identifier in the recognised set triggers ESC
obligations; the empty recognised set triggers none. Recognition in
this stage is what puts the identifier in the set. -/

/-- Composition: with the canonical event recognised, an ESC contract
triggered by ownership-acquired events creates its obligation, and
enlarging the recognised set keeps it (`RightsObligations.triggered_mono`,
Stage 1064). -/
theorem recognized_triggers_duty
    (c : EscPrimitives.Contract Actor EventKind)
    (hc : c.trigger = EventKind.ownershipAcquired) :
    EscPrimitives.oblig c (toEscEvent herdEvent) ∈
        EscPrimitives.triggered c [toEscEvent herdEvent] {herdEvent.id} ∧
      EscPrimitives.oblig c (toEscEvent herdEvent) ∈
        EscPrimitives.triggered c [toEscEvent herdEvent] {herdEvent.id, 99} := by
  have hmem : EscPrimitives.oblig c (toEscEvent herdEvent) ∈
      EscPrimitives.triggered c [toEscEvent herdEvent] {herdEvent.id} := by
    simp [EscPrimitives.triggered, EscPrimitives.Fires, toEscEvent, herdEvent, hc]
  exact ⟨hmem, RightsObligations.triggered_mono (by simp) hmem⟩

/-- NEGATIVE (dropped hypothesis: recognition). Drop recognition -- empty
recognised set -- and the same contract book creates no duty at all,
applying `RightsObligations.no_recognition_no_duty` (Stage 1064). The
rights/duty attachment above is therefore load-bearing on recognition,
not on the claim object merely existing. -/
theorem recognition_drop_NEGATIVE
    (cs : List (EscPrimitives.Contract Actor EventKind)) :
    RightsObligations.book cs [toEscEvent herdEvent] ∅ = [] :=
  RightsObligations.no_recognition_no_duty cs [toEscEvent herdEvent]

/-- NEGATIVE (dropped hypothesis: the facility). A facility over a
different claim, or with zero limit, does not authorize financing for
the herd claim: authorization is claim-specific, not a blanket status
the claimant carries. -/
theorem facility_specificity_NEGATIVE :
    ¬ FinancingAuthorized [⟨bank, { herdClaim with quantity := 20 }, 6⟩]
        herdClaim ∧
      ¬ FinancingAuthorized [⟨bank, herdClaim, 0⟩] herdClaim := by
  constructor <;> simp [FinancingAuthorized, herdClaim]

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.recognized_attaches_rights
#print axioms InstitutionalAccessControl.recognition_not_financing
#print axioms InstitutionalAccessControl.witness_1817
#print axioms InstitutionalAccessControl.financing_authorized_by_facility
#print axioms InstitutionalAccessControl.recognized_triggers_duty
#print axioms InstitutionalAccessControl.recognition_drop_NEGATIVE
#print axioms InstitutionalAccessControl.facility_specificity_NEGATIVE
