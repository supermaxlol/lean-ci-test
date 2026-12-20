/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RecursivePoliticalEconomyCapstone1880

/-!
# Verifiable claim semantics: a claim is not a true fact (Stage 1881)

Plan objective (Wave I, governing plan 1881-1960): define claims about
people, assets, events and institutions. A `VerifiableClaim` is a
proposition asserted about a subject; it is not a true fact, not an
attestation, not a credential and not a recognition. Material truth
stays where Stages 1813/1819 put it: in `ClaimTrue` over a `World`.
The canonical verifiable claim is the farmer/herd ownership claim of
the one common path, bridged explicitly to `herdClaim`; the overstated
twenty-head variant is a perfectly well-formed claim object that is
not true, and the same claim object is true in the canonical world
and not true in an empty world, so truth is not a field of the claim.

Composition (exact): imports `RecursivePoliticalEconomyCapstone1880`
(Phases A-J on one path); applies `claimTrue_canonical`,
`valid_recognition_case`, `recognition_not_financing`,
`reality_is_not_recognition`. Salvage: superseded index drafts
`batch1877-1884/Credential1881` and `batch1885-1892/*` audited,
0 keep as-is; their claim/credential objects are not reused (see
OVERLAP_AUDIT_1881_1888.md).

**Status: PARTIAL** (in-model legs proved; PROVED-CONDITIONAL on the
supplied canonical world/objects). No real person, asset or adopting
institution is represented; material/normative validity OPEN.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- What a verifiable claim is about: a person, an asset, an event or
an institution (plan Wave I, Stage 1881). Reuses the Phase A entity
types; no second actor/asset/event ontology is introduced. -/
inductive ClaimSubject where
  | person (actor : Actor)
  | asset (asset : Asset)
  | event (event : Event)
  | institution (institution : Institution)
  deriving DecidableEq, Repr

/-- What is asserted about the subject. A predicate names the
proposition; asserting it does not make it true. -/
inductive ClaimPredicate where
  | ownsQuantity
  | holdsQualification
  | eventOccurred
  | institutionAuthorised
  deriving DecidableEq, Repr

/-- A verifiable claim: an identified proposition about a subject,
asserted at a time. Deliberately no truth, issuer, signature or
validity field: those are Stages 1883-1887 and Stage 1819, separate
questions that must not collapse into the claim object. -/
structure VerifiableClaim where
  id : Nat
  subject : ClaimSubject
  predicate : ClaimPredicate
  quantity : Nat
  assertedAt : Time
  deriving DecidableEq, Repr

/-- Canonical claim on the common path: the farmer owns twelve head,
asserted at time 4, when the canonical observation/record were made. -/
def canonicalVerifiableClaim : VerifiableClaim :=
  ⟨1881, ClaimSubject.person farmer, ClaimPredicate.ownsQuantity, 12, 4⟩

/-- The same proposition stated about the asset, the event and the
institution: all four plan subject kinds over the same path objects. -/
def herdAssetClaim : VerifiableClaim :=
  ⟨18811, ClaimSubject.asset herd, ClaimPredicate.ownsQuantity, 12, 4⟩

def herdEventClaim : VerifiableClaim :=
  ⟨18812, ClaimSubject.event herdEvent, ClaimPredicate.eventOccurred, 12, 4⟩

def registryClaim : VerifiableClaim :=
  ⟨18813, ClaimSubject.institution registry,
    ClaimPredicate.institutionAuthorised, 1, 4⟩

/-- Overstated variant: twenty head, same subject and predicate. A
well-formed claim object whose proposition is not true (Stage 1820
case 2, bridged below). -/
def overstatedVerifiableClaim : VerifiableClaim :=
  { canonicalVerifiableClaim with id := 18814, quantity := 20 }

/-- Bridge to the Phase A claim ontology: a verifiable ownership claim
matches a Stage 1813 `Claim` when subject, quantity and kind agree.
Bridge, not identification: `Claim` carries event/claimant structure
the verifiable claim does not, and vice versa for assertedAt. -/
def MatchesPhaseAClaim (c : VerifiableClaim) (p : Claim) : Prop :=
  c.subject = ClaimSubject.person p.claimant ∧
    c.quantity = p.quantity ∧
    c.predicate = ClaimPredicate.ownsQuantity ∧
    p.kind = ClaimKind.ownership

/-- Headline (PARTIAL as a stage, proved in-model): all four subject
kinds are exhibited on the one path; the canonical claim bridges to
`herdClaim` and that proposition is materially true in the canonical
world (Stage 1819 `claimTrue_canonical` applied, not restated); the
overstated claim bridges to `overstatedClaim` and is not true. Claim
existence and claim truth are separate legs. -/
theorem verifiableClaimSemantics1881_PARTIAL :
    canonicalVerifiableClaim.subject = ClaimSubject.person farmer ∧
      herdAssetClaim.subject = ClaimSubject.asset herd ∧
      herdEventClaim.subject = ClaimSubject.event herdEvent ∧
      registryClaim.subject = ClaimSubject.institution registry ∧
      MatchesPhaseAClaim canonicalVerifiableClaim herdClaim ∧
      ClaimTrue canonicalWorld herdClaim ∧
      MatchesPhaseAClaim overstatedVerifiableClaim overstatedClaim ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim :=
  ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, claimTrue_canonical,
    ⟨rfl, rfl, rfl, rfl⟩, valid_rejection_case.2.1⟩

/-- Witness (Test A): the headline on the common path, composed with
the gate leg: the canonical claim's Phase A counterpart is recognised
and approved, and recognition still does not authorise financing
(Stage 1817). A verifiable claim is upstream of all of that. -/
theorem witness_1881 :
    MatchesPhaseAClaim canonicalVerifiableClaim herdClaim ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.approved ∧
      ¬ FinancingAuthorized [] herdClaim :=
  ⟨verifiableClaimSemantics1881_PARTIAL.2.2.2.2.1,
    valid_recognition_case.1, valid_recognition_case.2.2.1,
    recognition_not_financing.2⟩

/-- NEGATIVE (Test B, dropped hypothesis: the material leg). Drop
`ClaimTrue` and claim-object existence alone would carry the
overstated claim: it is well-formed, bridges to a Phase A claim, and
its proposition is false. Composed with Stage 1813: a record, and
hence a claim, can exist for an event that never happened. -/
theorem claim_object_not_truth_NEGATIVE :
    MatchesPhaseAClaim overstatedVerifiableClaim overstatedClaim ∧
      overstatedVerifiableClaim.quantity = 20 ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim ∧
      (∃ (w : World) (e : Event) (recs : List Record),
        RecordedIn recs e ∧ ¬ EventExists w e) :=
  ⟨verifiableClaimSemantics1881_PARTIAL.2.2.2.2.2.2.1, rfl,
    valid_rejection_case.2.1, reality_is_not_recognition.2⟩

/-- Hollow audit (Test D): the identical claim object and Phase A
counterpart are true in the canonical world and not true in an empty
world. Truth is therefore not a supplied field, structure component
or unfolded definition of the claim; it is a relation to a world. -/
theorem claim_truth_not_a_field_hollow :
    ClaimTrue canonicalWorld herdClaim ∧
      ¬ ClaimTrue ⟨[], []⟩ herdClaim ∧
      canonicalVerifiableClaim.quantity = herdClaim.quantity := by
  refine ⟨claimTrue_canonical, ?_, rfl⟩
  intro h
  simp [ClaimTrue, EventExists] at h

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.verifiableClaimSemantics1881_PARTIAL
#print axioms InstitutionalAccessControl.witness_1881
#print axioms InstitutionalAccessControl.claim_object_not_truth_NEGATIVE
#print axioms InstitutionalAccessControl.claim_truth_not_a_field_hollow
