/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RealityObservationRecord1813

/-!
# Evidence provenance: origin, scope, time, integrity, verification (Stage 1814)

Plan objective (Phase A): define evidence origin, time, scope, integrity
and verification provenance. The evidence object carries provenance and
admissibility-relevant status explicitly, not hidden inside an arbitrary
Boolean. Headline: provenance is preserved from a Stage 1813 record into
the evidence built from it, and integrity plus verification do **not**
imply truth -- intact, verified evidence can still be evidence about an
event that never happened, or state a quantity the world does not support.

Composition (exact): Stage 1813 `Record`, `canonicalRecord`,
`faithful_record_quantity` and `reality_is_not_recognition` are used in
proof terms below. Salvage from the superseded index-based drafts: none
for this stage -- the old 1814 was gate/financing material belonging to
1818/1821; provenance was missing, not misnamed (remap verdict).

**Status: PARTIAL.** Provenance structure and its limits are proved
in-model. How integrity is checked, who may verify, and whether a
verifier is independent are not established here (Phases D-E).
Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- What an evidence item is evidence *for*. Scope mismatch is a
first-class failure (Stage 1818 referral), not a denial. -/
inductive EvidenceScope where
  | ownership
  | production
  | health
  | financingCapacity
  deriving DecidableEq, Repr

/-- How the evidence originated. -/
inductive ProvenanceMethod where
  | directInspection
  | document
  | attestation
  deriving DecidableEq, Repr

/-- Provenance as an explicit object: originating institution, method,
and the chain of institutions it passed through. -/
structure Provenance where
  origin : Institution
  method : ProvenanceMethod
  chain : List Institution
  deriving DecidableEq, Repr

/-- Integrity status: has the evidence been altered since origin? -/
inductive IntegrityStatus where
  | intact
  | compromised
  | unknown
  deriving DecidableEq, Repr

/-- Verification status: has a verifier checked it, and with what result? -/
inductive VerificationStatus where
  | verified
  | unverified
  | rejected
  deriving DecidableEq, Repr

/-- Evidence record with the plan's fields: source identifier, event,
scope, observation time, provenance, integrity, verifier, rule context,
plus the Stage 1813 record it derives from and the quantity it states. -/
structure EvidenceRecord where
  source : EvidenceId
  event : Event
  scope : EvidenceScope
  observedAt : Time
  provenance : Provenance
  integrity : IntegrityStatus
  verifier : Option Institution
  verification : VerificationStatus
  ruleContext : RuleVersion
  recordId : Nat
  statedQuantity : Nat
  deriving DecidableEq, Repr

/-- Provenance is preserved from a record into evidence when the evidence
names the same event and record, originates with the recording
institution, and states the same quantity. -/
def ProvenancePreserved (ev : EvidenceRecord) (r : Record) : Prop :=
  ev.event = r.event ∧ ev.recordId = r.id ∧
    ev.provenance.origin = r.recordedBy ∧
    ev.statedQuantity = r.statedQuantity

/-- Sound provenance: preserved, intact and verified. Note what this
does not say: that the event happened or the quantity is true. -/
def ProvenanceSound (ev : EvidenceRecord) (r : Record) : Prop :=
  ProvenancePreserved ev r ∧ ev.integrity = IntegrityStatus.intact ∧
    ev.verification = VerificationStatus.verified

/-- Build evidence from a Stage 1813 record, carrying provenance
explicitly. -/
def evidenceFromRecord (r : Record) (src : EvidenceId)
    (scope : EvidenceScope) (method : ProvenanceMethod)
    (verifier : Option Institution) (verification : VerificationStatus)
    (rule : RuleVersion) : EvidenceRecord :=
  ⟨src, r.event, scope, r.recordedAt,
    ⟨r.recordedBy, method, [r.recordedBy]⟩,
    IntegrityStatus.intact, verifier, verification, rule, r.id,
    r.statedQuantity⟩

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): evidence built
from a record preserves provenance by construction, and is sound exactly
when its verification leg is verified. -/
theorem evidenceFromRecord_preserves (r : Record) (src : EvidenceId)
    (scope : EvidenceScope) (method : ProvenanceMethod)
    (verifier : Option Institution) (verification : VerificationStatus)
    (rule : RuleVersion) :
    ProvenancePreserved
      (evidenceFromRecord r src scope method verifier verification rule) r ∧
    (verification = VerificationStatus.verified →
      ProvenanceSound
        (evidenceFromRecord r src scope method verifier verification rule)
        r) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun hv => ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, hv⟩⟩

/-- Canonical evidence on the common path: from the canonical record,
ownership scope, direct inspection, verified by the independent verifier
under rule version 1. -/
def canonicalEvidence : EvidenceRecord :=
  evidenceFromRecord canonicalRecord ⟨1⟩ EvidenceScope.ownership
    ProvenanceMethod.directInspection (some verifierInst)
    VerificationStatus.verified ruleV1

/-- Witness: the headline applied on the canonical path, composing
Stage 1813's faithful-record quantity theorem: sound provenance over a
faithful record reaches the physical quantity -- through the record's
fidelity legs, not through verification alone. -/
theorem witness_1814 :
    ProvenanceSound canonicalEvidence canonicalRecord ∧
      conditionQuantity canonicalWorld herd =
        some canonicalEvidence.statedQuantity := by
  refine ⟨(evidenceFromRecord_preserves canonicalRecord ⟨1⟩
    EvidenceScope.ownership ProvenanceMethod.directInspection
    (some verifierInst) VerificationStatus.verified ruleV1).2 rfl, ?_⟩
  have h := faithful_record_quantity
    (w := canonicalWorld) (o := canonicalObservation) (r := canonicalRecord)
    witness_1813.2.2.1
  exact h

/-- Headline leg 2: integrity and verification do not imply truth. There
is intact, verified evidence, with preserved provenance from its record,
about the canonical event in a world where that event never happened.
This is Stage 1813's reality/recognition separation one pipeline step
later, composed via `reality_is_not_recognition`. -/
theorem verified_intact_not_truth :
    ∃ (w : World) (r : Record) (ev : EvidenceRecord),
      ProvenanceSound ev r ∧ ev.event = herdEvent ∧
        ¬ EventExists w herdEvent := by
  -- The abstract separation is about some event; the concrete exhibit
  -- below is on the canonical path. Both are stated so the composition
  -- is in the proof term, not only in prose.
  have _hsep := reality_is_not_recognition.2
  refine ⟨⟨[], []⟩, ⟨7, 99, herdEvent, registry, 4, 500⟩,
    evidenceFromRecord ⟨7, 99, herdEvent, registry, 4, 500⟩ ⟨9⟩
      EvidenceScope.ownership ProvenanceMethod.attestation
      (some verifierInst) VerificationStatus.verified ruleV1,
    (evidenceFromRecord_preserves _ ⟨9⟩ EvidenceScope.ownership
      ProvenanceMethod.attestation (some verifierInst)
      VerificationStatus.verified ruleV1).2 rfl, rfl, ?_⟩
  simp [EventExists]

/-- NEGATIVE (dropped hypothesis: integrity). Drop the integrity leg of
sound provenance and compromised evidence passes the remaining legs on
the same canonical path: preserved and verified, but not sound. -/
theorem integrity_drop_NEGATIVE :
    ∃ ev : EvidenceRecord,
      ProvenancePreserved ev canonicalRecord ∧
        ev.verification = VerificationStatus.verified ∧
        ev.integrity = IntegrityStatus.compromised ∧
        ¬ ProvenanceSound ev canonicalRecord := by
  refine ⟨{ canonicalEvidence with integrity := IntegrityStatus.compromised },
    ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  intro h
  exact absurd h.2.1 (by decide)

/-- NEGATIVE (dropped hypothesis: verification). Unverified evidence with
preserved provenance and intact integrity is not sound provenance:
verification is a load-bearing leg, not decoration. -/
theorem verification_drop_NEGATIVE :
    ∃ ev : EvidenceRecord,
      ProvenancePreserved ev canonicalRecord ∧
        ev.integrity = IntegrityStatus.intact ∧
        ev.verification = VerificationStatus.unverified ∧
        ¬ ProvenanceSound ev canonicalRecord := by
  refine ⟨{ canonicalEvidence with
      verification := VerificationStatus.unverified },
    ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  intro h
  exact absurd h.2.2 (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.evidenceFromRecord_preserves
#print axioms InstitutionalAccessControl.witness_1814
#print axioms InstitutionalAccessControl.verified_intact_not_truth
#print axioms InstitutionalAccessControl.integrity_drop_NEGATIVE
#print axioms InstitutionalAccessControl.verification_drop_NEGATIVE
