/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CredentialIssuance1884

/-!
# Claim provenance binding: observations, evidence, source history (1885)

Plan objective (Wave I): bind claims to observations, evidence
records and source histories. The source history reuses the exact
Stage 1813/1814 objects -- `canonicalObservation`, `canonicalRecord`,
`canonicalEvidence` -- no second evidence ontology. Binding requires
the quantity, event, record link, integrity, verification and origin
legs to line up with the credential's issuer and claim. Provenance
is still not truth (Stage 1814 `verified_intact_not_truth` composed
below), and an unauthenticated source does not become authoritative
by being bound into a credential (plan negative).

Composition (exact): Stages 1881-1884 canonical credential;
`witness_1814`, `ProvenanceSound`, `admissibility_rule_dependent`,
`verification_drop_NEGATIVE`, `verified_intact_not_truth`,
`canonical_independent_verification` (Stage 1847). Salvage: old
`batch1885-1892/CredentialRevocation1885` etc. audited, 0 keep
as-is; revocation/status belongs to Stage 1886/1903 in the governing
plan, not here.

**Status: PARTIAL** (in-model legs proved; PROVED-CONDITIONAL on the
supplied source history). How observations are produced and whether
sources are reliable in the world are OPEN. Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- A source history: the observation, the record made from it, and
the evidence record derived from the record. Exact Stage 1813/1814
types, composed, not redefined. -/
structure SourceHistory where
  observation : Observation
  record : Record
  evidence : EvidenceRecord
  deriving DecidableEq

/-- Canonical source history on the common path. -/
def canonicalSourceHistory : SourceHistory :=
  ⟨canonicalObservation, canonicalRecord, canonicalEvidence⟩

/-- Provenance binding between a credential and a source history:
evidence quantity matches the claim, provenance is preserved from
the record (Stage 1814), the record cites the observation of the
same event, integrity is intact, verification is verified, and the
evidence origin is the credential issuer. Each leg named. -/
def ProvenanceBound (cred : Credential) (hist : SourceHistory) : Prop :=
  hist.evidence.statedQuantity = cred.claim.quantity ∧
    ProvenancePreserved hist.evidence hist.record ∧
    hist.record.observationId = hist.observation.id ∧
    hist.observation.event = hist.evidence.event ∧
    hist.evidence.integrity = IntegrityStatus.intact ∧
    hist.evidence.verification = VerificationStatus.verified ∧
    hist.evidence.provenance.origin = cred.issuer

/-- Unauthenticated variant: identical history, verification leg
removed. The source record is present but not authenticated. -/
def unauthenticatedHistory : SourceHistory :=
  ⟨canonicalObservation, canonicalRecord,
    { canonicalEvidence with
      verification := VerificationStatus.unverified }⟩

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
credential is provenance-bound to the canonical source history, that
history has sound provenance and admissible evidence under rulebook
V1, and its verification is independent (Stage 1847). Four composed
legs, none of them truth. -/
theorem claimProvenanceBinding1885_PARTIAL :
    ProvenanceBound canonicalCredential canonicalSourceHistory ∧
      ProvenanceSound canonicalEvidence canonicalRecord ∧
      Admissible canonicalEvidence rulebookV1 10 ∧
      IndependentVerification canonicalGovernance canonicalMatrix
        canonicalEvidence :=
  ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩,
    witness_1814.1, admissibility_rule_dependent.1,
    canonical_independent_verification.1⟩

/-- Witness (Test A): binding composed with issuance and the physical
quantity leg: sound issuance plus bound provenance over a faithful
record reaches the herd quantity in the canonical world, through
the record's fidelity legs (Stage 1814), not through binding alone. -/
theorem witness_1885 :
    IssuanceSound canonicalIssuerRegistry canonicalCredential
        canonicalAttestation ∧
      ProvenanceBound canonicalCredential canonicalSourceHistory ∧
      conditionQuantity canonicalWorld herd =
        some canonicalEvidence.statedQuantity ∧
      ClaimTrue canonicalWorld herdClaim :=
  ⟨credentialIssuance1884_PARTIAL.1,
    claimProvenanceBinding1885_PARTIAL.1, witness_1814.2,
    claimTrue_canonical⟩

/-- Binding with the authentication (verification) leg dropped. -/
def BoundWithoutAuthentication (cred : Credential)
    (hist : SourceHistory) : Prop :=
  hist.evidence.statedQuantity = cred.claim.quantity ∧
    ProvenancePreserved hist.evidence hist.record ∧
    hist.record.observationId = hist.observation.id ∧
    hist.observation.event = hist.evidence.event ∧
    hist.evidence.integrity = IntegrityStatus.intact ∧
    hist.evidence.provenance.origin = cred.issuer

/-- NEGATIVE (Test B, dropped hypothesis: source authentication;
plan negative). Drop the verification leg and the unauthenticated
history binds to the canonical credential exactly as the canonical
history does. With the leg, it does not bind and its provenance is
not sound (Stage 1814 `verification_drop_NEGATIVE` composed): an
unauthenticated source does not become authoritative by inclusion
in a credential. -/
theorem unauthenticated_source_NEGATIVE :
    BoundWithoutAuthentication canonicalCredential
        unauthenticatedHistory ∧
      ¬ ProvenanceBound canonicalCredential unauthenticatedHistory ∧
      (∃ ev : EvidenceRecord,
        ProvenancePreserved ev canonicalRecord ∧
          ev.integrity = IntegrityStatus.intact ∧
          ev.verification = VerificationStatus.unverified ∧
          ¬ ProvenanceSound ev canonicalRecord) := by
  refine ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, ?_,
    verification_drop_NEGATIVE⟩
  intro h
  exact absurd h.2.2.2.2.2.1 (by decide)

/-- Hollow audit (Test D): provenance binding is not truth and not a
credential field. The same credential binds to the canonical history
and not to the unauthenticated one; and intact, verified, sound
provenance exists over an event that never happened (Stage 1814). -/
theorem provenance_not_truth_hollow :
    ProvenanceBound canonicalCredential canonicalSourceHistory ∧
      ¬ ProvenanceBound canonicalCredential unauthenticatedHistory ∧
      (∃ (w : World) (r : Record) (ev : EvidenceRecord),
        ProvenanceSound ev r ∧ ev.event = herdEvent ∧
          ¬ EventExists w herdEvent) :=
  ⟨claimProvenanceBinding1885_PARTIAL.1,
    unauthenticated_source_NEGATIVE.2.1, verified_intact_not_truth⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.claimProvenanceBinding1885_PARTIAL
#print axioms InstitutionalAccessControl.witness_1885
#print axioms InstitutionalAccessControl.unauthenticated_source_NEGATIVE
#print axioms InstitutionalAccessControl.provenance_not_truth_hollow
