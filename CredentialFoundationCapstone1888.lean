/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IssuerTrustPolicy1887

/-!
# Credential foundation capstone: one canonical path (Stage 1888)

Plan objective (Wave I): compose issuance, validity, provenance and
authority on one canonical path. The farmer's herd claim (1881),
under the versioned ownership schema (1882), attested by the
registry within its registered authority (1883), issued as a
credential tied to that attestation (1884), bound to the canonical
observation/record/evidence history (1885), current at the gate
decision time (1886), and accepted by the bank for lending under
rule version 1 (1887) -- the same farmer, herd, evidence, rulebook
and gates as Stages 1813-1880, whose capstone this chain imports.
Authenticity, authority, provenance and truth appear as four
separate legs, and the plan's four Wave I negatives hold together:
unauthorised issuer, expired credential, authority scope leak,
unauthenticated source.

Composition (exact): headlines/witnesses/NEGATIVEs of 1881-1887
applied, plus `valid_recognition_case`, `recognition_not_financing`
and `recursivePoliticalEconomyCapstone1880_PARTIAL` legs. Salvage:
old `batch1885-1892/VerifiableAiExecution1888` and
`CredentialAppealCapstone1890` audited, 0 keep as-is; AI execution
is Wave VI and appeal composition is Wave IV in the governing plan.

**Status: PARTIAL** (in-model composition proved;
PROVED-CONDITIONAL on supplied registry, policy, signature-check leg
and source history). OPEN: cryptographic authenticity (Wave II),
private eligibility (Wave III), gate integration of proofs (Wave
IV), correlation/collusion privacy (Wave V), policy legitimacy
(Wave IX), material/normative validity. No eligibility, privacy or
truth claim beyond the named legs. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- Headline (PARTIAL as a stage, proved in-model): the Wave I
foundation on one path. Claim bridges to `herdClaim`; schema accepts
and is version-pinned; registry authorised, bank not, for ownership;
issuance sound; provenance bound with independent verification;
credential current at 10; accepted for lending under rule version 1;
gate approved with financing still unauthorised; and the claim is
materially true as a separate Stage 1819 leg. -/
theorem credentialFoundationCapstone1888_PARTIAL :
    MatchesPhaseAClaim canonicalVerifiableClaim herdClaim ∧
      SchemaAccepts canonicalSchema canonicalVerifiableClaim ∧
      VersionPinned canonicalSchema 1 ∧
      AuthorisedIssuer canonicalIssuerRegistry registry
        EvidenceScope.ownership 10 ∧
      ¬ AuthorisedIssuer canonicalIssuerRegistry bank
        EvidenceScope.ownership 10 ∧
      IssuanceSound canonicalIssuerRegistry canonicalCredential
        canonicalAttestation ∧
      ProvenanceBound canonicalCredential canonicalSourceHistory ∧
      IndependentVerification canonicalGovernance canonicalMatrix
        canonicalEvidence ∧
      CredentialValidAt canonicalCredential canonicalValidityWindow 10 ∧
      AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.approved ∧
      ¬ FinancingAuthorized [] herdClaim ∧
      ClaimTrue canonicalWorld herdClaim :=
  ⟨verifiableClaimSemantics1881_PARTIAL.2.2.2.2.1,
    credentialSchemaVersioning1882_PARTIAL.1,
    credentialSchemaVersioning1882_PARTIAL.2.1,
    issuerAuthorityRegistry1883_PARTIAL.1,
    issuerAuthorityRegistry1883_PARTIAL.2.1,
    credentialIssuance1884_PARTIAL.1,
    claimProvenanceBinding1885_PARTIAL.1,
    claimProvenanceBinding1885_PARTIAL.2.2.2,
    credentialValidity1886_PARTIAL.1,
    issuerTrustPolicy1887_PARTIAL.1,
    valid_recognition_case.2.2.1,
    recognition_not_financing.2,
    claimTrue_canonical⟩

/-- Witness (Test A): the four separations in one tuple --
authenticity (signature leg), authority (registry), provenance
(bound history), truth (world) -- each a different stage's leg, plus
the Stage 1880 recursion leg showing this is the same governed path,
not a second system. -/
theorem witness_1888 :
    AuthenticAttestation canonicalAttestation ∧
      AuthorisedIssuer canonicalIssuerRegistry registry
        EvidenceScope.ownership 10 ∧
      ProvenanceBound canonicalCredential canonicalSourceHistory ∧
      ClaimTrue canonicalWorld herdClaim ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      gamma canonicalMatrix canonicalHolders = 1 / 3 :=
  ⟨rfl, issuerAuthorityRegistry1883_PARTIAL.1,
    claimProvenanceBinding1885_PARTIAL.1, claimTrue_canonical,
    recursivePoliticalEconomyCapstone1880_PARTIAL.2.2.2.2.2.2.1,
    recursivePoliticalEconomyCapstone1880_PARTIAL.2.2.2.2.2.2.2.2.2.2.1⟩

/-- NEGATIVE (Test B, the plan's four Wave I negatives together,
each dropping one named hypothesis in its own stage): authentic
bank credential not soundly issued (authority dropped); canonical
credential not current at 51 (expiry dropped); bank authority does
not leak from financing to ownership (scope dropped);
unauthenticated history does not bind (authentication dropped);
overstated claim soundly issued but false (truth never a leg). -/
theorem credential_foundation_negatives_NEGATIVE :
    AuthenticAttestation bankAttestation ∧
      ¬ IssuanceSound canonicalIssuerRegistry bankCredential
        bankAttestation ∧
      ¬ CredentialValidAt canonicalCredential canonicalValidityWindow 51 ∧
      AuthorisedIssuer canonicalIssuerRegistry bank
        EvidenceScope.financingCapacity 10 ∧
      ¬ AuthorisedIssuer canonicalIssuerRegistry bank
        EvidenceScope.ownership 10 ∧
      ¬ ProvenanceBound canonicalCredential unauthenticatedHistory ∧
      IssuanceSound canonicalIssuerRegistry overstatedCredential
        overstatedAttestation ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim :=
  ⟨unauthorised_issuer_NEGATIVE.2.1,
    unauthorised_issuer_NEGATIVE.2.2.1,
    expired_credential_NEGATIVE.2.2.1,
    authority_scope_leak_NEGATIVE.2.2.1,
    authority_scope_leak_NEGATIVE.2.1,
    unauthenticated_source_NEGATIVE.2.1,
    credentialIssuance1884_PARTIAL.2.2.2.1,
    credentialIssuance1884_PARTIAL.2.2.2.2⟩

/-- Hollow audit (Test D): no single leg carries the capstone. The
same credential is accepted for lending at 10 and rejected at 51
and for health care; the same claim form is true at twelve head and
false at twenty; authenticity holds for the unauthorised bank
attestation too. Acceptance is the conjunction, not any field. -/
theorem capstone_no_single_leg_hollow :
    AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 51 Purpose.lending ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.healthCare ruleV1 ∧
      AuthenticAttestation bankAttestation ∧
      ¬ IssuanceSound canonicalIssuerRegistry bankCredential
        bankAttestation ∧
      ClaimTrue canonicalWorld herdClaim ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim :=
  ⟨issuerTrustPolicy1887_PARTIAL.1,
    issuerTrustPolicy1887_PARTIAL.2.2.1,
    issuerTrustPolicy1887_PARTIAL.2.1,
    authenticity_not_authority_hollow.2.2.1,
    authenticity_not_authority_hollow.2.2.2.2.2,
    claim_truth_not_a_field_hollow.1,
    claim_object_not_truth_NEGATIVE.2.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.credentialFoundationCapstone1888_PARTIAL
#print axioms InstitutionalAccessControl.witness_1888
#print axioms InstitutionalAccessControl.credential_foundation_negatives_NEGATIVE
#print axioms InstitutionalAccessControl.capstone_no_single_leg_hollow
