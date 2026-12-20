/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CredentialValidity1886

/-!
# Issuer trust policy: accepted issuer, claim and purpose (1887)

Plan objective (Wave I): define which issuer is accepted for which
claim and purpose. Trust is a verifier-side policy relation over
(issuer, scope, purpose) under a rule version -- purpose reuses
Stage 1824 `Purpose`, and the data boundary of Stage 1827 is the
same discipline on fields. Acceptance for use conjoins the earlier
legs without collapsing them: sound issuance (authenticity +
authority + schema), current validity, trusted issuer for this
purpose, and the expected rule version. The bank accepts the
registry's ownership credential for lending; it does not accept it
for health care, and acceptance under rule version 1 does not
satisfy a version-2 expectation.

Composition (exact): Stages 1883-1886 headlines; Stage 1827
`data_boundary_no_cross_purpose` and Stage 1815 rulebook versions.
Salvage: old `batch1885-1892/PrivacyGate1886` /
`CrossInstitutionPrivacy1887` audited, 0 keep as-is; gate privacy
and cross-institution correlation are Waves IV-V, not trust policy.

**Status: PARTIAL** (in-model legs proved; PROVED-CONDITIONAL on the
supplied policy). Whether the policy or its purposes are legitimate
is OPEN (Wave IX); trust here is acceptance, not justification.
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace InstitutionalAccessControl

/-- A verifier's trust policy: which (issuer, scope, purpose) triples
it accepts, under which rule version. Explicit list, auditable. -/
structure TrustPolicy where
  verifier : Institution
  accepted : List (Institution × EvidenceScope × Purpose)
  ruleVersion : RuleVersion
  deriving DecidableEq, Repr

/-- Canonical policy: the bank, deciding lending, accepts the
registry's ownership credentials for lending and for ownership
recognition, under rule version 1. Nothing else. -/
def canonicalTrustPolicy : TrustPolicy where
  verifier := bank
  accepted :=
    [(registry, EvidenceScope.ownership, Purpose.lending),
     (registry, EvidenceScope.ownership, Purpose.ownershipRecognition)]
  ruleVersion := ruleV1

/-- Trusted issuer for a scope and purpose under a policy. -/
def TrustedIssuer (pol : TrustPolicy) (issuer : Institution)
    (scope : EvidenceScope) (purpose : Purpose) : Prop :=
  (issuer, scope, purpose) ∈ pol.accepted

instance (pol : TrustPolicy) (issuer : Institution)
    (scope : EvidenceScope) (purpose : Purpose) :
    Decidable (TrustedIssuer pol issuer scope purpose) :=
  inferInstanceAs (Decidable ((issuer, scope, purpose) ∈ pol.accepted))

/-- Accepted for use: sound issuance, current validity, trusted
issuer for this purpose, and policy rule version as expected.
Acceptance is still not truth, eligibility for every purpose, or
legitimacy of the policy. -/
def AcceptedForUse (pol : TrustPolicy) (reg : IssuerRegistry)
    (cred : Credential) (att : Attestation) (w : ValidityWindow)
    (t : Time) (purpose : Purpose) (expected : RuleVersion) : Prop :=
  IssuanceSound reg cred att ∧ CredentialValidAt cred w t ∧
    TrustedIssuer pol cred.issuer cred.schema.requiredScope purpose ∧
    pol.ruleVersion = expected

/-- Headline (PARTIAL as a stage, proved in-model): the canonical
credential is accepted for lending at time 10 under rule version 1;
not accepted for health care; not accepted at time 51 (expired);
not accepted under a version-2 expectation; and the bank's own
unauthorised credential is not accepted even for lending. -/
theorem issuerTrustPolicy1887_PARTIAL :
    AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.healthCare ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 51 Purpose.lending ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV2 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        bankCredential bankAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 := by
  refine ⟨⟨credentialIssuance1884_PARTIAL.1,
      credentialValidity1886_PARTIAL.1, by decide, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd h.2.2.1 (by decide)
  · intro h
    exact credentialValidity1886_PARTIAL.2.2.1 h.2.1
  · intro h
    exact absurd h.2.2.2 (by decide)
  · intro h
    exact unauthorised_issuer_NEGATIVE.2.2.1 h.1

/-- Witness (Test A): trust acceptance composed with provenance
binding and the Stage 1827 data boundary: the bank may access herd
ownership for lending and not health data, the same purpose
discipline on the credential side and the field side. -/
theorem witness_1887 :
    AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
      ProvenanceBound canonicalCredential canonicalSourceHistory ∧
      ¬ CanAccess bank DataField.health Purpose.lending ∧
      DataField.herdOwnership ∈ allowedFields Purpose.lending :=
  ⟨issuerTrustPolicy1887_PARTIAL.1,
    claimProvenanceBinding1885_PARTIAL.1,
    data_boundary_no_cross_purpose.1,
    by decide⟩

/-- Acceptance with the purpose leg dropped: trusted for some
purpose, sound and current. -/
def AcceptedAnyPurpose (pol : TrustPolicy) (reg : IssuerRegistry)
    (cred : Credential) (att : Attestation) (w : ValidityWindow)
    (t : Time) (expected : RuleVersion) : Prop :=
  ∃ purpose : Purpose,
    AcceptedForUse pol reg cred att w t purpose expected

/-- NEGATIVE (Test B, dropped hypothesis: purpose binding). Drop the
purpose leg and the canonical credential, accepted for lending,
passes as accepted for health care too. With purpose binding it
does not: trust for one purpose is not trust for every purpose,
exactly the Stage 1827 cross-purpose boundary. -/
theorem purpose_leak_NEGATIVE :
    AcceptedAnyPurpose canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.healthCare ruleV1 ∧
      ¬ CanAccess bank DataField.health Purpose.healthCare :=
  ⟨⟨Purpose.lending, issuerTrustPolicy1887_PARTIAL.1⟩,
    issuerTrustPolicy1887_PARTIAL.2.1,
    data_boundary_no_cross_purpose.2.1⟩

/-- Hollow audit (Test D): one credential, one policy, accepted for
lending at 10 under version 1 and rejected for health care, at 51,
and under version 2. Acceptance is a relation among credential,
policy, purpose, time and rule version -- not a credential field,
and not a truth verdict: the accepted claim's truth is the separate
Stage 1819 leg. -/
theorem acceptance_not_a_field_hollow :
    AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.healthCare ruleV1 ∧
      ClaimTrue canonicalWorld herdClaim ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim :=
  ⟨issuerTrustPolicy1887_PARTIAL.1, issuerTrustPolicy1887_PARTIAL.2.1,
    claimTrue_canonical, valid_rejection_case.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.issuerTrustPolicy1887_PARTIAL
#print axioms InstitutionalAccessControl.witness_1887
#print axioms InstitutionalAccessControl.purpose_leak_NEGATIVE
#print axioms InstitutionalAccessControl.acceptance_not_a_field_hollow
