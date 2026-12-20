/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ClassificationPower1980
import IssuerTrustPolicy1887

/-!
# Verification and credential power (Stage 1981, Wave III)

Plan: authority and technical capacity to authenticate claims and
credentials. Who may issue, whose issuance a verifier trusts for
which purpose, and when validity expires are three separate power
positions (Stages 1883/1886/1887 composed, not redefined). The
bank can authenticate its own attestation yet its credential is
not accepted: technical capacity without issuer authority is not
verification power. A valid credential does not prove the
underlying real-world claim (plan Part VII negative test; ROIE
invariants 1–3).

Overlap audit (exact): reuses Stage 1887 `AcceptedForUse` /
`canonicalTrustPolicy` / `issuerTrustPolicy1887_PARTIAL` /
`purpose_leak_NEGATIVE` / `acceptance_not_a_field_hollow`,
Stage 1884 `IssuanceSound` / `AuthenticAttestation` /
`canonicalCredential` / `bankCredential`. No second credential,
issuer registry or trust policy is defined.

**Status: PARTIAL (conditional).** Acceptance relations proved
in-model over supplied signature-check outcomes; concrete
cryptography, issuer legitimacy and revocation enforcement OPEN.
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace EpistemicPower

open InstitutionalAccessControl

/-- Headline (PARTIAL as a stage, proved in-model): the registry's
credential is accepted for lending under the bank's trust policy;
the bank's own authentic-but-unauthorised credential is not;
acceptance also fails for health care, after expiry and under
the wrong rule version (Stage 1887 composed). Verification power
is the conjunction of issuer authority, verifier trust, purpose
and time — no single holder controls it alone on this path. -/
theorem verificationAndCredentialPower1981_PARTIAL :
    AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        bankCredential bankAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.healthCare ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 51 Purpose.lending ruleV1 :=
  ⟨issuerTrustPolicy1887_PARTIAL.1,
    issuerTrustPolicy1887_PARTIAL.2.2.2.2,
    issuerTrustPolicy1887_PARTIAL.2.1,
    issuerTrustPolicy1887_PARTIAL.2.2.1⟩

/-- Witness (Test A): acceptance composed with provenance binding
and the data boundary (Stage 1887 witness) — the credential path
and the field-access path impose the same purpose discipline. -/
theorem witness_1981 :
    AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
      ProvenanceBound canonicalCredential canonicalSourceHistory ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨witness_1887.1, witness_1887.2.1, witness_1887.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: purpose binding).
Drop purpose and the lending credential passes as accepted for
health care too (Stage 1887 composed): verification power
without purpose scope leaks across domains. -/
theorem credential_purpose_drop_NEGATIVE :
    AcceptedAnyPurpose canonicalTrustPolicy
        canonicalIssuerRegistry canonicalCredential
        canonicalAttestation canonicalValidityWindow 10 ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.healthCare ruleV1 :=
  ⟨purpose_leak_NEGATIVE.1, purpose_leak_NEGATIVE.2.1⟩

/-- Hollow audit (Test D): acceptance is not a credential field
and not a truth verdict — the same credential flips across
purpose/time/version, the accepted claim is true and the
overstated claim is not, as separate legs (Stage 1887 composed). -/
theorem credential_not_truth_hollow :
    AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
        canonicalCredential canonicalAttestation
        canonicalValidityWindow 10 Purpose.healthCare ruleV1 ∧
      ClaimTrue canonicalWorld herdClaim ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim :=
  acceptance_not_a_field_hollow

end EpistemicPower

#print axioms EpistemicPower.verificationAndCredentialPower1981_PARTIAL
#print axioms EpistemicPower.witness_1981
#print axioms EpistemicPower.credential_purpose_drop_NEGATIVE
#print axioms EpistemicPower.credential_not_truth_hollow
