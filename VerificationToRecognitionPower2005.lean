/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InformationToAccessPower2004

/-!
# Verification to recognition power (Stage 2005, Wave VI)

Plan: examine how certification and authentication authority
affect recognised claims. On the canonical path the registry's
credential is accepted for lending under the bank's trust
policy and the herd claim is recognised under rulebook V1, so
verification converts into recognition; the bank's own
authentic-but-unauthorised credential is not accepted, the
same credential fails for health care and after expiry
(Stage 1981, composing Stages 1883-1887), and acceptance does
not establish the truth of an overstated claim (ROIE
invariants 1-3; plan Part VII: a valid credential does not
automatically prove the underlying real-world claim).
Verification power is therefore the conjunction of issuer
authority, verifier trust, purpose, time and recognition rule
-- no single holder converts alone, and conversion is not
automatic.

Overlap audit (exact): Stage 1981 `AcceptedForUse` legs /
`credential_not_truth_hollow`, Stage 1817 `RecognizedClaim` /
`witness_1817`, Stage 2001 channel relation bridged by subject
(verification domain to legal-contractual domain) without a
second credential, issuer registry or trust policy.

**Status: PARTIAL (conditional).** Acceptance-to-recognition
proved in-model over supplied signature-check outcomes;
concrete cryptography, issuer legitimacy, material truth of
claims and revocation enforcement are OPEN. Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace PowerConversion

open InstitutionalAccessControl MaterialPower EpistemicPower
  InstitutionalPower PowerArchitecture

/-- Verification converted into recognition on the canonical
path: credential accepted for lending and claim recognised
under rulebook V1. A defined conjunction of earlier results,
not a supplied field. -/
def VerificationRecognised : Prop :=
  AcceptedForUse canonicalTrustPolicy canonicalIssuerRegistry
      canonicalCredential canonicalAttestation
      canonicalValidityWindow 10 Purpose.lending ruleV1 ∧
    RecognizedClaim herdClaim rulebookV1 10

/-- Headline (PARTIAL as a stage, proved in-model):
verification converts into recognition on the canonical path;
the bank's unauthorised credential, the health-care purpose
and the expired window each fail acceptance; the recognised
claim is true in the canonical world while the overstated
claim is not, as separate legs -- acceptance is not truth. -/
theorem verificationToRecognitionPower2005_PARTIAL :
    VerificationRecognised ∧
      ¬ AcceptedForUse canonicalTrustPolicy
          canonicalIssuerRegistry bankCredential
          bankAttestation canonicalValidityWindow 10
          Purpose.lending ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy
          canonicalIssuerRegistry canonicalCredential
          canonicalAttestation canonicalValidityWindow 10
          Purpose.healthCare ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy
          canonicalIssuerRegistry canonicalCredential
          canonicalAttestation canonicalValidityWindow 51
          Purpose.lending ruleV1 ∧
      ClaimTrue canonicalWorld herdClaim ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim := by
  refine ⟨⟨verificationAndCredentialPower1981_PARTIAL.1,
      witness_1817.1⟩,
    verificationAndCredentialPower1981_PARTIAL.2.1,
    verificationAndCredentialPower1981_PARTIAL.2.2.1,
    verificationAndCredentialPower1981_PARTIAL.2.2.2,
    credential_not_truth_hollow.2.2.1,
    credential_not_truth_hollow.2.2.2⟩

/-- Witness (Test A): acceptance with provenance binding and
the data boundary (Stage 1981 witness), recognition explicit. -/
theorem witness_2005 :
    VerificationRecognised ∧
      ProvenanceBound canonicalCredential
        canonicalSourceHistory ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨verificationToRecognitionPower2005_PARTIAL.1,
    witness_1981.2.1, witness_1981.2.2⟩

/-- NEGATIVE (Test B, dropped hypotheses named): drop purpose
binding and the lending credential passes for any purpose
(Stage 1981); drop issuer authority and the bank's own
credential is still not accepted. Certification capacity alone
does not convert into recognition. -/
theorem verification_not_recognition_NEGATIVE :
    AcceptedAnyPurpose canonicalTrustPolicy
        canonicalIssuerRegistry canonicalCredential
        canonicalAttestation canonicalValidityWindow 10
        ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy
          canonicalIssuerRegistry canonicalCredential
          canonicalAttestation canonicalValidityWindow 10
          Purpose.healthCare ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy
          canonicalIssuerRegistry bankCredential
          bankAttestation canonicalValidityWindow 10
          Purpose.lending ruleV1 :=
  ⟨credential_purpose_drop_NEGATIVE.1,
    credential_purpose_drop_NEGATIVE.2,
    verificationToRecognitionPower2005_PARTIAL.2.1⟩

/-- Hollow audit (Test D): recognition is not a credential
field and not a truth verdict. The same credential converts
for lending at time 10 and fails for health care and at time
51; only purpose, time and issuer flip it. -/
theorem recognition_not_credential_hollow :
    VerificationRecognised ∧
      ¬ AcceptedForUse canonicalTrustPolicy
          canonicalIssuerRegistry canonicalCredential
          canonicalAttestation canonicalValidityWindow 10
          Purpose.healthCare ruleV1 ∧
      ¬ AcceptedForUse canonicalTrustPolicy
          canonicalIssuerRegistry canonicalCredential
          canonicalAttestation canonicalValidityWindow 51
          Purpose.lending ruleV1 ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim :=
  ⟨verificationToRecognitionPower2005_PARTIAL.1,
    verificationToRecognitionPower2005_PARTIAL.2.2.1,
    verificationToRecognitionPower2005_PARTIAL.2.2.2.1,
    verificationToRecognitionPower2005_PARTIAL.2.2.2.2.2⟩

end PowerConversion

#print axioms PowerConversion.verificationToRecognitionPower2005_PARTIAL
#print axioms PowerConversion.witness_2005
#print axioms PowerConversion.verification_not_recognition_NEGATIVE
#print axioms PowerConversion.recognition_not_credential_hollow
