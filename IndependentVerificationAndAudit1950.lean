/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HumanReviewForAdverseDecisions1949

/-!
# Independent verification and audit (Stage 1950, Wave IX)

Plan: separate decision-making from independent scrutiny.
The auditor of a gate decision must be independent of the
deciding institution under the governance structure
(Stage 1839), and the evidence behind the decision must be
independently verified (Stage 1847): named verifier,
verification power held, independence from provenance origin.
No organisation defines all trust claims unilaterally.

Overlap audit (exact): composes Stage 1847
`IndependentVerification` / `canonical_independent_verification`
/ `nominal_verification_not_independent_NEGATIVE` /
`independent_verification_not_self`, Stage 1839
`IndependentOf` / `canonical_reviewer_independent`, Stage 1949
review route. 1847 verifies evidence; audit separation for
proof-gate decisions as a constitutional requirement is new.

**Status: PARTIAL (conditional).** Separation is proved
in-model; auditor appointment, funding and capture resistance
in practice are OPEN. Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace PrivacyConstitution

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- Audit separation: the auditor is independent of the
deciding institution under the governance structure. -/
def auditSeparated (gov : Governance)
    (auditor decider : Institution) : Prop :=
  IndependentOf gov auditor decider

/-- Witness (Test A): the verifier institution audits the
registry's decision under canonical governance, the evidence
behind the decision is independently verified, and the
registry does not hold verification power over its own
evidence. -/
theorem witness_1950 :
    auditSeparated canonicalGovernance verifierInst registry ∧
      IndependentVerification canonicalGovernance canonicalMatrix
        canonicalEvidence ∧
      ¬ Controls canonicalMatrix registry Power.verification :=
  ⟨canonical_reviewer_independent,
    canonical_independent_verification.1,
    canonical_independent_verification.2.2.2.2⟩

/-- NEGATIVE (Test B, dropped hypotheses: independence,
distinct control). Self-audit by the decider is not
separated; under captured governance the nominally separate
verifier is not an independent auditor; self-verified
evidence is not independently verified although its status
reads verified. -/
theorem self_audit_NEGATIVE :
    ¬ auditSeparated canonicalGovernance registry registry ∧
      NominallySeparated verifierInst registry ∧
      ¬ IndependentVerification capturedGovernance canonicalMatrix
        canonicalEvidence ∧
      selfVerifiedEvidence.verification
        = VerificationStatus.verified ∧
      ¬ IndependentVerification canonicalGovernance canonicalMatrix
        selfVerifiedEvidence := by
  refine ⟨?_, nominal_verification_not_independent_NEGATIVE.2.2.1,
    nominal_verification_not_independent_NEGATIVE.2.2.2.2,
    nominal_verification_not_independent_NEGATIVE.1,
    nominal_verification_not_independent_NEGATIVE.2.1⟩
  intro h
  exact h.1 rfl

/-- General theorem: independent verification implies the
verifier differs from the provenance origin, under any
governance and matrix (Stage 1847 composed). -/
theorem audit_verifier_not_origin (gov : Governance)
    (m : AuthorityMatrix) (ev : EvidenceRecord)
    (h : IndependentVerification gov m ev) :
    ∃ v : Institution, ev.verifier = some v ∧
      v ≠ ev.provenance.origin :=
  independent_verification_not_self gov m ev h

/-- Privacy test: audit operates on the receipt and evidence
record; the receipt discloses no private attribute. -/
theorem independent_audit_privacy :
    canonicalReceipt.disclosed = [] ∧
      auditSeparated canonicalGovernance verifierInst registry :=
  ⟨by decide, witness_1950.1⟩

/-- Hollow audit (Test D): separation is computed from
governance, not a supplied label; changing only the
governance to captured defeats the same auditor-decider pair
through the appeal route. -/
theorem independent_audit_not_supplied_hollow :
    ProofAppealValid canonicalGovernance recognitionGateSpec
        canonicalProofAppeal ∧
      ¬ ProofAppealValid capturedGovernance recognitionGateSpec
        canonicalProofAppeal :=
  ⟨witness_1911.1, nominal_review_NEGATIVE.2.1⟩

/-- Headline, PARTIAL conditional: decision-making is
separated from independent scrutiny on the canonical path,
self-audit and captured audit fail, and independent
verification generally excludes self-verification. -/
theorem independentVerificationAndAudit1950_canonical_check_PARTIAL :
    auditSeparated canonicalGovernance verifierInst registry ∧
      IndependentVerification canonicalGovernance canonicalMatrix
        canonicalEvidence ∧
      ¬ auditSeparated canonicalGovernance registry registry ∧
      ¬ IndependentVerification capturedGovernance canonicalMatrix
        canonicalEvidence ∧
      canonicalReceipt.disclosed = [] :=
  ⟨witness_1950.1, witness_1950.2.1, self_audit_NEGATIVE.1,
    self_audit_NEGATIVE.2.2.1, independent_audit_privacy.1⟩

#print axioms PrivacyConstitution.independentVerificationAndAudit1950_canonical_check_PARTIAL
#print axioms PrivacyConstitution.self_audit_NEGATIVE
#print axioms PrivacyConstitution.witness_1950

end PrivacyConstitution
