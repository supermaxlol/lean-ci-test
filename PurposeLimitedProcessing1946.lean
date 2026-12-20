/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PrivacyByDefault1945

/-!
# Purpose-limited processing (Stage 1946, Wave IX)

Plan: restrict verification and information use to authorised
purposes. Processing a proof is permitted only for the exact
purpose declared in the request, under minimum disclosure;
the same proof presented for any other purpose is not
processing the institution is authorised to perform. This is
the constitutional form of Stage 1906 purpose binding and
Stage 1827 cross-purpose data boundary: purpose is a limit on
the institution, not a label on the data.

Overlap audit (exact): composes Stage 1906 `PurposeBound` /
`purpose_replay_NEGATIVE` / `canonicalGateContext`, Stage 1827
`CanAccess` / `data_boundary_no_cross_purpose`, Stage 1945
`defaulted_minimum_disclosure`. 1906 binds a presentation to a
purpose; it does not state the processing permission. This
stage does.

**Status: PARTIAL (conditional).** Purpose limitation is
proved in-model; which purposes are legitimate for which
institution in reality, and retention/reuse enforcement, are
OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyConstitution

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- Processing permission: a request may be processed only
for its declared purpose and only under minimum disclosure. -/
def processingAllowed (req : ProofRequest) (purpose : Purpose) :
    Bool :=
  decide (req.purpose = purpose) && minimumDisclosureAccepted req

/-- General theorem: processing permission implies the
purpose processed for is exactly the declared purpose. No
other purpose can satisfy the permission, for any request. -/
theorem processing_only_declared_purpose (req : ProofRequest)
    (purpose : Purpose)
    (h : processingAllowed req purpose = true) :
    purpose = req.purpose := by
  unfold processingAllowed at h
  simp at h
  exact h.1.symm

/-- Witness (Test A): the canonical request may be processed
for ownership recognition, its context is purpose-bound
(Stage 1906), and the bank still has no health access for
lending on the data side (Stage 1827). -/
theorem witness_1946 :
    processingAllowed canonicalProofRequest
        Purpose.ownershipRecognition = true ∧
      PurposeBound canonicalProofRequest canonicalGateContext ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨by decide, witness_1906.1, data_boundary_no_cross_purpose.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: same purpose).
Processing the canonical request for lending, employment or
health care is not permitted, and the identical sealed proof
under a lending purpose code is rejected (Stage 1906).
Authorisation does not travel across purposes. -/
theorem cross_purpose_processing_NEGATIVE :
    processingAllowed canonicalProofRequest Purpose.lending
        = false ∧
      processingAllowed canonicalProofRequest Purpose.employment
        = false ∧
      processingAllowed canonicalProofRequest Purpose.healthCare
        = false ∧
      verifyBound { canonicalGateContext with purpose := 1 }
          witnessCred.id canonicalBound = false :=
  ⟨by decide, by decide, by decide, purpose_replay_NEGATIVE.1⟩

/-- Privacy test: purpose-limited processing of the default
request discloses nothing; the receipt behind it is empty. -/
theorem purpose_limited_privacy :
    canonicalReceipt.disclosed = [] ∧
      processingAllowed (defaulted canonicalProofRequest)
        Purpose.ownershipRecognition = true := by
  decide

/-- Hollow audit (Test D): permission is computed from the
declared purpose; changing only the declared purpose flips
which processing is permitted. -/
theorem purpose_limited_not_supplied_hollow :
    processingAllowed canonicalProofRequest
        Purpose.ownershipRecognition = true ∧
      processingAllowed
        { canonicalProofRequest with purpose := Purpose.lending }
        Purpose.ownershipRecognition = false ∧
      processingAllowed
        { canonicalProofRequest with purpose := Purpose.lending }
        Purpose.lending = true := by
  decide

/-- Headline, PARTIAL conditional: verification may be
processed only for the declared purpose under minimum
disclosure, generally and on the canonical path, and
cross-purpose processing and presentation both fail. -/
theorem purposeLimitedProcessing1946_PARTIAL :
    (∀ req : ProofRequest, ∀ purpose : Purpose,
      processingAllowed req purpose = true →
        purpose = req.purpose) ∧
      processingAllowed canonicalProofRequest
        Purpose.ownershipRecognition = true ∧
      processingAllowed canonicalProofRequest Purpose.lending
        = false ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨processing_only_declared_purpose, witness_1946.1,
    cross_purpose_processing_NEGATIVE.1, witness_1946.2.2⟩

#print axioms PrivacyConstitution.purposeLimitedProcessing1946_PARTIAL
#print axioms PrivacyConstitution.cross_purpose_processing_NEGATIVE
#print axioms PrivacyConstitution.witness_1946

end PrivacyConstitution
