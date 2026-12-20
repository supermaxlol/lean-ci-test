/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ProofDecisionAppeal1911
import InstitutionalAccessCapstone1864
import RecursivePoliticalEconomyCapstone1880

/-!
# Privacy-preserving gate capstone (Stage 1912, Wave IV)

Plan: compose the proof system with the institutional access
architecture. This is Theorem B of the plan in-model: a finite
network of institutional gates verifies relevant eligibility
conditions while preserving specified privacy properties and
providing traceability, correction and independent appeal,
excluding unnecessary personal data from the verifier's
permitted view. One canonical path carries every leg: the
registry's minimum-disclosure, purpose-bound, exact-version
request (1905-1908); the private eligibility proof (1897-1904);
the five-outcome decision where valid proof does not compel
approval (1909); the reasoned receipt disclosing nothing
(1910); correction and independent appeal (1911); and the
1813-1880 gate architecture itself, recognition approved and
financing conditional on the same claim (1864), recognition
not financing and viability preserved (1880), no cross-purpose
health access for lending (1827). Counterexamples are included:
an over-asking request is rejected and referred, a valid proof
under the wrong rule version pends, and captured governance
defeats appeal independence. A global identifier, unrestricted
status lookup or universal profile would break the privacy
legs; those are Wave V, named OPEN, not assumed away.

Overlap audit (exact): composes 1905
`WellFormedProofRequest`, 1906 `PurposeBound`, 1907
`minimumDisclosureAccepted`, 1908 `exactVersionCheck`, 1909
`canonicalGateOutcome` / `valid_proof_not_must_approve_NEGATIVE`,
1910 `ReceiptWellFormed`, 1911 `ProofAppealValid` /
`correction_reverses_proof_decision`, 1904
`privateEligibilityAccepted` / `eligibilityView`, 1864
`institutional_access_capstone_PARTIAL`, 1880
`recursivePoliticalEconomyCapstone1880_PARTIAL` legs, 1827
`data_boundary_no_cross_purpose`. No earlier capstone joins a
proof presentation to a gate decision, receipt and appeal.
No superseded index draft kept.

**Status: PARTIAL (conditional).** Theorem B in-model only:
concrete proof system and error bounds, cross-institution
correlation, collusion and metadata (Wave V), and legitimacy
of the underlying rules (Wave IX) are OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyGate

open InstitutionalAccessControl PrivateEligibility

/-- The finite gate network of Theorem B on the common path:
recognition at the registry, financing at the bank, over the
same claim. -/
def canonicalGateNetwork : List GateSpec :=
  [recognitionGateSpec, financingGateSpec]

/-- Witness (Test A): Theorem B's positive path in one tuple.
Lawful minimum-disclosure request, purpose-bound context,
exact rule version, valid private proof, approved outcome,
well-formed receipt disclosing nothing, valid independent
appeal, and the two-gate network deciding recognition
approved and financing conditional on the same claim. -/
theorem witness_1912 :
    WellFormedProofRequest canonicalProofRequest ∧
      minimumDisclosureAccepted canonicalProofRequest = true ∧
      PurposeBound canonicalProofRequest canonicalGateContext ∧
      exactVersionCheck recognitionGateSpec canonicalProofRequest
          canonicalGateContext = true ∧
      proofValidFor witnessCred = true ∧
      canonicalGateOutcome = GateOutcome.approved ∧
      ReceiptWellFormed recognitionGateSpec canonicalProofRequest
          canonicalReceipt ∧
      canonicalReceipt.disclosed = [] ∧
      ProofAppealValid canonicalGovernance recognitionGateSpec
          canonicalProofAppeal ∧
      canonicalGateNetwork.length = 2 ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence
          [] 10).outcome = GateOutcome.approved ∧
      (evaluate financingGateSpec herdClaim canonicalEvidence
          [] 10).outcome = GateOutcome.conditional :=
  ⟨witness_1905.1, witness_1907.1, witness_1906.1, witness_1908.1,
    witness_1909.2.2.2, witness_1909.1, witness_1910.1,
    witness_1910.2.2.2.2.1, witness_1911.1, rfl,
    institutional_access_capstone_PARTIAL.1,
    institutional_access_capstone_PARTIAL.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named per leg). An
over-asking request for the government id is rejected by
minimum disclosure and referred, not approved; the valid
proof under the wrong rule version pends; valid proof without
a facility is conditional; captured governance defeats appeal
independence; the bank cannot import health data into lending.
Each leg is load-bearing on the same model. -/
theorem gate_capstone_leg_drop_NEGATIVE :
    minimumDisclosureAccepted
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } = false ∧
      gateDecisionFromProof
          (minimumDisclosureAccepted
            { canonicalProofRequest with
              requestedAttrs := [Attr.govId] })
          true (proofValidFor witnessCred) canonicalPolicy
        = GateOutcome.referred ∧
      gateDecisionFromProof true
          (exactVersionCheck recognitionGateSpec
            canonicalProofRequest witnessContext)
          (proofValidFor witnessCred) canonicalPolicy
        = GateOutcome.pending ∧
      gateDecisionFromProof true true (proofValidFor witnessCred)
          { canonicalPolicy with facilityAvailable := false }
        = GateOutcome.conditional ∧
      ¬ ProofAppealValid capturedGovernance recognitionGateSpec
          canonicalProofAppeal ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨unnecessary_disclosure_NEGATIVE.2.2.2.1,
    valid_proof_not_must_approve_NEGATIVE.2.2.2.2.1,
    valid_proof_not_must_approve_NEGATIVE.2.2.2.2.2,
    valid_proof_not_must_approve_NEGATIVE.2.1,
    appeal_independence_drop_NEGATIVE.2.1,
    data_boundary_no_cross_purpose.1⟩

/-- Privacy test: the verifier's permitted view excludes
unnecessary personal data. Age-20 and age-35 credentials with
different government id, address and birth date are both
accepted, produce the identical verifier view, and the
receipt behind the decision discloses nothing. -/
theorem gate_capstone_privacy :
    proofValidFor witnessCred = true ∧
      proofValidFor
          { witnessCred with
            attrs := [(Attr.age, 35), (Attr.income, 1),
              (Attr.govId, 111999), (Attr.address, 222555),
              (Attr.birthDate, 19900101)] } = true ∧
      eligibilityView witnessCred canonicalGateContext
          witnessSnapshot
        = eligibilityView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.income, 1),
                (Attr.govId, 111999), (Attr.address, 222555),
                (Attr.birthDate, 19900101)] }
            canonicalGateContext witnessSnapshot ∧
      canonicalReceipt.disclosed = [] ∧
      lookupAttr witnessCred.attrs Attr.age ≠ 35 ∧
      lookupAttr witnessCred.attrs Attr.govId ≠ 111999 := by
  decide

/-- Hollow audit (Test D): no leg is a supplied field. The
same network recognises the claim without authorising
financing (Stages 1864/1880), correction reverses a proof
denial (1911), and flipping only the facility condition moves
the proof gate from approved to conditional. -/
theorem gate_capstone_not_supplied_hollow :
    RecognizedClaim herdClaim rulebookV1 10 ∧
      ¬ FinancingAuthorized [] herdClaim ∧
      gateDecisionFromProof true true
          (proofValidFor
            { witnessCred with attrs := [(Attr.age, 17)] })
          canonicalPolicy = GateOutcome.denied ∧
      canonicalGateOutcome = GateOutcome.approved ∧
      gateDecisionFromProof true true (proofValidFor witnessCred)
          { canonicalPolicy with facilityAvailable := false }
        = GateOutcome.conditional ∧
      InstitutionalViability canonicalInstitutionalState :=
  ⟨institutional_access_capstone_PARTIAL.2.2.1,
    institutional_access_capstone_PARTIAL.2.2.2.1,
    correction_reverses_proof_decision.2.1, witness_1909.1,
    valid_proof_not_must_approve_NEGATIVE.2.1,
    recursivePoliticalEconomyCapstone1880_PARTIAL.2.2.2.1⟩

/-- Headline, PARTIAL conditional: Theorem B in-model. A finite
gate network verifies the eligibility condition from a private
proof under a lawful, purpose-bound, minimum-disclosure,
exact-version request; decides in five outcomes without valid
proof compelling approval; records a reasoned receipt
disclosing nothing; and provides correction and independent
appeal, while unnecessary data stays outside the verifier's
permitted view and cross-purpose access stays closed. -/
theorem privacyPreservingGateCapstone1912_PARTIAL :
    canonicalGateOutcome = GateOutcome.approved ∧
      minimumDisclosureAccepted canonicalProofRequest = true ∧
      exactVersionCheck recognitionGateSpec canonicalProofRequest
          canonicalGateContext = true ∧
      ReceiptWellFormed recognitionGateSpec canonicalProofRequest
          canonicalReceipt ∧
      canonicalReceipt.disclosed = [] ∧
      ProofAppealValid canonicalGovernance recognitionGateSpec
          canonicalProofAppeal ∧
      gateDecisionFromProof true true (proofValidFor witnessCred)
          { canonicalPolicy with facilityAvailable := false }
        = GateOutcome.conditional ∧
      (evaluate financingGateSpec herdClaim canonicalEvidence
          [] 10).outcome = GateOutcome.conditional ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨witness_1912.2.2.2.2.2.1, witness_1912.2.1, witness_1912.2.2.2.1,
    witness_1912.2.2.2.2.2.2.1, witness_1912.2.2.2.2.2.2.2.1,
    witness_1912.2.2.2.2.2.2.2.2.1,
    gate_capstone_leg_drop_NEGATIVE.2.2.2.1, witness_1912.2.2.2.2.2.2.2.2.2.2.2,
    gate_capstone_leg_drop_NEGATIVE.2.2.2.2.2⟩

#print axioms PrivacyGate.privacyPreservingGateCapstone1912_PARTIAL
#print axioms PrivacyGate.gate_capstone_leg_drop_NEGATIVE
#print axioms PrivacyGate.witness_1912

end PrivacyGate
