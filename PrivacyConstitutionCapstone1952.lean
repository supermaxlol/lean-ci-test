/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalPrivacyViability1951

/-!
# Privacy constitution capstone (Stage 1952, Wave IX)

Plan: compose rights and privacy constraints with the
governance architecture from Stages 1845-1880. On one
canonical path: minimal disclosure by default (1945),
purpose-limited processing (1946), no universal profile
(1947), anti-coercive demand with referral remedy (1948),
human review for adverse decisions (1949), independent
verification and audit (1950, composing 1847), privacy
viability under disturbance (1951, composing 1861-1863),
the privacy-preserving gate itself (1912, Theorem B), and
the recursive political economy capstone leg (1880).
Constitutional principle: an institution may verify the
condition necessary for a legitimate decision, but it does
not thereby acquire an unlimited right to know, retain or
reuse the private information behind that condition. Zero-
knowledge proofs improve the disclosure mechanism; they do
not by themselves make the policy enforced legitimate, and
no leg of this capstone claims rule legitimacy.

Overlap audit (exact): composes Stages 1945-1951 headlines,
Stage 1912 `privacyPreservingGateCapstone1912_PARTIAL` /
`gate_capstone_not_supplied_hollow`, Stage 1920
`crossInstitutionalPrivacyCapstone1920_PARTIAL` (pairwise
identifiers, domain separation, scoped nullifiers, metadata,
wallet consent; imported via Stage 1945), Stage 1880 viability
leg through 1912, Stage 1847 independent verification
through 1950, Stages 1861-1863 through 1951. No earlier
module joins the constitutional safeguards, the
cross-institution privacy mechanisms, the gate and the
governance architecture; that join is this stage. No IX->VIII
join is claimed: covering AI execution certificates would be a
new decision, not a repair.

**Status: PARTIAL (conditional).** The composition is
proved in-model. OPEN: legitimacy of underlying rules,
retention/reuse enforcement, deployed correlation through
metadata, timing and collusion (the Wave V mechanisms are
composed in-model above), concrete cryptographic
instantiation, and every material/normative validity question. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyConstitution

open InstitutionalAccessControl PrivateEligibility PrivacyGate
  CrossInstitutionPrivacy

/-- Witness (Test A): the full constitutional path in one
tuple. Default request accepted with empty disclosure,
purpose-limited processing, no cross-purpose aggregation,
non-coercive demand, review route valid, audit separated,
privacy viable, gate approved, financing still conditional
on the same claim (recognition is not financing). -/
theorem witness_1952 :
    minimumDisclosureAccepted (defaulted canonicalProofRequest)
        = true ∧
      processingAllowed canonicalProofRequest
        Purpose.ownershipRecognition = true ∧
      aggregationPermitted canonicalProofRequest
        { canonicalProofRequest with purpose := Purpose.lending }
        = false ∧
      coerciveDemand canonicalProofRequest = false ∧
      humanReviewRequired GateOutcome.denied = true ∧
      ProofAppealValid canonicalGovernance recognitionGateSpec
        canonicalProofAppeal ∧
      auditSeparated canonicalGovernance verifierInst registry ∧
      PrivacyViable ∧
      canonicalGateOutcome = GateOutcome.approved ∧
      (evaluate financingGateSpec herdClaim canonicalEvidence
        [] 10).outcome = GateOutcome.conditional :=
  ⟨by decide, witness_1946.1, universal_profile_NEGATIVE.1,
    witness_1948.1, witness_1949.1, witness_1911.1,
    witness_1950.1, witness_1951, witness_1945.2.2.2,
    witness_1912.2.2.2.2.2.2.2.2.2.2.2⟩

/-- NEGATIVE (Test B, dropped hypotheses named per leg).
Departing from the default is rejected; cross-purpose
processing and aggregation fail; the coercive demand is
referred not denied; captured governance defeats review and
audit; idleness breaks viability. Each safeguard is
load-bearing on the same model. -/
theorem constitution_leg_drop_NEGATIVE :
    minimumDisclosureAccepted
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } = false ∧
      processingAllowed canonicalProofRequest Purpose.lending
        = false ∧
      aggregationPermitted canonicalProofRequest
        { canonicalProofRequest with purpose := Purpose.healthCare }
        = false ∧
      coerciveDemand
        { canonicalProofRequest with
          requestedAttrs := [Attr.age] } = true ∧
      ¬ ProofAppealValid capturedGovernance recognitionGateSpec
        canonicalProofAppeal ∧
      ¬ IndependentVerification capturedGovernance canonicalMatrix
        canonicalEvidence ∧
      ¬ InstitutionalViability
        (successorState canonicalInstitutionalState idleAction
          Disturbance.facilityWithdrawn) :=
  ⟨nondefault_disclosure_NEGATIVE.1,
    cross_purpose_processing_NEGATIVE.1,
    no_universal_profile_not_supplied_hollow.2,
    coercive_demand_NEGATIVE.2.1, nominal_review_NEGATIVE.2.1,
    self_audit_NEGATIVE.2.2.1,
    idle_breaks_privacy_viability_NEGATIVE⟩

/-- Privacy test: the verifier's permitted view excludes
unnecessary personal data throughout the constitutional
path; the receipt discloses nothing and the bank cannot
bringing health data into lending. -/
theorem constitution_privacy :
    canonicalReceipt.disclosed = [] ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨by decide, data_boundary_no_cross_purpose.1⟩

/-- Hollow audit (Test D): no leg is a supplied field. The
same network recognises the claim without authorising
financing, correction reverses a proof denial, and flipping
only the facility condition moves the gate from approved to
conditional (Stage 1912 hollow legs composed). -/
theorem constitution_not_supplied_hollow :
    RecognizedClaim herdClaim rulebookV1 10 ∧
      ¬ FinancingAuthorized [] herdClaim ∧
      canonicalGateOutcome = GateOutcome.approved ∧
      gateDecisionFromProof true true (proofValidFor witnessCred)
          { canonicalPolicy with facilityAvailable := false }
        = GateOutcome.conditional ∧
      InstitutionalViability canonicalInstitutionalState :=
  ⟨gate_capstone_not_supplied_hollow.1,
    gate_capstone_not_supplied_hollow.2.1,
    gate_capstone_not_supplied_hollow.2.2.2.1,
    gate_capstone_not_supplied_hollow.2.2.2.2.1,
    gate_capstone_not_supplied_hollow.2.2.2.2.2⟩

/-- Headline, PARTIAL conditional: rights and privacy
constraints composed with the 1845-1880 governance
architecture and the 1912 privacy-preserving gate on one
canonical path, with every safeguard load-bearing under its
named dropped hypothesis. Rule legitimacy is not claimed. -/
theorem privacyConstitutionCapstone1952_PARTIAL :
    PrivacyViable ∧
      canonicalGateOutcome = GateOutcome.approved ∧
      canonicalReceipt.disclosed = [] ∧
      processingAllowed canonicalProofRequest
        Purpose.ownershipRecognition = true ∧
      coerciveDemand canonicalProofRequest = false ∧
      auditSeparated canonicalGovernance verifierInst registry ∧
      (∀ t : Nat, InstitutionalViability
        (trajectory maintenancePolicy constDisturbance
          canonicalInstitutionalState t)) ∧
      (evaluate financingGateSpec herdClaim canonicalEvidence
        [] 10).outcome = GateOutcome.conditional ∧
      ¬ CanAccess bank DataField.health Purpose.lending ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      verifyInDomain registryDomain 12345 witnessCred.id
          canonicalBound = true ∧
      verifyInDomain bankDomain 12345 witnessCred.id
          canonicalBound = false ∧
      nullifierAccepted 42 registryScope
          (recordUse 42 registryScope []) = false ∧
      metadataView canonicalRaw = metadataView secondRaw ∧
      walletPresent canonicalWallet canonicalConsent
          canonicalGateContext = some canonicalBound :=
  ⟨witness_1951, witness_1945.2.2.2, by decide,
    witness_1946.1, witness_1948.1, witness_1950.1,
    privacy_viability_preserved.1,
    witness_1912.2.2.2.2.2.2.2.2.2.2.2,
    data_boundary_no_cross_purpose.1,
    crossInstitutionalPrivacyCapstone1920_PARTIAL.1,
    crossInstitutionalPrivacyCapstone1920_PARTIAL.2.1,
    crossInstitutionalPrivacyCapstone1920_PARTIAL.2.2.1,
    crossInstitutionalPrivacyCapstone1920_PARTIAL.2.2.2.1,
    crossInstitutionalPrivacyCapstone1920_PARTIAL.2.2.2.2.1,
    crossInstitutionalPrivacyCapstone1920_PARTIAL.2.2.2.2.2.1⟩

/-- Witness (Test A) for the Wave V composition: applying the
capstone, the constitutional path and the cross-institution
mechanisms hold on the same canonical holder -- gate approved
with empty disclosure, pairwise identifiers distinct across
relationships, the presentation verifying only in its domain, and
the wallet presenting with consent. -/
theorem witness_waveV_bridge1952 :
    canonicalGateOutcome = GateOutcome.approved ∧
      canonicalReceipt.disclosed = [] ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      pairwiseId 42 bankRel ≠ pairwiseId 42 universityRel ∧
      verifyInDomain registryDomain 12345 witnessCred.id
          canonicalBound = true ∧
      walletPresent canonicalWallet canonicalConsent
          canonicalGateContext = some canonicalBound :=
  ⟨privacyConstitutionCapstone1952_PARTIAL.2.1,
    privacyConstitutionCapstone1952_PARTIAL.2.2.1,
    privacyConstitutionCapstone1952_PARTIAL.2.2.2.2.2.2.2.2.2.1,
    witness_1920.2.1,
    privacyConstitutionCapstone1952_PARTIAL.2.2.2.2.2.2.2.2.2.2.1,
    privacyConstitutionCapstone1952_PARTIAL.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- NEGATIVE (Test B, dropped hypotheses named per Wave V leg).
A global identifier joins all three institutions, the registry
proof fails in the bank domain, a duplicate scoped use is
rejected, and without consent the wallet presents nothing (Stage
1920 `cross_institutional_leg_drop_NEGATIVE`, composed): the
constitutional safeguards do not by themselves supply these
mechanisms, and each mechanism leg is load-bearing. -/
theorem constitution_waveV_drop_NEGATIVE :
    globalId 42 = globalId 42 ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      verifyInDomain bankDomain 12345 witnessCred.id
          canonicalBound = false ∧
      nullifierAccepted 42 registryScope
          (recordUse 42 registryScope []) = false ∧
      walletPresent canonicalWallet
          { canonicalConsent with granted := false }
          canonicalGateContext = none :=
  ⟨cross_institutional_leg_drop_NEGATIVE.1,
    cross_institutional_leg_drop_NEGATIVE.2.1,
    cross_institutional_leg_drop_NEGATIVE.2.2.1,
    cross_institutional_leg_drop_NEGATIVE.2.2.2.1,
    cross_institutional_leg_drop_NEGATIVE.2.2.2.2.2.1⟩

/-- Hollow audit (Test D) for the Wave V composition: flipping
the domain, the spent set or consent each flips its leg on the
same canonical holder while the constitutional legs stand (Stage
1920 hollow legs composed). No composed leg is a supplied field. -/
theorem constitution_waveV_not_supplied_hollow :
    verifyInDomain registryDomain 12345 witnessCred.id
        canonicalBound = true ∧
      verifyInDomain bankDomain 12345 witnessCred.id
          canonicalBound = false ∧
      nullifierAccepted 42 registryScope [] = true ∧
      nullifierAccepted 42 registryScope
          (recordUse 42 registryScope []) = false ∧
      walletPresent canonicalWallet canonicalConsent
          canonicalGateContext = some canonicalBound ∧
      walletPresent canonicalWallet
          { canonicalConsent with granted := false }
          canonicalGateContext = none :=
  ⟨cross_institutional_not_supplied_hollow.1,
    cross_institutional_not_supplied_hollow.2.1,
    cross_institutional_not_supplied_hollow.2.2.1,
    cross_institutional_not_supplied_hollow.2.2.2.1,
    cross_institutional_not_supplied_hollow.2.2.2.2.2.2.1,
    cross_institutional_not_supplied_hollow.2.2.2.2.2.2.2⟩

#print axioms PrivacyConstitution.witness_waveV_bridge1952
#print axioms PrivacyConstitution.constitution_waveV_drop_NEGATIVE
#print axioms PrivacyConstitution.constitution_waveV_not_supplied_hollow
#print axioms PrivacyConstitution.privacyConstitutionCapstone1952_PARTIAL
#print axioms PrivacyConstitution.constitution_leg_drop_NEGATIVE
#print axioms PrivacyConstitution.witness_1952

end PrivacyConstitution
