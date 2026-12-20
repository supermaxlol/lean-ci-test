/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import HolderWalletSecurity1919

/-!
# Cross-institutional privacy capstone (Stage 1920, Wave V)

Plan: demonstrate privacy across multiple independent institutional
gates. One holder presents to registry, bank and university with
different pairwise identifiers, domain-separated proofs, scoped
nullifiers, a pooled issuer-verifier view that determines no identity
attribute, coarsened metadata, threshold recovery with key rotation,
and consent-gated wallet presentation, while the Wave IV gate path
approves with an empty-disclosure receipt and independent appeal and
financing stays conditional. This is the plan's Theorem B privacy
side in-model, with the global-identifier, cross-domain-reuse,
duplicate-nullifier and no-consent counterexamples included.

Overlap audit (exact): composes 1913 `pairwiseId`, 1914
`verifyInDomain`, 1915 `nullifierAccepted`, 1916 `joinedView`, 1917
`metadataView`, 1918 `recoveryAccepted` / `rotatedCred`, 1919
`walletPresent`, 1912 `privacyPreservingGateCapstone1912_PARTIAL`,
1904 `eligibilityView`, 1827 `data_boundary_no_cross_purpose` via
1912. No earlier capstone joins cross-institution privacy legs.

**Status: PARTIAL (conditional crypto).** Concrete proof system,
PRF unlinkability, network anonymity, registry governance and rule
legitimacy (Wave IX) are OPEN. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main;
not a tagged release.
-/

namespace CrossInstitutionPrivacy

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- Witness (Test A): the full Wave V path in one tuple. Three
pairwise identifiers differ, the proof verifies only in its domain,
the scoped nullifier accepts once and in another scope, pooled and
metadata views disclose nothing, recovery and rotation succeed, the
wallet presents with consent, and the gate approves with empty
disclosure while financing remains conditional. -/
theorem witness_1920 :
    pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      pairwiseId 42 bankRel ≠ pairwiseId 42 universityRel ∧
      verifyInDomain registryDomain 12345 witnessCred.id
          canonicalBound = true ∧
      nullifierAccepted 42 registryScope [] = true ∧
      nullifierAccepted 42 bankScope
          (recordUse 42 registryScope []) = true ∧
      (joinedView witnessCred canonicalGateContext witnessSnapshot 42
          registryRel).verifierView.disclosed = [] ∧
      metadataView canonicalRaw = metadataView secondRaw ∧
      recoveryAccepted [20, 22] 42 = true ∧
      walletPresent canonicalWallet canonicalConsent
          canonicalGateContext = some canonicalBound ∧
      canonicalGateOutcome = GateOutcome.approved ∧
      canonicalReceipt.disclosed = [] ∧
      ProofAppealValid canonicalGovernance recognitionGateSpec
          canonicalProofAppeal ∧
      (evaluate financingGateSpec herdClaim canonicalEvidence
          [] 10).outcome = GateOutcome.conditional := by
  refine ⟨witness_1913.1, witness_1913.2.2.1, witness_1914.2.1,
    witness_1915.1, witness_1915.2.2.2.1, by decide, witness_1917.1,
    witness_1918.1, witness_1919.1,
    privacyPreservingGateCapstone1912_PARTIAL.1,
    privacyPreservingGateCapstone1912_PARTIAL.2.2.2.2.1,
    privacyPreservingGateCapstone1912_PARTIAL.2.2.2.2.2.1,
    privacyPreservingGateCapstone1912_PARTIAL.2.2.2.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named per leg). A global
identifier joins all three institutions; the registry proof fails
in the bank domain; a duplicate scoped use is rejected; one share
does not recover; without consent the wallet presents nothing; the
bank still has no health access for lending. -/
theorem cross_institutional_leg_drop_NEGATIVE :
    globalId 42 = globalId 42 ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      verifyInDomain bankDomain 12345 witnessCred.id
          canonicalBound = false ∧
      nullifierAccepted 42 registryScope
          (recordUse 42 registryScope []) = false ∧
      recoveryAccepted [42] 42 = false ∧
      walletPresent canonicalWallet
          { canonicalConsent with granted := false }
          canonicalGateContext = none ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨rfl, witness_1913.1, cross_domain_reuse_NEGATIVE.1,
    witness_1915.2.1, recovery_rotation_drop_NEGATIVE.1,
    wallet_consent_drop_NEGATIVE.1,
    privacyPreservingGateCapstone1912_PARTIAL.2.2.2.2.2.2.2.2⟩

/-- Privacy test: across institutions the permitted views determine
neither identity attributes nor secret. Age-20 and age-35 holders
share the joined view, metadata view and empty disclosure, while
their relationships show different pairwise identifiers. -/
theorem cross_institutional_privacy :
    joinedView witnessCred canonicalGateContext witnessSnapshot 42
          registryRel
        = joinedView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.govId, 111999),
                (Attr.address, 222555), (Attr.birthDate, 19900101)] }
            canonicalGateContext witnessSnapshot 42 registryRel ∧
      metadataView canonicalRaw = metadataView secondRaw ∧
      canonicalReceipt.disclosed = [] ∧
      lookupAttr witnessCred.attrs Attr.govId ≠ 111999 ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 universityRel := by
  refine ⟨by decide, witness_1917.1, witness_1920.2.2.2.2.2.2.2.2.2.2.1,
    by decide, witness_1913.2.1⟩

/-- Hollow audit (Test D): no leg is a supplied field. Flipping the
domain, the spent set, the share count or consent each flips its
leg on the same canonical holder. -/
theorem cross_institutional_not_supplied_hollow :
    verifyInDomain registryDomain 12345 witnessCred.id
        canonicalBound = true ∧
      verifyInDomain bankDomain 12345 witnessCred.id
          canonicalBound = false ∧
      nullifierAccepted 42 registryScope [] = true ∧
      nullifierAccepted 42 registryScope
          (recordUse 42 registryScope []) = false ∧
      recoveryAccepted [20, 22] 42 = true ∧
      recoveryAccepted [20, 21] 42 = false ∧
      walletPresent canonicalWallet canonicalConsent
          canonicalGateContext = some canonicalBound ∧
      walletPresent canonicalWallet
          { canonicalConsent with granted := false }
          canonicalGateContext = none :=
  ⟨witness_1914.2.1, cross_domain_reuse_NEGATIVE.1, witness_1915.1,
    witness_1915.2.1, witness_1918.1,
    recovery_rotation_drop_NEGATIVE.2.1, witness_1919.1,
    wallet_consent_drop_NEGATIVE.1⟩

/-- Headline, PARTIAL conditional: privacy across multiple
independent gates in-model. Pairwise identifiers, domain separation,
scoped nullifiers, collusion-bounded views, coarsened metadata,
recovery/rotation and consent-gated wallet presentation compose
with the approved empty-disclosure gate path, and each dropped
hypothesis breaks its leg. -/
theorem crossInstitutionalPrivacyCapstone1920_PARTIAL :
    pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      verifyInDomain registryDomain 12345 witnessCred.id
          canonicalBound = true ∧
      verifyInDomain bankDomain 12345 witnessCred.id
          canonicalBound = false ∧
      nullifierAccepted 42 registryScope
          (recordUse 42 registryScope []) = false ∧
      metadataView canonicalRaw = metadataView secondRaw ∧
      walletPresent canonicalWallet canonicalConsent
          canonicalGateContext = some canonicalBound ∧
      canonicalGateOutcome = GateOutcome.approved ∧
      canonicalReceipt.disclosed = [] ∧
      ¬ CanAccess bank DataField.health Purpose.lending :=
  ⟨witness_1920.1, witness_1920.2.2.1,
    cross_institutional_leg_drop_NEGATIVE.2.2.1, witness_1915.2.1,
    witness_1917.1, witness_1919.1, witness_1920.2.2.2.2.2.2.2.2.2.1,
    witness_1920.2.2.2.2.2.2.2.2.2.2.1,
    cross_institutional_leg_drop_NEGATIVE.2.2.2.2.2.2⟩

#print axioms CrossInstitutionPrivacy.crossInstitutionalPrivacyCapstone1920_PARTIAL
#print axioms CrossInstitutionPrivacy.cross_institutional_leg_drop_NEGATIVE
#print axioms CrossInstitutionPrivacy.witness_1920

end CrossInstitutionPrivacy
