/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MetadataCorrelationResistance1917

/-!
# Credential recovery and key rotation (Stage 1918, Wave V)

Plan: recover credentials and change keys without exposing permanent
identity links. Recovery needs a threshold of shares reconstructing
the holder secret; rotation reissues the credential under a new
credential id and a new holder key, so the old secret no longer
proves possession, the new secret does, pairwise identifiers change,
and the verifier view is unchanged. Retaining the old credential id
would keep a permanent link: the NEGATIVE.

Overlap audit (exact): composes Stage 1897 `makePossession` /
`verifyPossession` / `possession_completeness` / `publicKeyOf`,
Stage 1904 `privateEligibilityAccepted` / `eligibilityView`, Stage
1901 `signatureTag`, Stage 1902 `bindProof`, Stage 1913
`pairwiseId`. No earlier module models recovery shares or rotation;
Stage 1903 revocation is status, not key change.

**Status: PARTIAL (conditional crypto).** Share distribution,
guardian honesty and issuer reissuance policy are OPEN. Counts
0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace CrossInstitutionPrivacy

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- Sum of recovery shares, the abstract reconstruction. -/
def shareSum : List Nat → Nat
  | [] => 0
  | s :: rest => s + shareSum rest

/-- Recovery is accepted exactly when at least two shares are
presented and they reconstruct the committed secret. -/
def recoveryAccepted (shares : List Nat) (secret : Nat) : Bool :=
  decide (2 ≤ shares.length) && shareSum shares == secret

/-- The reissued credential after rotation: new credential id, new
holder key from the new secret, same issuer, schema and attributes.
No field carries the old id or old key. -/
def rotatedCred : PrivateEligibility.Credential :=
  { witnessCred with id := 17, holderKey := publicKeyOf 77 }

/-- Witness (Test A): two shares recover the canonical secret; the
new secret proves possession of the rotated credential and the full
private eligibility relation accepts the reissued credential; the
pairwise identifier changes with the key. -/
theorem witness_1918 :
    recoveryAccepted [20, 22] 42 = true ∧
      verifyPossession rotatedCred 12345
          (makePossession rotatedCred 77 12345) = true ∧
      privateEligibilityAccepted witnessIssuerEntry rotatedCred
          canonicalGateContext witnessSnapshot 10
          (makePossession rotatedCred 77 canonicalGateContext.nonce)
          (signatureTag witnessIssuerEntry.key rotatedCred)
          (bindProof canonicalGateContext rotatedCred.id) = true ∧
      pairwiseId 77 registryRel ≠ pairwiseId 42 registryRel := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- NEGATIVE (Test B, dropped hypotheses named). One share does not
recover; wrong shares do not recover; the old secret no longer
proves possession after rotation; and a rotation that retained the
old credential id would keep an exact permanent link between the
old and new credentials. -/
theorem recovery_rotation_drop_NEGATIVE :
    recoveryAccepted [42] 42 = false ∧
      recoveryAccepted [20, 21] 42 = false ∧
      verifyPossession rotatedCred 12345
          (makePossession rotatedCred 42 12345) = false ∧
      ({ witnessCred with holderKey := publicKeyOf 77 } : PrivateEligibility.Credential).id
        = witnessCred.id ∧
      rotatedCred.id ≠ witnessCred.id := by
  decide

/-- Privacy test: rotation changes identifier and key while the
verifier view stays identical, so the reissued credential is not
linkable to the old one through the permitted view. -/
theorem rotation_privacy_not_determining :
    eligibilityView rotatedCred canonicalGateContext witnessSnapshot
        = eligibilityView witnessCred canonicalGateContext
            witnessSnapshot ∧
      pairwiseId 77 registryRel ≠ pairwiseId 42 registryRel ∧
      rotatedCred.holderKey ≠ witnessCred.holderKey := by
  decide

/-- Hollow audit (Test D): possession after rotation is computed
from the new key; the general completeness theorem applies to the
new secret and the old secret is rejected on the same credential. -/
theorem rotation_not_supplied_hollow :
    verifyPossession rotatedCred 999
        (makePossession rotatedCred 77 999) = true ∧
      verifyPossession rotatedCred 999
          (makePossession rotatedCred 42 999) = false :=
  ⟨possession_completeness rotatedCred 77 999 rfl, by decide⟩

/-- Headline, PARTIAL conditional: threshold recovery, rotation to a
new id and key with the old secret rejected, new secret accepted
end-to-end, and no permanent identifier link in the verifier view. -/
theorem credentialRecoveryAndKeyRotation1918_canonical_check_PARTIAL :
    recoveryAccepted [20, 22] 42 = true ∧
      recoveryAccepted [42] 42 = false ∧
      verifyPossession rotatedCred 12345
          (makePossession rotatedCred 42 12345) = false ∧
      pairwiseId 77 registryRel ≠ pairwiseId 42 registryRel ∧
      eligibilityView rotatedCred canonicalGateContext witnessSnapshot
        = eligibilityView witnessCred canonicalGateContext
            witnessSnapshot :=
  ⟨witness_1918.1, recovery_rotation_drop_NEGATIVE.1,
    recovery_rotation_drop_NEGATIVE.2.2.1, witness_1918.2.2.2,
    rotation_privacy_not_determining.1⟩

#print axioms CrossInstitutionPrivacy.credentialRecoveryAndKeyRotation1918_canonical_check_PARTIAL
#print axioms CrossInstitutionPrivacy.recovery_rotation_drop_NEGATIVE
#print axioms CrossInstitutionPrivacy.witness_1918

end CrossInstitutionPrivacy
