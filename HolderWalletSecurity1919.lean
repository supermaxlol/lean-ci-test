/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CredentialRecoveryAndKeyRotation1918

/-!
# Holder wallet security (Stage 1919, Wave V)

Plan: specify safe storage, presentation consent and secret
protection. The wallet holds the secret and credential; a
presentation is produced only when the wallet is unlocked and a
consent record for exactly this relationship, purpose and nonce is
granted. The output is a bound proof tag pair: no field can carry
the secret or an attribute.

Overlap audit (exact): composes Stage 1902 `bindProof` /
`verifyBound`, Stage 1905 `canonicalProofRequest`, Stage 1913
`Relationship` / `pairwiseId`, Stage 1918 `rotatedCred` /
`recoveryAccepted`, Stage 1909 `proofValidFor`. No earlier module
models holder-side consent or storage; Stage 1897 possession assumes
the secret is already available to the prover.

**Status: PARTIAL (conditional).** Device security, biometric
unlock, backup encryption and malware resistance are OPEN
implementation questions. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace CrossInstitutionPrivacy

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- Holder consent for one presentation: relationship, purpose,
challenge nonce, and whether consent was granted. -/
structure PresentationConsent where
  rel : Relationship
  purpose : Purpose
  nonce : Nat
  granted : Bool
  deriving DecidableEq, Repr

/-- The holder wallet: secret, credential, unlock state. The secret
never leaves this structure in any output type below. -/
structure Wallet where
  secret : Nat
  cred : PrivateEligibility.Credential
  unlocked : Bool
  deriving DecidableEq, Repr

/-- Produce a presentation only from an unlocked wallet with granted
consent matching the context purpose and nonce; otherwise nothing. -/
def walletPresent (wallet : Wallet) (consent : PresentationConsent)
    (ctx : PrivateEligibility.ProofContext) : Option BoundProof :=
  if wallet.unlocked && consent.granted
      && consent.nonce == ctx.nonce
      && purposeCode consent.purpose == ctx.purpose then
    some (bindProof ctx wallet.cred.id)
  else
    none

def canonicalWallet : Wallet := ⟨42, witnessCred, true⟩

def canonicalConsent : PresentationConsent :=
  ⟨registryRel, Purpose.ownershipRecognition, 12345, true⟩

/-- Witness (Test A): unlocked wallet plus matching granted consent
produces exactly the canonical bound proof, which verifies in the
canonical gate context, and the private proof is valid. -/
theorem witness_1919 :
    walletPresent canonicalWallet canonicalConsent
        canonicalGateContext = some canonicalBound ∧
      verifyBound canonicalGateContext witnessCred.id
          canonicalBound = true ∧
      proofValidFor witnessCred = true := by
  refine ⟨by decide, by decide, witness_1913.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypotheses named). No consent, a locked
wallet, consent for a lending purpose, and consent for a stale nonce
each produce no presentation at all. -/
theorem wallet_consent_drop_NEGATIVE :
    walletPresent canonicalWallet
        { canonicalConsent with granted := false }
        canonicalGateContext = none ∧
      walletPresent { canonicalWallet with unlocked := false }
          canonicalConsent canonicalGateContext = none ∧
      walletPresent canonicalWallet
          { canonicalConsent with purpose := Purpose.lending }
          canonicalGateContext = none ∧
      walletPresent canonicalWallet
          { canonicalConsent with nonce := 999 }
          canonicalGateContext = none := by
  decide

/-- Privacy test: the presentation output does not determine the
secret; a wallet whose secret is a modulus apart produces the
identical bound proof, and consent records carry no secret. -/
theorem wallet_privacy_not_determining :
    walletPresent canonicalWallet canonicalConsent
        canonicalGateContext
      = walletPresent { canonicalWallet with
            secret := 42 + tagModulus } canonicalConsent
          canonicalGateContext ∧
      pairwiseId canonicalWallet.secret registryRel
        = pairwiseId (42 + tagModulus) registryRel := by
  decide

/-- Hollow audit (Test D): output is computed from unlock, consent
and context; flipping consent alone flips some to none, and after
rotation the wallet presents the reissued credential id. -/
theorem wallet_not_supplied_hollow :
    walletPresent canonicalWallet canonicalConsent
        canonicalGateContext = some canonicalBound ∧
      walletPresent canonicalWallet
          { canonicalConsent with granted := false }
          canonicalGateContext = none ∧
      walletPresent ⟨77, rotatedCred, true⟩ canonicalConsent
          canonicalGateContext
        = some (bindProof canonicalGateContext rotatedCred.id) := by
  decide

/-- Headline, PARTIAL conditional: presentations require an unlocked
wallet and exact granted consent, produce only a bound tag pair,
and are withheld otherwise. -/
theorem holderWalletSecurity1919_canonical_check_PARTIAL :
    walletPresent canonicalWallet canonicalConsent
        canonicalGateContext = some canonicalBound ∧
      walletPresent canonicalWallet
          { canonicalConsent with granted := false }
          canonicalGateContext = none ∧
      walletPresent { canonicalWallet with unlocked := false }
          canonicalConsent canonicalGateContext = none :=
  ⟨witness_1919.1, wallet_consent_drop_NEGATIVE.1,
    wallet_consent_drop_NEGATIVE.2.1⟩

#print axioms CrossInstitutionPrivacy.holderWalletSecurity1919_canonical_check_PARTIAL
#print axioms CrossInstitutionPrivacy.wallet_consent_drop_NEGATIVE
#print axioms CrossInstitutionPrivacy.witness_1919

end CrossInstitutionPrivacy
