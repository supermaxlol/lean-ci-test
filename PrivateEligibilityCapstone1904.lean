/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PrivacyPreservingRevocation1903

/-!
# Private eligibility capstone (Stage 1904, Wave III)

Plan: complete an end-to-end eligibility proof with a private
witness. First demonstration: age at least 18 without revealing
exact birth date, government identification number, home
address or unrelated records. This composes Stages 1897-1903 on
one credential, one issuer entry, one context and one status
snapshot, and states Theorem A of the plan in-model: completeness
for the valid credential, soundness legs against invalid
credentials (wrong holder secret, unauthorised scope, under-age
attribute, replayed context, revoked status each rejected),
zero-knowledge-shaped privacy (two witnesses with different
exact age, birth date, government id and address produce the
identical verifier view), correct binding to purpose and rule
version, and replay protection. It does not establish that the
issuer's original real-world observation was true, nor that the
institution may legitimately demand the proof; those are the
plan's foundational invariant and Wave IV/IX questions.

Overlap audit (exact): composes 1897 `verifyPossession`, 1898
`disclose`, 1899 `predicateView`, 1900 `rangeView`, 1901
`verifySignature`, 1902 `verifyBound`, 1903 `checkStatus`.
Phase A/B gate objects (1818 gate core, 1821 single-gate
semantics, 1822 gate outcomes) are not imported: connecting
this proof to a gate decision is Wave IV 1905-1912. Waves I-II are
now composed through the Stage 1897 imports and the bridge theorems
of Stages 1897/1901/1902/1903, composed together below. Honest
boundary: the demonstration objects (`witnessCred`,
`witnessIssuerEntry`, `witnessContext`) do not themselves correspond
to the Wave I/II canonical objects; the bridges join the
corresponding bridge objects, and the NEGATIVE below proves the
demonstration objects do not bridge. Acceptance of the demonstration
and Wave I acceptance of the canonical credential are separate legs
joined by those bridge predicates, not an identification. No
superseded index
draft for 1904: 0 keep as-is.

**Status: PARTIAL (conditional crypto).** Every leg is proved
against the abstract tag interface; a concrete proof system and
discharged error bounds are OPEN, and the Stage 1896 registry
entries remain assumed/open. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace PrivateEligibility

/-- The full private-eligibility relation, Theorem A's legs as
one conjunction: holder possession of the credential, issuer
authenticity within authorised scope, the age predicate over
the private attribute, context binding, and current
non-revoked status. Disclosure is empty: no attribute is
revealed at all in the demonstration. -/
def privateEligibilityAccepted (entry : IssuerEntry)
    (cred : Credential) (ctx : ProofContext)
    (snap : StatusSnapshot) (currentEpoch : Nat)
    (possession : PossessionProof) (sigTag : Nat)
    (bound : BoundProof) : Bool :=
  verifyPossession cred ctx.nonce possession &&
    verifySignature entry cred Attr.age sigTag &&
    (predicateView cred ⟨Attr.age, 18⟩).result &&
    verifyBound ctx cred.id bound &&
    checkStatus currentEpoch snap cred &&
    disclose [] cred.attrs == []

/-- The honest presentation for the witness credential in the
witness context: possession answered from secret 42, the issuer
tag, and the payload sealed to the witness context. -/
def witnessPossession : PossessionProof :=
  makePossession witnessCred 42 witnessContext.nonce

def witnessSigTag : Nat :=
  signatureTag witnessIssuerEntry.key witnessCred

def witnessBound : BoundProof :=
  bindProof witnessContext witnessCred.id

/-- Everything the verifier sees in the demonstration: issuer,
schema, predicate kind/threshold/result, context tag, status
epoch/outcome/accumulator, and the empty disclosure. There is
no field for birth date, government id, address or exact age. -/
structure EligibilityVerifierView where
  issuer : Nat
  schema : Nat
  predicate : PredicateProofView
  contextTag : Nat
  status : StatusProofView
  disclosed : List (Attr × Nat)
  deriving DecidableEq, Repr

def eligibilityView (cred : Credential) (ctx : ProofContext)
    (snap : StatusSnapshot) : EligibilityVerifierView where
  issuer := cred.issuer
  schema := cred.schema
  predicate := predicateView cred ⟨Attr.age, 18⟩
  contextTag := contextTag ctx
  status := statusView snap cred
  disclosed := disclose [] cred.attrs

/-- Completeness, the demonstration: the canonical holder
proves age at least 18 end-to-end, disclosing nothing. -/
theorem witness_1904 :
    privateEligibilityAccepted witnessIssuerEntry witnessCred
        witnessContext witnessSnapshot 10 witnessPossession
        witnessSigTag witnessBound = true ∧
      eligibilityView witnessCred witnessContext witnessSnapshot
        = ⟨3, 2, ⟨Attr.age, 18, true⟩,
            contextTag witnessContext, ⟨10, true, 424242⟩,
            []⟩ := by
  decide

/-- Soundness legs, NEGATIVE: each Theorem A condition is
load-bearing. Wrong holder secret, unauthorised scope entry,
under-age attribute, and revoked credential are each rejected
with every other leg intact; replay is rejected by the Stage
1902 context check composed here. -/
theorem eligibility_soundness_legs_NEGATIVE :
    privateEligibilityAccepted witnessIssuerEntry witnessCred
        witnessContext witnessSnapshot 10
        (makePossession witnessCred 43 witnessContext.nonce)
        witnessSigTag witnessBound = false ∧
      privateEligibilityAccepted
        { witnessIssuerEntry with scope := Attr.income }
        witnessCred witnessContext witnessSnapshot 10
        witnessPossession witnessSigTag witnessBound = false ∧
      privateEligibilityAccepted witnessIssuerEntry
        { witnessCred with attrs := [(Attr.age, 17),
            (Attr.govId, 999111), (Attr.address, 555222),
            (Attr.birthDate, 20080101)] }
        witnessContext witnessSnapshot 10 witnessPossession
        witnessSigTag witnessBound = false ∧
      privateEligibilityAccepted witnessIssuerEntry
        { witnessCred with id := 8 } witnessContext
        witnessSnapshot 10 witnessPossession witnessSigTag
        witnessBound = false ∧
      privateEligibilityAccepted witnessIssuerEntry witnessCred
        { witnessContext with nonce := 54321 } witnessSnapshot 10
        witnessPossession witnessSigTag witnessBound = false ∧
      privateEligibilityAccepted witnessIssuerEntry witnessCred
        { witnessContext with ruleVersion := 4 } witnessSnapshot
        10 witnessPossession witnessSigTag witnessBound
        = false := by
  decide

/-- Privacy, the demonstration's point: a second holder witness
aged 35 with different birth date, government id and address is
also accepted and produces the identical verifier view. The
view therefore determines none of exact age, birth date,
government id or address. Conditional on a real proof system
realising this view discipline. -/
theorem eligibility_privacy_age18_demo :
    privateEligibilityAccepted witnessIssuerEntry
        { witnessCred with
          attrs := [(Attr.age, 35), (Attr.income, 1),
            (Attr.govId, 111999), (Attr.address, 222555),
            (Attr.birthDate, 19900101)] }
        witnessContext witnessSnapshot 10 witnessPossession
        witnessSigTag witnessBound = true ∧
      eligibilityView witnessCred witnessContext witnessSnapshot
        = eligibilityView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.income, 1),
                (Attr.govId, 111999), (Attr.address, 222555),
                (Attr.birthDate, 19900101)] }
            witnessContext witnessSnapshot ∧
      lookupAttr witnessCred.attrs Attr.age ≠ 35 ∧
      lookupAttr witnessCred.attrs Attr.birthDate ≠ 19900101 := by
  decide

/-- The plan's foundational invariant, formalised: acceptance
is a statement about the credential's recorded attribute under
the relation, not about reality. An external real age below 18
is consistent with acceptance, because real age is not an input
the proof can see; issuer observation truth remains a separate
provenance question. -/
theorem accepted_does_not_establish_real_age :
    ∃ cred : Credential, ∃ realAge : Nat,
      privateEligibilityAccepted witnessIssuerEntry cred
          witnessContext witnessSnapshot 10 witnessPossession
          witnessSigTag witnessBound = true ∧
        realAge < 18 :=
  ⟨witnessCred, 10, witness_1904.1, by decide⟩

/-- Hollow audit: acceptance is computed leg by leg, not
supplied; flipping only the secret flips the whole capstone,
and the range leg of Stage 1900 agrees on the same credential
without entering the view. -/
theorem eligibility_not_supplied_hollow :
    privateEligibilityAccepted witnessIssuerEntry witnessCred
        witnessContext witnessSnapshot 10 witnessPossession
        witnessSigTag witnessBound = true ∧
      privateEligibilityAccepted witnessIssuerEntry witnessCred
        witnessContext witnessSnapshot 10
        (makePossession witnessCred 41 witnessContext.nonce)
        witnessSigTag witnessBound = false ∧
      (rangeView rangeWitnessCred ⟨RangeKind.age, 18, 65⟩).result
        = (predicateView rangeWitnessCred ⟨Attr.age, 18⟩).result
      := by
  decide

/-- Headline, PARTIAL conditional crypto: Theorem A in-model.
Completeness for the valid credential, each soundness leg
rejected when dropped, identical verifier view across different
exact ages and identity attributes with empty disclosure, and
acceptance kept distinct from real-world truth. -/
theorem privateEligibilityCapstone1904_PARTIAL :
    privateEligibilityAccepted witnessIssuerEntry witnessCred
        witnessContext witnessSnapshot 10 witnessPossession
        witnessSigTag witnessBound = true ∧
    privateEligibilityAccepted witnessIssuerEntry
        { witnessCred with attrs := [(Attr.age, 17)] }
        witnessContext witnessSnapshot 10 witnessPossession
        witnessSigTag witnessBound = false ∧
    eligibilityView witnessCred witnessContext witnessSnapshot
        = eligibilityView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.govId, 111999),
                (Attr.address, 222555),
                (Attr.birthDate, 19900101)] }
            witnessContext witnessSnapshot ∧
    (eligibilityView witnessCred witnessContext
      witnessSnapshot).disclosed = [] :=
  ⟨witness_1904.1, eligibility_soundness_legs_NEGATIVE.2.2.1,
    by decide, by decide⟩


/-! ## Wave III to Wave I/II bridge composition (Stage 1904)

The four bridges of Stages 1897/1901/1902/1903 composed on their
corresponding objects, alongside the demonstration acceptance and
the Wave I acceptance of the canonical credential. Separate legs,
joined by bridge predicates, not identified. -/

/-- Bridge composition theorem: demonstration acceptance, the
credential bridge (1897), issuer-entry bridge (1901), proof-context
bridge (1902), status/validity bridge (1903), Wave I acceptance for
lending, and the undischarged Stage 1896 registry, in one tuple.
Each leg is an earlier theorem applied. -/
theorem privateEligibility_bridge_composition_1904 :
    privateEligibilityAccepted witnessIssuerEntry witnessCred
        witnessContext witnessSnapshot 10 witnessPossession
        witnessSigTag witnessBound = true ∧
      CredentialBridge1897 bridgeCred1897
        InstitutionalAccessControl.canonicalCredential ∧
      IssuerEntryBridge1901 bridgeIssuerEntry1901
        canonicalRegistryEntry1901 ∧
      ProofContextBridge1902 bridgeContext1902
        InstitutionalAccessControl.canonicalContext ∧
      StatusValidityBridge1903 witnessSnapshot bridgeCred1897
        InstitutionalAccessControl.canonicalCredential 10 ∧
      InstitutionalAccessControl.AcceptedForUse
        InstitutionalAccessControl.canonicalTrustPolicy
        InstitutionalAccessControl.canonicalIssuerRegistry
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.canonicalAttestation
        InstitutionalAccessControl.canonicalValidityWindow 10
        InstitutionalAccessControl.Purpose.lending
        InstitutionalAccessControl.ruleV1 ∧
      ¬ InstitutionalAccessControl.RegistryDischarged
        InstitutionalAccessControl.canonicalRegistry :=
  ⟨witness_1904.1,
    witness_1897_waveI_bridge.1,
    witness_1901_waveI_bridge.1,
    witness_1902_waveII_bridge.1,
    witness_1903_waveI_bridge.1,
    witness_1897_waveI_bridge.2.2.2.2.1,
    witness_1902_registry_bridge.2.2⟩

/-- Witness (Test A) applying the composition: the verifier view of
the demonstration discloses nothing, the bridged credential passes
possession and the snapshot check, and the canonical credential is
valid at time 10. -/
theorem witness_1904_waveI_II_bridge :
    (eligibilityView witnessCred witnessContext
        witnessSnapshot).disclosed = [] ∧
      verifyPossession bridgeCred1897 12345
        (makePossession bridgeCred1897 42 12345) = true ∧
      checkStatus 10 witnessSnapshot bridgeCred1897 = true ∧
      InstitutionalAccessControl.CredentialValidAt
        InstitutionalAccessControl.canonicalCredential
        InstitutionalAccessControl.canonicalValidityWindow 10 ∧
      privateEligibilityAccepted witnessIssuerEntry witnessCred
          witnessContext witnessSnapshot 10 witnessPossession
          witnessSigTag witnessBound = true :=
  ⟨by decide,
    witness_1897_waveI_bridge.2.1,
    witness_1903_waveI_bridge.1.2.2,
    witness_1903_waveI_bridge.2.2.1,
    privateEligibility_bridge_composition_1904.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: correspondence of the
demonstration objects). The demonstration is accepted, yet its
credential, issuer entry and context do not bridge to the Wave I/II
canonical objects: their numerals are different objects, and age
has no Wave I scope. Acceptance does not manufacture correspondence.
Same model, correspondence dropped. -/
theorem privateEligibility_bridge_drop_NEGATIVE :
    privateEligibilityAccepted witnessIssuerEntry witnessCred
        witnessContext witnessSnapshot 10 witnessPossession
        witnessSigTag witnessBound = true ∧
      ¬ CredentialBridge1897 witnessCred
        InstitutionalAccessControl.canonicalCredential ∧
      ¬ IssuerEntryBridge1901 witnessIssuerEntry
        canonicalRegistryEntry1901 ∧
      ¬ ProofContextBridge1902 witnessContext
        InstitutionalAccessControl.canonicalContext :=
  ⟨witness_1904.1,
    credential_bridge_drop_NEGATIVE.2,
    issuer_entry_bridge_drop_NEGATIVE.2.2,
    proof_context_bridge_drop_NEGATIVE.2⟩

/-- Hollow audit (Test D): the composition conclusion is not a
supplied field. Flipping only the holder secret flips demonstration
acceptance while every bridge leg is unchanged, and the registry
leg stays undischarged throughout: acceptance, correspondence and
assumption discharge are computed separately. -/
theorem privateEligibility_bridge_not_supplied_hollow :
    privateEligibilityAccepted witnessIssuerEntry witnessCred
        witnessContext witnessSnapshot 10 witnessPossession
        witnessSigTag witnessBound = true ∧
      privateEligibilityAccepted witnessIssuerEntry witnessCred
          witnessContext witnessSnapshot 10
          (makePossession witnessCred 41 witnessContext.nonce)
          witnessSigTag witnessBound = false ∧
      CredentialBridge1897 bridgeCred1897
        InstitutionalAccessControl.canonicalCredential ∧
      ¬ InstitutionalAccessControl.RegistryDischarged
        InstitutionalAccessControl.canonicalRegistry :=
  ⟨eligibility_not_supplied_hollow.1,
    eligibility_not_supplied_hollow.2.1,
    privateEligibility_bridge_composition_1904.2.1,
    privateEligibility_bridge_composition_1904.2.2.2.2.2.2⟩

#print axioms PrivateEligibility.privateEligibility_bridge_composition_1904
#print axioms PrivateEligibility.witness_1904_waveI_II_bridge
#print axioms PrivateEligibility.privateEligibility_bridge_drop_NEGATIVE
#print axioms PrivateEligibility.privateEligibility_bridge_not_supplied_hollow
#print axioms PrivateEligibility.privateEligibilityCapstone1904_PARTIAL
#print axioms PrivateEligibility.eligibility_soundness_legs_NEGATIVE
#print axioms PrivateEligibility.witness_1904

end PrivateEligibility
