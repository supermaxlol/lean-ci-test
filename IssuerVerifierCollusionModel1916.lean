/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ScopedNullifiers1915

/-!
# Issuer-verifier collusion model (Stage 1916, Wave V)

Plan: model information leakage through issuer-verifier collusion.
The joined view is everything an issuer and a verifier could pool:
issuer, schema, the verifier's eligibility view, the status view and
the pairwise identifier for that relationship. The claim is bounded
and honest: pooling those views still does not determine exact age,
government id, address or birth date, and the status check reports
no presentation context to the issuer. What collusion with a global
identifier or a phone-home status check would leak is the NEGATIVE.

Overlap audit (exact): composes Stage 1904 `eligibilityView`, Stage
1903 `statusView` / `statusViewInContext` /
`status_view_context_independent`, Stage 1913 `pairwiseId` /
`globalId`, Stage 1915 `scopedNullifier`. No earlier module models
two parties pooling views. Issuer-side privacy subversion beyond
this view discipline (timing, issuance tagging) is Stage 1917 and
OPEN.

**Status: PARTIAL (conditional crypto).** Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace CrossInstitutionPrivacy

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- Everything issuer and verifier can pool about one presentation:
issuer, schema, verifier view, status view, pairwise identifier.
There is no field for an identity attribute or a global identifier. -/
structure JoinedView where
  issuer : Nat
  schema : Nat
  verifierView : EligibilityVerifierView
  status : StatusProofView
  pairwise : Nat
  deriving DecidableEq, Repr

def joinedView (cred : PrivateEligibility.Credential) (ctx : PrivateEligibility.ProofContext)
    (snap : StatusSnapshot) (secret : Nat) (rel : Relationship) :
    JoinedView where
  issuer := cred.issuer
  schema := cred.schema
  verifierView := eligibilityView cred ctx snap
  status := statusView snap cred
  pairwise := pairwiseId secret rel

/-- The rejected phone-home design: a status report carrying the
verifier and nonce back to the issuer. Defined only as NEGATIVE. -/
structure PhoneHomeReport where
  verifier : Nat
  nonce : Nat
  credId : Nat
  deriving DecidableEq, Repr

def phoneHome (ctx : PrivateEligibility.ProofContext) (cred : PrivateEligibility.Credential) :
    PhoneHomeReport :=
  ⟨ctx.verifier, ctx.nonce, cred.id⟩

/-- Witness (Test A): the pooled issuer-verifier view of the age-20
canonical holder equals that of an age-35 holder with different
government id, address and birth date, in the same relationship;
the status view is context-independent, so the issuer learns no
presentation context from it. -/
theorem witness_1916 :
    joinedView witnessCred canonicalGateContext witnessSnapshot 42
          registryRel
        = joinedView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.income, 1),
                (Attr.govId, 111999), (Attr.address, 222555),
                (Attr.birthDate, 19900101)] }
            canonicalGateContext witnessSnapshot 42 registryRel ∧
      statusViewInContext canonicalGateContext witnessSnapshot
          witnessCred
        = statusViewInContext witnessContext witnessSnapshot
            witnessCred ∧
      lookupAttr witnessCred.attrs Attr.age ≠ 35 ∧
      lookupAttr witnessCred.attrs Attr.govId ≠ 111999 := by
  refine ⟨by decide,
    status_view_context_independent witnessSnapshot witnessCred
      canonicalGateContext witnessContext, by decide, by decide⟩

/-- NEGATIVE (Test B, dropped hypotheses named). With a global
identifier the pooled records join across registry and bank on the
identical value; with phone-home status the issuer receives the
verifier, nonce and credential id of each presentation; pairwise
identifiers and context-free status are what block both joins. -/
theorem collusion_channel_NEGATIVE :
    globalId 42 = globalId 42 ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      phoneHome canonicalGateContext witnessCred
        = ⟨21, 12345, 7⟩ ∧
      phoneHome witnessContext witnessCred = ⟨21, 12345, 7⟩ ∧
      scopedNullifier 42 registryScope
        ≠ scopedNullifier 42 bankScope := by
  refine ⟨rfl, witness_1913.1, by decide, by decide, witness_1915.2.2.1⟩

/-- Privacy test: pooling does not determine the secret either; a
secret a modulus apart gives the identical joined view. -/
theorem collusion_privacy_not_determining :
    joinedView witnessCred canonicalGateContext witnessSnapshot 42
          registryRel
        = joinedView witnessCred canonicalGateContext witnessSnapshot
            (42 + tagModulus) registryRel ∧
      42 ≠ 42 + tagModulus := by
  decide

/-- Hollow audit (Test D): the joined view is computed; changing the
relationship changes its pairwise leg, so cross-institution pooling
cannot silently reuse one identifier. -/
theorem collusion_not_supplied_hollow :
    (joinedView witnessCred canonicalGateContext witnessSnapshot 42
        registryRel).pairwise
      ≠ (joinedView witnessCred canonicalGateContext witnessSnapshot 42
          bankRel).pairwise ∧
      (joinedView witnessCred canonicalGateContext witnessSnapshot 42
          registryRel).verifierView.disclosed = [] := by
  decide

/-- Headline, PARTIAL conditional: issuer-verifier pooling of the
permitted views determines neither identity attributes nor secret,
status reports no context, and the global/phone-home designs are
the named correlation counterexamples. -/
theorem issuerVerifierCollusionModel1916_canonical_check_PARTIAL :
    joinedView witnessCred canonicalGateContext witnessSnapshot 42
          registryRel
        = joinedView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.govId, 111999),
                (Attr.address, 222555), (Attr.birthDate, 19900101)] }
            canonicalGateContext witnessSnapshot 42 registryRel ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      phoneHome canonicalGateContext witnessCred = ⟨21, 12345, 7⟩ :=
  ⟨by decide, witness_1913.1, collusion_channel_NEGATIVE.2.2.1⟩

#print axioms CrossInstitutionPrivacy.issuerVerifierCollusionModel1916_canonical_check_PARTIAL
#print axioms CrossInstitutionPrivacy.collusion_channel_NEGATIVE
#print axioms CrossInstitutionPrivacy.witness_1916

end CrossInstitutionPrivacy
