/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PairwisePseudonymousIdentifiers1913
import CryptographicAssumptionRegistry1896

/-!
# Presentation domain separation (Stage 1914, Wave V)

Plan: prevent accidental cross-purpose proof reuse. A presentation
domain names verifier, institution, purpose and exact rule version;
the presentation context is derived from the domain, so a proof
sealed for the registry's ownership-recognition domain does not
verify in the bank's lending domain, under another rule version, or
to another verifier, even with the identical payload.

Overlap audit (exact): composes Stage 1902 `bindProof` /
`verifyBound` / `ProofContext`, Stage 1906 `contextOfRequest` /
`PurposeBound` / `canonicalGateContext` / `canonicalBound`, Stage
1905 `canonicalProofRequest`, Stage 1913 `pairwiseId`. Stage 1902
binds a context but has no domain object spanning institution and
purpose; Stage 1895 (Wave II) domain separation for proof composition
is a different layer, bridged to this domain type below
(`domainContext1895`, `presentation_domain_1895_bridge1914`), not
identified with it: the 1895 context names an institution, a purpose,
a rule version, a nonce and a domain tag, while the presentation
domain names a numeric verifier, an institution, a purpose and a
numeric rule version, and the nonce is supplied per presentation.
Loss in the bridge: the numeric verifier identity and the
presentation payload are not carried into the 1895 context, and the
1895 domain tag is supplied (1914), not derived from the domain.

**Status: PARTIAL (conditional crypto).** Counts 0/2/10 unchanged.
Merged to main; not a tagged release.
-/

namespace CrossInstitutionPrivacy

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- A presentation domain: who verifies, for which institution, for
which declared purpose, under which exact rule version. -/
structure PresentationDomain where
  verifier : Nat
  institution : Institution
  purpose : Purpose
  ruleVersion : Nat
  deriving DecidableEq, Repr

/-- The proof context a domain and a fresh nonce determine. -/
def contextOfDomain (dom : PresentationDomain) (nonce : Nat) :
    PrivateEligibility.ProofContext where
  verifier := dom.verifier
  purpose := purposeCode dom.purpose
  ruleVersion := dom.ruleVersion
  nonce := nonce

/-- Verification is relative to one domain and nonce; there is no
domain-free acceptance. -/
def verifyInDomain (dom : PresentationDomain) (nonce payload : Nat)
    (proof : BoundProof) : Bool :=
  verifyBound (contextOfDomain dom nonce) payload proof

/-- Canonical domain: verifier 21 for the registry, ownership
recognition, rule version 1. Its context at nonce 12345 is exactly
the Wave IV canonical gate context. -/
def registryDomain : PresentationDomain :=
  ⟨21, registry, Purpose.ownershipRecognition, 1⟩

def bankDomain : PresentationDomain := ⟨22, bank, Purpose.lending, 1⟩

/-- Witness (Test A): the canonical domain reproduces the Wave IV
context, the canonical sealed proof verifies in its domain, the
context is purpose-bound to the canonical request, and the pairwise
identifier for the registry relationship differs from the bank's. -/
theorem witness_1914 :
    contextOfDomain registryDomain 12345 = canonicalGateContext ∧
      verifyInDomain registryDomain 12345 witnessCred.id
          canonicalBound = true ∧
      PurposeBound canonicalProofRequest
          (contextOfDomain registryDomain 12345) ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel := by
  refine ⟨rfl, by decide, ⟨rfl, rfl, rfl⟩, witness_1913.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: same domain). The identical
proof is rejected in the bank lending domain, under rule version 2,
to a different verifier, and against a fresh nonce. Cross-purpose
reuse fails on every domain field. -/
theorem cross_domain_reuse_NEGATIVE :
    verifyInDomain bankDomain 12345 witnessCred.id
        canonicalBound = false ∧
      verifyInDomain { registryDomain with ruleVersion := 2 } 12345
          witnessCred.id canonicalBound = false ∧
      verifyInDomain { registryDomain with verifier := 99 } 12345
          witnessCred.id canonicalBound = false ∧
      verifyInDomain registryDomain 54321 witnessCred.id
          canonicalBound = false := by
  decide

/-- Privacy test: domain separation exposes no private value; the
age-20 and age-35 credentials produce the identical verifier view
with empty disclosure in the canonical domain context. -/
theorem domain_privacy_not_determining :
    eligibilityView witnessCred canonicalGateContext witnessSnapshot
        = eligibilityView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.income, 1),
                (Attr.govId, 111999), (Attr.address, 222555),
                (Attr.birthDate, 19900101)] }
            canonicalGateContext witnessSnapshot ∧
      canonicalReceipt.disclosed = [] ∧
      lookupAttr witnessCred.attrs Attr.govId ≠ 111999 := by
  decide

/-- Hollow audit (Test D): acceptance is computed from the domain;
flipping only the purpose flips verification of the same proof. -/
theorem domain_not_supplied_hollow :
    verifyInDomain registryDomain 12345 witnessCred.id
        canonicalBound = true ∧
      verifyInDomain
          { registryDomain with purpose := Purpose.healthCare } 12345
          witnessCred.id canonicalBound = false ∧
      purposeCode Purpose.ownershipRecognition
        ≠ purposeCode Purpose.lending := by
  decide

/-- Headline, PARTIAL conditional: presentations verify only inside
their own domain; cross-purpose, cross-version and cross-verifier
reuse are each rejected on the canonical path. -/
theorem presentationDomainSeparation1914_canonical_check_PARTIAL :
    verifyInDomain registryDomain 12345 witnessCred.id
        canonicalBound = true ∧
      verifyInDomain bankDomain 12345 witnessCred.id
        canonicalBound = false ∧
      PurposeBound canonicalProofRequest
          (contextOfDomain registryDomain 12345) ∧
      canonicalReceipt.disclosed = [] :=
  ⟨witness_1914.2.1, cross_domain_reuse_NEGATIVE.1, witness_1914.2.2.1,
    domain_privacy_not_determining.2.1⟩

/-- Bridge to Stage 1895: the proof-composition context a
presentation domain and a supplied nonce determine. The institution,
purpose and rule version are carried across; the domain tag is
supplied as 1914 and the numeric verifier identity is not carried
(the stated loss; the two context types are not identified). -/
def domainContext1895 (dom : PresentationDomain) (nonce : Nat) :
    InstitutionalAccessControl.ProofContext where
  verifier := dom.institution
  purpose := dom.purpose
  ruleVersion := ⟨dom.ruleVersion⟩
  nonce := nonce
  domainTag := 1914

/-- Bridge headline (PARTIAL as a stage): the same separation holds
at both layers on the canonical path. The sealed presentation
verifies in the registry domain and not in the bank domain (Stage
1902 layer, composed), and a proof tagged with the bridged registry
context verifies in that context and is rejected in the bridged bank
context (Stage 1895 `proofComposition1895_PARTIAL`, composed); the
bridged contexts themselves differ. -/
theorem presentation_domain_1895_bridge1914 :
    verifyInDomain registryDomain 12345 witnessCred.id
        canonicalBound = true ∧
      verifyInDomain bankDomain 12345 witnessCred.id
        canonicalBound = false ∧
      verifyInContext witnessRevealingSystem
          (domainContext1895 registryDomain 12345) canonicalStatement
          ⟨domainContext1895 registryDomain 12345, canonicalWitness⟩ =
        true ∧
      verifyInContext witnessRevealingSystem
          (domainContext1895 bankDomain 12345) canonicalStatement
          ⟨domainContext1895 registryDomain 12345, canonicalWitness⟩ =
        false ∧
      domainContext1895 registryDomain 12345 ≠
        domainContext1895 bankDomain 12345 := by
  refine ⟨witness_1914.2.1, cross_domain_reuse_NEGATIVE.1, ?_, ?_,
    by decide⟩
  · exact ((proofComposition1895_PARTIAL witnessRevealingSystem
      canonicalStatement
      ⟨domainContext1895 registryDomain 12345,
        canonicalWitness⟩).1).trans (by decide)
  · exact (proofComposition1895_PARTIAL witnessRevealingSystem
      canonicalStatement
      ⟨domainContext1895 registryDomain 12345,
        canonicalWitness⟩).2 _ (by decide)

/-- Witness (Test A) for the bridge: applying it on the canonical
domain, the bridged context carries the registry institution, the
ownership-recognition purpose and rule version one, and the tagged
canonical proof verifies there. -/
theorem witness_bridge1914 :
    (domainContext1895 registryDomain 12345).verifier = registry ∧
      (domainContext1895 registryDomain 12345).purpose =
        Purpose.ownershipRecognition ∧
      (domainContext1895 registryDomain 12345).ruleVersion = ruleV1 ∧
      verifyInContext witnessRevealingSystem
          (domainContext1895 registryDomain 12345) canonicalStatement
          ⟨domainContext1895 registryDomain 12345, canonicalWitness⟩ =
        true :=
  ⟨rfl, rfl, rfl, presentation_domain_1895_bridge1914.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: the context tag). Without
tagging, the same proof object verifies for the canonical statement
whatever context the verifier intended (Stage 1895
`domain_separation_drop_NEGATIVE`, composed), while tagged
verification in the bridged bank context and presentation
verification in the bank domain both reject. The tag leg is
load-bearing at both layers. -/
theorem domain_bridge_tag_drop_NEGATIVE :
    witnessRevealingSystem.verify canonicalStatement
        canonicalWitness = true ∧
      verifyInContext witnessRevealingSystem
          (domainContext1895 bankDomain 12345) canonicalStatement
          ⟨domainContext1895 registryDomain 12345, canonicalWitness⟩ =
        false ∧
      verifyInDomain bankDomain 12345 witnessCred.id
        canonicalBound = false :=
  ⟨domain_separation_drop_NEGATIVE.1,
    presentation_domain_1895_bridge1914.2.2.2.1,
    cross_domain_reuse_NEGATIVE.1⟩

/-- Hollow audit (Test D) for the bridge: flipping only the purpose
flips both layers -- the bridged context changes and tagged
verification rejects, and presentation verification in the
purpose-flipped domain rejects (Stage 1914 hollow leg composed).
Neither separation verdict is a supplied field. -/
theorem domain_bridge_not_supplied_hollow :
    domainContext1895 registryDomain 12345 ≠
        domainContext1895
          { registryDomain with purpose := Purpose.healthCare } 12345 ∧
      verifyInContext witnessRevealingSystem
          (domainContext1895
            { registryDomain with purpose := Purpose.healthCare } 12345)
          canonicalStatement
          ⟨domainContext1895 registryDomain 12345, canonicalWitness⟩ =
        false ∧
      verifyInDomain
          { registryDomain with purpose := Purpose.healthCare } 12345
          witnessCred.id canonicalBound = false := by
  refine ⟨by decide, ?_, domain_not_supplied_hollow.2.1⟩
  exact (proofComposition1895_PARTIAL witnessRevealingSystem
    canonicalStatement
    ⟨domainContext1895 registryDomain 12345, canonicalWitness⟩).2 _
    (by decide)

#print axioms CrossInstitutionPrivacy.presentation_domain_1895_bridge1914
#print axioms CrossInstitutionPrivacy.witness_bridge1914
#print axioms CrossInstitutionPrivacy.domain_bridge_tag_drop_NEGATIVE
#print axioms CrossInstitutionPrivacy.domain_bridge_not_supplied_hollow
#print axioms CrossInstitutionPrivacy.presentationDomainSeparation1914_canonical_check_PARTIAL
#print axioms CrossInstitutionPrivacy.cross_domain_reuse_NEGATIVE
#print axioms CrossInstitutionPrivacy.witness_1914

end CrossInstitutionPrivacy
