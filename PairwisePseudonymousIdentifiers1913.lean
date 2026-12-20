/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PrivacyPreservingGateCapstone1912

/-!
# Pairwise pseudonymous identifiers (Stage 1913, Wave V)

Plan (FULL_PLAN_1881_1960_RECOVERED.md, Wave V): support different
identifiers across different relationships, so privacy-preserving
credentials do not become a universal tracking infrastructure. The
identifier a holder shows is derived from the holder secret together
with the institution and the declared purpose (Stage 1824 `Purpose`,
Stage 1906 `purposeCode`); there is no global identifier field to
show. The same relationship is stable (that institution can recognise
its own returning holder), different relationships get different
identifiers, and the identifier does not determine the secret.

Overlap audit (exact): composes Stage 1912
`privacyPreservingGateCapstone1912_PARTIAL` (approved gate, receipt
disclosing nothing, independent appeal) and Stage 1909
`proofValidFor` / Stage 1897 `publicKeyOf` / `tagModulus`. No earlier
module defines a per-relationship identifier: Stage 1897
`Credential.holder` is one fixed holder number and Stage 1902
`ProofContext.verifier` names the verifier, neither derives an
identifier per relationship. The global-identifier counterexample
below is the plan's Theorem B exclusion made concrete.

**Status: PARTIAL (conditional crypto).** Tag arithmetic is an
abstract interface, not a PRF; unlinkability against a real adversary
with auxiliary data is OPEN. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace CrossInstitutionPrivacy

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- One holder-institution relationship: which institution, for which
declared purpose. -/
structure Relationship where
  institution : Institution
  purpose : Purpose
  deriving DecidableEq, Repr

/-- The pairwise identifier shown in one relationship, derived from
the holder secret, the institution and the purpose code. No field of
any presentation needs a global identifier. -/
def pairwiseId (secret : Nat) (rel : Relationship) : Nat :=
  (secret * 131 + rel.institution.id * 1009
    + purposeCode rel.purpose * 917) % tagModulus

/-- The rejected design: one global identifier, the same in every
relationship. Defined only as the NEGATIVE counterexample. -/
def globalId (secret : Nat) : Nat := publicKeyOf secret

/-- Canonical relationships on the common path: registry for
ownership recognition, bank for lending, a university for employment. -/
def registryRel : Relationship :=
  ⟨registry, Purpose.ownershipRecognition⟩

def bankRel : Relationship := ⟨bank, Purpose.lending⟩

def universityRel : Relationship := ⟨⟨3⟩, Purpose.employment⟩

/-- Witness (Test A): the canonical holder (secret 42) shows three
different identifiers to the three relationships, the registry
identifier is stable on return, and the underlying private proof and
gate decision of Waves III-IV succeed unchanged. -/
theorem witness_1913 :
    pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 universityRel ∧
      pairwiseId 42 bankRel ≠ pairwiseId 42 universityRel ∧
      pairwiseId 42 registryRel = pairwiseId 42 registryRel ∧
      proofValidFor witnessCred = true ∧
      canonicalGateOutcome = GateOutcome.approved ∧
      canonicalReceipt.disclosed = [] := by
  refine ⟨by decide, by decide, by decide, rfl, by decide,
    privacyPreservingGateCapstone1912_PARTIAL.1,
    privacyPreservingGateCapstone1912_PARTIAL.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: pairwise derivation). A
global identifier is identical across registry, bank and university,
so the three institutions can join their records on it exactly; and
even pairwise identifiers are linkable inside one relationship,
which is stated, not hidden. -/
theorem global_id_correlation_NEGATIVE :
    globalId 42 = globalId 42 ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 universityRel ∧
      pairwiseId 42 registryRel = pairwiseId 42 registryRel := by
  refine ⟨rfl, by decide, by decide, rfl⟩

/-- Privacy test: the pairwise identifier does not determine the
secret. A secret a modulus apart shows the identical identifier in
every canonical relationship. -/
theorem pairwise_privacy_not_determining :
    pairwiseId 42 registryRel = pairwiseId (42 + tagModulus) registryRel ∧
      pairwiseId 42 bankRel = pairwiseId (42 + tagModulus) bankRel ∧
      42 ≠ 42 + tagModulus := by
  decide

/-- Hollow audit (Test D): the identifier is computed from secret,
institution and purpose; flipping any one flips the identifier. -/
theorem pairwise_not_supplied_hollow :
    pairwiseId 42 registryRel ≠ pairwiseId 43 registryRel ∧
      pairwiseId 42 registryRel
        ≠ pairwiseId 42 ⟨bank, Purpose.ownershipRecognition⟩ ∧
      pairwiseId 42 registryRel
        ≠ pairwiseId 42 ⟨registry, Purpose.lending⟩ := by
  decide

/-- Headline, PARTIAL conditional: different relationships see
different identifiers, no global identifier is needed for the
approved, empty-disclosure gate path, and the global design is
exactly the correlation counterexample. -/
theorem pairwisePseudonymousIdentifiers1913_canonical_check_PARTIAL :
    pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      pairwiseId 42 bankRel ≠ pairwiseId 42 universityRel ∧
      proofValidFor witnessCred = true ∧
      canonicalReceipt.disclosed = [] ∧
      pairwiseId 42 registryRel
        = pairwiseId (42 + tagModulus) registryRel :=
  ⟨witness_1913.1, witness_1913.2.2.1, witness_1913.2.2.2.2.1,
    witness_1913.2.2.2.2.2.2, pairwise_privacy_not_determining.1⟩

#print axioms CrossInstitutionPrivacy.pairwisePseudonymousIdentifiers1913_canonical_check_PARTIAL
#print axioms CrossInstitutionPrivacy.global_id_correlation_NEGATIVE
#print axioms CrossInstitutionPrivacy.witness_1913

end CrossInstitutionPrivacy
