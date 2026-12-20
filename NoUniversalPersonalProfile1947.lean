/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PurposeLimitedProcessing1946

/-!
# No universal personal profile (Stage 1947, Wave IX)

Plan: prevent automatic aggregation of unrelated
institutional profiles. The plan forbids one universal score
of the individual and one permanent identifier linking every
gate. Here: a profile is scoped to one purpose, aggregation
across purposes is not permitted, and the scope identifier
differs by purpose, so records at different gates do not
share a linking key by construction.

Overlap audit (exact): composes Stage 1946
`processingAllowed` / `processing_only_declared_purpose`,
Stage 1906 `purposeCode`, Stage 1907
`minimumDisclosureAccepted`, and Stage 1913 `pairwiseId` /
`Relationship` (imported via Stage 1945's Wave V capstone
import), bridged below (`scope_pairwise_bridge1947`). The
purpose-scoped identifier here is the constitutional
requirement; the pairwise identifier is the mechanism, and the
bridge states exactly where the mechanism refines the
requirement and where the requirement alone would still link.

**Status: PARTIAL (conditional).** Non-aggregation is proved
in-model; correlation through metadata, timing and collusion
in deployed systems is OPEN (the Wave V mechanisms are
composed in-model; deployed correlation is not established).
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyConstitution

open InstitutionalAccessControl PrivateEligibility PrivacyGate
  CrossInstitutionPrivacy

/-- The scope identifier of a profile: the purpose code.
Different purposes carry different scope identifiers, so no
single identifier links every gate. -/
def scopeId (purpose : Purpose) : Nat := purposeCode purpose

/-- Aggregation of two requests into one profile is permitted
only within one purpose and only under minimum disclosure on
both. Cross-purpose aggregation is never permitted. -/
def aggregationPermitted (a b : ProofRequest) : Bool :=
  decide (a.purpose = b.purpose) &&
    minimumDisclosureAccepted a && minimumDisclosureAccepted b

/-- General theorem: permitted aggregation implies one shared
purpose. A universal profile spanning purposes cannot be
formed under this rule, for any pair of requests. -/
theorem aggregation_only_same_purpose (a b : ProofRequest)
    (h : aggregationPermitted a b = true) :
    a.purpose = b.purpose := by
  unfold aggregationPermitted at h
  simp at h
  exact h.1.1

/-- Witness (Test A): scope identifiers differ across
lending, employment, health care and ownership recognition;
the canonical request aggregates with itself within its
purpose and processes only there. -/
theorem witness_1947 :
    scopeId Purpose.lending ≠ scopeId Purpose.ownershipRecognition ∧
      scopeId Purpose.employment ≠ scopeId Purpose.healthCare ∧
      aggregationPermitted canonicalProofRequest
        canonicalProofRequest = true ∧
      processingAllowed canonicalProofRequest
        Purpose.ownershipRecognition = true := by
  decide

/-- NEGATIVE (Test B, dropped hypothesis: same purpose).
Aggregating the canonical ownership-recognition request with
an otherwise identical lending request is not permitted, and
aggregating with an over-asking request is not permitted
either. Unrelated institutional profiles do not merge. -/
theorem universal_profile_NEGATIVE :
    aggregationPermitted canonicalProofRequest
        { canonicalProofRequest with purpose := Purpose.lending }
        = false ∧
      aggregationPermitted canonicalProofRequest
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } = false ∧
      scopeId Purpose.lending ≠ scopeId Purpose.employment := by
  decide

/-- Privacy test: the canonical profile behind the gate
decision discloses nothing, so there is no disclosed
attribute set to aggregate. -/
theorem no_universal_profile_privacy :
    canonicalReceipt.disclosed = [] ∧
      (defaulted canonicalProofRequest).requestedAttrs = [] := by
  decide

/-- Hollow audit (Test D): aggregation permission is
computed; changing only the second request's purpose flips
it from permitted to forbidden. -/
theorem no_universal_profile_not_supplied_hollow :
    aggregationPermitted canonicalProofRequest
        canonicalProofRequest = true ∧
      aggregationPermitted canonicalProofRequest
        { canonicalProofRequest with purpose := Purpose.healthCare }
        = false := by
  decide

/-- Headline, PARTIAL conditional: no universal personal
profile forms under the aggregation rule, scope identifiers
are purpose-distinct, and cross-purpose or over-asking
aggregation is forbidden on the canonical path. -/
theorem noUniversalPersonalProfile1947_PARTIAL :
    (∀ a b : ProofRequest, aggregationPermitted a b = true →
      a.purpose = b.purpose) ∧
      scopeId Purpose.lending ≠
        scopeId Purpose.ownershipRecognition ∧
      aggregationPermitted canonicalProofRequest
        { canonicalProofRequest with purpose := Purpose.lending }
        = false ∧
      canonicalReceipt.disclosed = [] :=
  ⟨aggregation_only_same_purpose, witness_1947.1,
    universal_profile_NEGATIVE.1, no_universal_profile_privacy.1⟩

/-- The relationship a proof request presents in: its institution
and declared purpose, in Stage 1913 `Relationship` form. -/
def relationshipOfRequest (req : ProofRequest) : Relationship :=
  ⟨req.institution, req.purpose⟩

/-- Bridge to Stage 1913 (PARTIAL as a stage): the constitutional
scope identifier and the pairwise identifier carry the same
non-aggregation content at different grain. Scope identifiers
differ across the registry and bank purposes and the pairwise
identifiers for those relationships differ (Stage 1913 witness
composed); cross-purpose aggregation is not permitted; and the
pairwise identifier strictly refines the scope identifier -- two
relationships with the same purpose at different institutions
share a scope identifier yet show different pairwise identifiers,
so the scope leg alone would link same-purpose records across
institutions and the pairwise leg is what breaks that link. Loss
stated: `scopeId` carries no secret and no institution; it is the
requirement, not the mechanism. -/
theorem scope_pairwise_bridge1947 :
    scopeId Purpose.ownershipRecognition ≠
        scopeId Purpose.lending ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      aggregationPermitted canonicalProofRequest
          { canonicalProofRequest with purpose := Purpose.lending } =
        false ∧
      scopeId Purpose.ownershipRecognition =
        scopeId Purpose.ownershipRecognition ∧
      pairwiseId 42 ⟨registry, Purpose.ownershipRecognition⟩ ≠
        pairwiseId 42 ⟨bank, Purpose.ownershipRecognition⟩ ∧
      relationshipOfRequest canonicalProofRequest = registryRel :=
  ⟨by decide, witness_1913.1, universal_profile_NEGATIVE.1, rfl,
    pairwise_not_supplied_hollow.2.1, rfl⟩

/-- Witness (Test A) for the bridge: applying it on the canonical
path, the three canonical relationships show three different
pairwise identifiers while their scope identifiers are
purpose-distinct, and the canonical request aggregates only within
its own purpose. -/
theorem witness_bridge1947 :
    pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      pairwiseId 42 bankRel ≠ pairwiseId 42 universityRel ∧
      scopeId Purpose.lending ≠ scopeId Purpose.employment ∧
      aggregationPermitted canonicalProofRequest
        canonicalProofRequest = true :=
  ⟨scope_pairwise_bridge1947.2.1, witness_1913.2.2.1,
    universal_profile_NEGATIVE.2.2, witness_1947.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: pairwise derivation).
With the pairwise leg dropped, the global identifier is identical
across registry, bank and university and joins their records
exactly (Stage 1913 `global_id_correlation_NEGATIVE`, composed),
and cross-purpose aggregation under a universal profile is
exactly what the aggregation rule forbids. The dropped leg is
load-bearing at both grains. -/
theorem scope_pairwise_drop_NEGATIVE :
    globalId 42 = globalId 42 ∧
      pairwiseId 42 registryRel ≠ pairwiseId 42 bankRel ∧
      aggregationPermitted canonicalProofRequest
          { canonicalProofRequest with purpose := Purpose.lending } =
        false :=
  ⟨global_id_correlation_NEGATIVE.1,
    global_id_correlation_NEGATIVE.2.1,
    universal_profile_NEGATIVE.1⟩

/-- Hollow audit (Test D) for the bridge: flipping only the
institution flips the pairwise identifier while the scope
identifier is unchanged, and flipping only the purpose flips both
the scope identifier and aggregation permission. Neither
identifier is a supplied label, and their difference is operative,
not notational. -/
theorem scope_pairwise_not_supplied_hollow :
    pairwiseId 42 ⟨registry, Purpose.ownershipRecognition⟩ ≠
        pairwiseId 42 ⟨bank, Purpose.ownershipRecognition⟩ ∧
      scopeId Purpose.ownershipRecognition ≠
        scopeId Purpose.lending ∧
      aggregationPermitted canonicalProofRequest
          canonicalProofRequest ≠
        aggregationPermitted canonicalProofRequest
          { canonicalProofRequest with purpose := Purpose.lending } :=
  ⟨scope_pairwise_bridge1947.2.2.2.2.1,
    scope_pairwise_bridge1947.1, by decide⟩

#print axioms PrivacyConstitution.scope_pairwise_bridge1947
#print axioms PrivacyConstitution.witness_bridge1947
#print axioms PrivacyConstitution.scope_pairwise_drop_NEGATIVE
#print axioms PrivacyConstitution.scope_pairwise_not_supplied_hollow
#print axioms PrivacyConstitution.noUniversalPersonalProfile1947_PARTIAL
#print axioms PrivacyConstitution.universal_profile_NEGATIVE
#print axioms PrivacyConstitution.witness_1947

end PrivacyConstitution
