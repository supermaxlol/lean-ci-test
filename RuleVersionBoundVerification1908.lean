/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MinimumDisclosurePolicy1907
import ImmutableRuleVersion1848

/-!
# Rule-version-bound verification (Stage 1908, Wave IV)

Plan: verify against the exact applicable rule version. The
request's rule version, the presentation context's rule version
and the gate rulebook's version must be one and the same
number. A proof that is valid under another version, including
the Wave III witness context at version 3, does not silently
satisfy the recognition gate at version 1: exact-version
checking rejects it, and Stage 1909 pends the application for
re-proof under the applicable version rather than denying the
applicant for the institution's stale request. Grandfathering,
where adopted, is an explicit transition policy (Stage 1825),
never a silent version substitution; archived rulebooks stay
resolvable append-only (Stage 1848).

Overlap audit (exact): composes Stage 1906
`canonicalGateContext`, Stage 1904 `witness_1904` (valid proof
at version 3), Stage 1848 `canonical_archive_preservation` /
`DecisionProvenanceResolves`, Stage 1825
`versioned_classification_differs` / `classifyVersioned`, and
Stage 1815 `rulebookV1` / `rulebookV2`. 1825 classifies under
versions and 1848 archives them; neither binds a proof
presentation to the gate's exact version. This stage does.
No superseded index draft kept.

**Status: PARTIAL (conditional).** Version equality is exact
in-model; which version is legitimately applicable, and
transition policy adoption, are governance questions (Phase
E/J). Counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL unchanged.
-/

namespace PrivacyGate

open InstitutionalAccessControl PrivateEligibility

/-- Exact-version check: request version, context version and
gate rulebook version are all the same number. No ordering,
no grandfathering, no default version. -/
def exactVersionCheck (spec : GateSpec) (req : ProofRequest)
    (ctx : PrivateEligibility.ProofContext) : Bool :=
  decide (req.ruleVersion = spec.rulebook.version.version) &&
    decide (ctx.ruleVersion = req.ruleVersion)

/-- Witness (Test A): the canonical request and context verify
at the recognition gate's exact version 1, and that gate's
decision provenance still resolves in the append-only archive
after version 2 is adopted (Stage 1848). -/
theorem witness_1908 :
    exactVersionCheck recognitionGateSpec canonicalProofRequest
        canonicalGateContext = true ∧
      DecisionProvenanceResolves archiveV2
        (evaluate recognitionGateSpec herdClaim canonicalEvidence
          [] 10) ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence
        [] 10).ruleVersion = ruleV1 :=
  ⟨by decide, canonical_archive_preservation.2.2.1,
    canonical_archive_preservation.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: exact version). The
Wave III proof is genuinely valid in its version-3 context
(Stage 1904), yet exact-version checking at the version-1
recognition gate rejects that context; a version-2 request and
a version-2 context are likewise rejected. A proof for an old
policy does not silently satisfy the applicable policy, and
classification itself differs by version (Stage 1825). -/
theorem rule_version_mismatch_NEGATIVE :
    privateEligibilityAccepted witnessIssuerEntry witnessCred
        witnessContext witnessSnapshot 10 witnessPossession
        witnessSigTag witnessBound = true ∧
      exactVersionCheck recognitionGateSpec canonicalProofRequest
          witnessContext = false ∧
      exactVersionCheck recognitionGateSpec
          { canonicalProofRequest with ruleVersion := 2 }
          canonicalGateContext = false ∧
      exactVersionCheck recognitionGateSpec canonicalProofRequest
          { canonicalGateContext with ruleVersion := 2 }
        = false ∧
      classifyVersioned ruleV1 farmerData
          = Classification.eligible ∧
      classifyVersioned ruleV2 farmerData
          = Classification.ineligible :=
  ⟨witness_1904.1, by decide, by decide, by decide,
    versioned_classification_differs.1,
    versioned_classification_differs.2.1⟩

/-- Privacy test: exact-version checking inspects versions only.
Credentials aged 20 and 35 are both accepted in the canonical
version-1 context with the identical verifier view and empty
disclosure, so the version leg determines no private value. -/
theorem rule_version_privacy_not_determining :
    exactVersionCheck recognitionGateSpec canonicalProofRequest
        canonicalGateContext = true ∧
      eligibilityView witnessCred canonicalGateContext
          witnessSnapshot
        = eligibilityView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.govId, 111999),
                (Attr.address, 222555),
                (Attr.birthDate, 19900101)] }
            canonicalGateContext witnessSnapshot ∧
      (eligibilityView witnessCred canonicalGateContext
        witnessSnapshot).disclosed = [] := by
  decide

/-- Hollow audit (Test D): the check is computed from the three
version numbers, not supplied; changing only the context
version flips it while the proof object is untouched. -/
theorem rule_version_not_supplied_hollow :
    exactVersionCheck recognitionGateSpec canonicalProofRequest
        canonicalGateContext = true ∧
      exactVersionCheck recognitionGateSpec canonicalProofRequest
          { canonicalGateContext with ruleVersion := 99 }
        = false ∧
      verifyBound canonicalGateContext witnessCred.id
          canonicalBound = true := by
  decide

/-- Headline, PARTIAL conditional: verification is bound to the
exact applicable rule version across request, context and gate
rulebook, archived provenance resolves, and a valid proof
under another version is rejected by this leg. -/
theorem ruleVersionBoundVerification1908_PARTIAL :
    exactVersionCheck recognitionGateSpec canonicalProofRequest
        canonicalGateContext = true ∧
      exactVersionCheck recognitionGateSpec canonicalProofRequest
          witnessContext = false ∧
      DecisionProvenanceResolves archiveV2
        (evaluate recognitionGateSpec herdClaim canonicalEvidence
          [] 10) :=
  ⟨witness_1908.1, rule_version_mismatch_NEGATIVE.2.1,
    witness_1908.2.1⟩

#print axioms PrivacyGate.ruleVersionBoundVerification1908_PARTIAL
#print axioms PrivacyGate.rule_version_mismatch_NEGATIVE
#print axioms PrivacyGate.witness_1908

end PrivacyGate
