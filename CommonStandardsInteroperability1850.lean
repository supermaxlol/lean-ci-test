/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import LegitimateRuleAmendment1849

/-!
# Common standards and interoperability (Stage 1850)

Plan objective (Phase E): prove compatibility conditions across
institutions using shared standards. A common standard here fixes the
shared layer -- governing rule version and verification requirement --
while mandates stay distinct: the registry recognition gate and the
bank financing gate adopt the same standard, read the same evidence
record with the same provenance, and still reach different outcomes
(approved recognition, conditional financing, Stage 1828).
Interoperability is compatibility of the shared layer, not identity
of decisions and not a universal classification (Stage 1823).

Compatibility fails in the NEGATIVE when the shared layer is not in
fact shared: under version 2 the same evidence is inadmissible at
the recognition gate, so a bank decision and a registry decision no
longer rest on a common evidentiary basis although both traces are
individually complete.

Salvage (audited, 0 keep as-is): bridge/translation leg of the
superseded cross-domain draft, rebuilt as shared-standard adoption;
a bridge grant between domains is not a common standard and is not
kept.

Composition (exact): Stage 1828 `modular_composition_canonical` /
`composeDecisions`, Stage 1815 `admissibility_rule_dependent`,
Stage 1847 `canonical_independent_verification`, Stage 1848 archive.

**Status: PARTIAL.** One standard, two gates, in-model; standard
setting authority and semantic equivalence across real institutions
are supplied/open. Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- A common standard: the shared rule version and whether verified
evidence is required. Scope and mandate are deliberately not in the
standard -- they remain institution-specific. -/
structure CommonStandard where
  version : RuleVersion
  requireVerified : Bool
  deriving DecidableEq, Repr

/-- A gate adopts a standard when its rulebook carries the standard's
version and verification requirement. -/
def AdoptsStandard (spec : GateSpec) (std : CommonStandard) : Prop :=
  spec.rulebook.version = std.version ∧
    spec.rulebook.requireVerified = std.requireVerified

/-- Two gates are interoperable under a standard: distinct
institutions, both adopting it. -/
def InteroperableUnder (std : CommonStandard)
    (spec₁ spec₂ : GateSpec) : Prop :=
  spec₁.institution ≠ spec₂.institution ∧
    AdoptsStandard spec₁ std ∧ AdoptsStandard spec₂ std

/-- Canonical common standard: version 1, verification required. -/
def standardV1 : CommonStandard := ⟨ruleV1, true⟩

/-- Headline (PARTIAL as a stage, proved in-model): recognition and
financing gates are interoperable under the canonical standard, the
same independently verified evidence is admissible at the registry,
and the composed outcomes remain mandate-distinct -- approved
recognition, conditional financing -- so interoperability does not
collapse the five outcomes or the two decisions into one. -/
theorem canonical_interoperability :
    InteroperableUnder standardV1 recognitionGateSpec financingGateSpec ∧
      IndependentVerification canonicalGovernance canonicalMatrix
        canonicalEvidence ∧
      Admissible canonicalEvidence recognitionGateSpec.rulebook 10 ∧
      (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).1.outcome = GateOutcome.approved ∧
      (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).2.outcome = GateOutcome.conditional ∧
      GateOutcome.approved ≠ GateOutcome.conditional := by
  refine ⟨⟨by decide, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    canonical_independent_verification.1,
    admissibility_rule_dependent.1,
    modular_composition_canonical.1, modular_composition_canonical.2.1,
    by decide⟩

/-- Interoperability is symmetric in the two gates, generally. -/
theorem interoperable_symm (std : CommonStandard)
    (spec₁ spec₂ : GateSpec)
    (h : InteroperableUnder std spec₁ spec₂) :
    InteroperableUnder std spec₂ spec₁ :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

/-- Witness: both composed traces are complete under the shared
standard and name the same rule version, while bank and employer
classifications of the same farmer still differ (Stage 1823) --
shared standards, separate mandates. -/
theorem witness_1850 :
    InteroperableUnder standardV1 recognitionGateSpec financingGateSpec ∧
      TraceComplete recognitionGateSpec
        (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).1 ∧
      TraceComplete financingGateSpec
        (composeDecisions recognitionGateSpec financingGateSpec herdClaim
          canonicalEvidence [] [] 10).2 ∧
      bankClassifier.classify farmerData = Classification.ineligible ∧
      employerClassifier.classify farmerData = Classification.eligible :=
  ⟨canonical_interoperability.1, modular_composition_canonical.2.2.2.2.2.2.2.1,
    modular_composition_canonical.2.2.2.2.2.2.2.2.1,
    modular_composition_canonical.2.2.2.2.1,
    modular_composition_canonical.2.2.2.2.2.1⟩

/-- NEGATIVE (dropped hypothesis: shared version). The version-2
recognition gate does not adopt the version-1 standard, and the
canonical evidence is inadmissible under its rulebook at the same
decision time: without the shared layer the two institutions no
longer decide on a common evidentiary basis, even though each trace
remains complete. A standard adopted by only one side is not
interoperability. -/
theorem unshared_standard_NEGATIVE :
    ¬ AdoptsStandard recognitionGateSpecV2 standardV1 ∧
      ¬ InteroperableUnder standardV1 recognitionGateSpecV2
          financingGateSpec ∧
      ¬ Admissible canonicalEvidence recognitionGateSpecV2.rulebook 10 ∧
      TraceComplete recognitionGateSpecV2
        (evaluate recognitionGateSpecV2 herdClaim canonicalEvidence [] 10) := by
  refine ⟨?_, ?_, admissibility_rule_dependent.2.1,
    (evaluate_trace_complete recognitionGateSpecV2 herdClaim
      canonicalEvidence [] 10).1⟩
  · intro h
    exact absurd h.1 (by decide)
  · intro h
    exact absurd h.2.1.1 (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonical_interoperability
#print axioms InstitutionalAccessControl.interoperable_symm
#print axioms InstitutionalAccessControl.witness_1850
#print axioms InstitutionalAccessControl.unshared_standard_NEGATIVE
