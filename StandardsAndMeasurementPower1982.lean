/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import VerificationAndCredentialPower1981
import CredentialSchemaVersioning1882

/-!
# Standards and measurement power (Stage 1982, Wave III)

Plan: control over standards, benchmarks, metrics and measurement
rules. Changing only the standard — threshold version, schema
unit — flips classification and acceptance on identical data
(Stages 1825/1882 composed, not redefined). Whoever sets the
measurement rule therefore holds power over every downstream
gate that consumes the measurement, subject to the operative-gate
condition of Stage 1980. An unknown standard version yields
`review`, never a default threshold: absence of a standard is
itself a governed state, not silent permission.

Overlap audit (exact): reuses Stage 1825 `ThresholdCriteria` /
`thresholdClassify` / `classifyVersioned` / `threshold_mono` /
`versioned_classification_differs` / `version_drop_NEGATIVE`,
Stage 1882 `SchemaAccepts` / `canonicalSchema` /
`wrongUnitSchema` / `unit_leg_drop_NEGATIVE`. No second threshold
or schema type is defined.

**Status: PARTIAL (conditional).** Standard-dependence proved
in-model; who may adopt a standard, transition legitimacy and
Goodhart effects on measured behaviour are OPEN (ROIE §10.2).
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace EpistemicPower

open InstitutionalAccessControl

/-- Headline (PARTIAL as a stage, proved in-model): identical
farmer data is eligible under version-1 criteria, ineligible
under version-2, and `review` under an unknown version; the
canonical claim is accepted under the canonical schema and
rejected under the wrong-unit schema. The standard, not the
measured object, moved. -/
theorem standardsAndMeasurementPower1982_PARTIAL :
    classifyVersioned ruleV1 farmerData =
        Classification.eligible ∧
      classifyVersioned ruleV2 farmerData =
        Classification.ineligible ∧
      classifyVersioned ⟨99⟩ farmerData = Classification.review ∧
      SchemaAccepts canonicalSchema canonicalVerifiableClaim ∧
      ¬ SchemaAccepts wrongUnitSchema canonicalVerifiableClaim :=
  ⟨versioned_classification_differs.1,
    versioned_classification_differs.2.1,
    versioned_classification_differs.2.2.2.1,
    credentialSchemaVersioning1882_PARTIAL.1,
    credentialSchemaVersioning1882_PARTIAL.2.2.2.2⟩

/-- General leg: raising a threshold can only remove eligibility
(Stage 1825 monotonicity, restated as the standards-power
direction: the standard-setter's tightening is one-way). -/
theorem standard_tightening_removes_eligibility
    {c₁ c₂ : ThresholdCriteria} {value : Nat}
    (h : c₁.threshold ≤ c₂.threshold)
    (helig : thresholdClassify c₂ value =
      Classification.eligible) :
    thresholdClassify c₁ value = Classification.eligible :=
  threshold_mono h helig

/-- Witness (Test A): grandfathering (Stage 1825) is a transition
standard that preserves version-1 eligibility into version 2 —
standard-setters also control whether rule changes are
retroactive. -/
theorem witness_1982 :
    grandfatheredClassify ⟨ruleV1, 5⟩ ⟨ruleV2, 10⟩
        farmerData.qualification = Classification.eligible ∧
      classifyVersioned ruleV2 farmerData =
        Classification.ineligible :=
  witness_1825

/-- NEGATIVE (Test B, dropped hypotheses: version discipline and
unit leg). Unversioned classification cannot represent both
version outcomes (Stage 1825), and dropping the unit leg lets
the wrong-unit schema accept twelve head as twelve years
(Stage 1882): measurement rules are load-bearing, not labels. -/
theorem standard_discipline_drop_NEGATIVE :
    (¬ ∃ unversioned : ActorData → Classification,
        unversioned farmerData = Classification.eligible ∧
          unversioned farmerData = Classification.ineligible) ∧
      PredicateOnlyAccepts wrongUnitSchema
        canonicalVerifiableClaim ∧
      ¬ SchemaAccepts wrongUnitSchema canonicalVerifiableClaim :=
  ⟨version_drop_NEGATIVE.2.2, unit_leg_drop_NEGATIVE.1,
    unit_leg_drop_NEGATIVE.2.1⟩

/-- Hollow audit (Test D): one claim, three schemas, three
outcomes (Stage 1882 composed); acceptance is a relation between
claim and standard, not a field of either. -/
theorem measurement_not_a_field_hollow :
    SchemaAccepts canonicalSchema canonicalVerifiableClaim ∧
      ¬ SchemaAccepts wrongUnitSchema canonicalVerifiableClaim ∧
      wrongUnitSchema.version = canonicalSchema.version :=
  ⟨schema_acceptance_not_a_field_hollow.1,
    schema_acceptance_not_a_field_hollow.2.1,
    schema_acceptance_not_a_field_hollow.2.2.1⟩

end EpistemicPower

#print axioms EpistemicPower.standardsAndMeasurementPower1982_PARTIAL
#print axioms EpistemicPower.witness_1982
#print axioms EpistemicPower.standard_discipline_drop_NEGATIVE
#print axioms EpistemicPower.measurement_not_a_field_hollow
