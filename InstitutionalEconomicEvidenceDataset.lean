/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EvidenceInterface
import OwnershipDistribution
import FinancingClaims

/-!
# Institutional economic evidence dataset (Stage 1409)

Roadmap 1367--1416, Milestone 19 (1407--1411), Stage 1409: reproducible data on
productive ownership, financing arrangements, institutional rules and outcomes. The
landed base already has the pieces separately: an evidence rule reads reports alone,
enough yes reports are accepted whatever happened, and too few false reports are
rejected (`EvidenceInterface.reads_only_reports`, `false_reports_settle`,
`few_liars_reject`, Stage 532); capital income is distributed exactly in proportion to
ownership, and total household wealth is labour income plus the whole profit when
ownership shares sum to one (`OwnershipDistribution.capital_income_share`,
`total_wealth`, Stage 250); and units issued at a stated value recover exactly the
amount raised, payment at net asset value pays out exactly the assets, and claims above
the assets cannot all be paid at par (`FinancingClaims.units_value`, `nav_total`,
`par_trilemma`). The neighbouring Milestone 19 stages state the rest of the empirical
programme in prose for this stage: the observable implications to be taken to data
(1407), identification and calibration (1408), matched comparison of financial
architectures (1410), and out-of-sample validation (1411). What no landed stage joins is
the dataset question stated before any data are consulted: given supplied counts of
eligible, included and excluded records, complete and incomplete records, missing
ownership, financing, institutional and outcome fields, duplicate and unique records,
validated and rejected records, records with and without provenance, source and
reproduced records, the previous included count with records added and removed, the
number of fields per record, the observed field cells, a target coverage and a
tolerance, which combinations of those counts a reproducible dataset description rules
in, which it rules out, and exactly where the boundaries lie -- coverage above the
eligible count, complete and incomplete counts above the included count, duplicates
counted again as unique records, and a reproduction short of the included records. This
stage builds that join.

The restricted layer is one stated dataset description, with no dataset in hand and none
claimed. Every number is a supplied count, a supplied target, or a supplied tolerance; a
dataset statement here is a conditional arithmetic statement of the form: if the counts
take these values and the stated accounting conditions hold, then the derived rate,
residual, or present-field count must take that value, and a departure is a residual of
exactly the stated size. Nothing is collected, sampled, cleaned, linked, or checked
against a source in this layer, and no count is asserted to describe any real collection
of records.

**Results.**

* `coverage_and_exclusion`: the inclusion residual is eligible records less included
  less excluded; it is zero exactly when eligible records are included plus excluded,
  and coverage is included over eligible, at most one exactly when included records do
  not exceed eligible ones at a positive eligible count.
* `completeness_accounting`: the completeness residual is included records less complete
  less incomplete; it is zero exactly when the included records split into complete and
  incomplete, and completeness is complete over included.
* `missing_field_composition`: the missing-field total is the sum of the missing
  ownership, financing, institutional and outcome counts; each category present count is
  included records less that category's missing count, and a smaller missing count gives
  a larger present count.
* `field_cell_accounting`: expected field cells are included records times fields per
  record; missing field cells are expected less observed, zero exactly when observed
  cells equal expected cells, and observed plus missing cells return expected cells.
* `duplicate_and_unique_records`: the uniqueness residual is included records less
  unique less duplicate; it is zero exactly when included records split into unique and
  duplicate, and the duplicate rate is duplicate over included.
* `validation_and_rejection`: the validation residual is included records less validated
  less rejected; it is zero exactly when included records split into validated and
  rejected, and the validation rate is validated over included.
* `provenance_accounting`: the provenance residual is included records less records with
  provenance less records without provenance; it is zero exactly when that split
  exhausts the included records, and the provenance rate is records with provenance over
  included.
* `reproduction_accounting`: the reproduction gap is included records less reproduced
  records; it is zero exactly when reproduction returns the included count, positive
  exactly when reproduction falls short, and the reproduction rate is reproduced over
  included.
* `version_change_accounting`: the version residual is included records less the
  previous included count less added records plus removed records; it is zero exactly
  when the included count is the previous count plus additions less removals.
* `rate_bounds_and_ordering`: coverage, completeness, validation, provenance and
  reproduction rates each lie between zero and one under the stated non-negative count
  and count-within-denominator conditions, and coverage reaches its target exactly when
  included records reach the target times eligible records at a positive eligible count.
* `target_coverage_and_tolerance`: the coverage residual is the coverage rate less the
  target coverage; it lies within tolerance exactly when it is between minus tolerance
  and tolerance, and outside exactly when it is below minus tolerance or above
  tolerance.
* `joint_dataset_conditions`: under zero inclusion, completeness, uniqueness,
  validation, provenance and version residuals, a zero reproduction gap, and a coverage
  residual within tolerance, eligible records split into included and excluded, included
  records split each stated way, reproduction returns the included count, and the
  coverage residual is within its band.
* `scale_and_units_dataset`: scaling included and eligible records by the same non-zero
  factor leaves coverage unchanged, and likewise for complete over included and
  reproduced over included; coverage times eligible records returns included records at
  a non-zero eligible count.
* `institutional_economic_evidence_dataset` (headline): under the stated accounting,
  reproduction and tolerance conditions, eligible records split into included and
  excluded, included records split into complete and incomplete, unique and duplicate,
  validated and rejected, and with and without provenance, the version change accounts
  for the included count, reproduction returns it, the coverage residual is within
  tolerance, and missing field cells are expected less observed cells.
* `coverage_above_eligible_NEGATIVE` (NEGATIVE): included records `220` against eligible
  records `200` give coverage `11 / 10`, above one, and an inclusion balance of `-20`
  before any exclusion. Coverage of an eligible set cannot exceed the whole eligible
  set.
* `complete_incomplete_above_included_NEGATIVE` (NEGATIVE): complete records `170` and
  incomplete records `30` sum to `200`, above included records `180`, leaving a
  completeness residual of `-20`. A split of the included records cannot exceed the
  included records.
* `duplicate_double_count_NEGATIVE` (NEGATIVE): unique records `170` and duplicate
  records `30` sum to `200`, above included records `180` by `20`. Counting duplicates
  again as further records inflates the count by exactly the excess.
* `reproduction_shortfall_NEGATIVE` (NEGATIVE): reproduced records `150` against
  included records `180` leave a reproduction gap of `30` and a reproduction rate of `5
  / 6`, below one. A reproduction short of the included count does not return the stated
  dataset.
* `cited_dataset_legs`: landed legs cited whole -- an evidence rule reading reports
  alone, enough yes reports accepted, and too few false reports rejected (Stage 532);
  capital income distributed in proportion to ownership and total wealth as labour
  income plus profit (Stage 250); units at a stated value recovering the amount raised,
  net-asset-value payment paying exactly the assets, and par claims above assets leaving
  a holder short (`FinancingClaims`).
* `witness_concrete`: eligible `200`, included `180`, excluded `20`, coverage `9 / 10`;
  complete `160`, incomplete `20`, completeness `8 / 9`; missing ownership `5`,
  financing `7`, institutional `3`, outcome `5`, missing-field total `20`; fields per
  record `4`, expected field cells `720`, observed `700`, missing field cells `20`;
  duplicate `10`, unique `170`; validated `165`, rejected `15`, validation rate `11 /
  12`; provenance `175`, without provenance `5`, provenance rate `35 / 36`; source
  `190`, reproduced `180`, reproduction gap `0`, rate `1`; previous included `170`,
  added `15`, removed `5`; target coverage `4 / 5`, tolerance `1 / 10`, coverage
  residual `1 / 10`; present counts ownership `175`, financing `173`, institutional
  `177`, outcome `175`.

**Supplied:** eligible, included and excluded record counts; complete and incomplete
counts; missing ownership, financing, institutional and outcome counts; duplicate and
unique counts; validated and rejected counts; counts with and without provenance; source
and reproduced counts; previous included, added and removed counts; fields per record;
observed field cells; target coverage; and tolerance. No dataset is supplied or claimed
in hand; these are the counts a dataset description would have to report, at whatever
values it reports them. **Derived:** inclusion, completeness, uniqueness, validation,
provenance and version residuals; coverage, completeness, duplicate, validation,
provenance and reproduction rates; the missing-field total and category present counts;
expected and missing field cells; the reproduction gap; the coverage residual and its
position against tolerance; and all four NEGATIVEs.

**Built on.** `EvidenceInterface` (Stage 532), `OwnershipDistribution` (Stage 250),
`FinancingClaims`, cited as proved there, not re-derived. Neighbouring Milestone 19
stages 1407, 1408, 1410 and 1411 are prose-cited only, not imported.

**Status: PARTIAL.** The one-dataset-description count arithmetic is complete as stated.
Not yet joined: any actual dataset, record, field definition, sampling frame, source, or
provenance chain; the observable implications the records would measure (1407);
identification and calibration using the records (1408); matched comparison of
architectures on the records (1410); out-of-sample validation (1411); record-level
linkage, deduplication, missingness mechanisms, measurement error, or disclosure
control; join to landed GE.

**Not claimed.** No data are in hand and none are claimed; supplied numbers are not a
dataset, a sample, a source, or evidence about any economy; a zero residual at supplied
numbers is not a check performed on real records; a reproduction rate of one at supplied
numbers is not a reproduction carried out; provenance counts are not a provenance chain;
no number about any real country, sector, firm, household, or record collection. -/

namespace InstitutionalEconomicEvidenceDataset

noncomputable section

/-- One stated dataset description, by supplied counts. Each field on its own line with its
  own type. -/
structure DatasetSystem where
  eligibleRecords : ℝ
  includedRecords : ℝ
  excludedRecords : ℝ
  completeRecords : ℝ
  incompleteRecords : ℝ
  missingOwnership : ℝ
  missingFinancing : ℝ
  missingInstitutional : ℝ
  missingOutcome : ℝ
  duplicateRecords : ℝ
  uniqueRecords : ℝ
  validatedRecords : ℝ
  rejectedRecords : ℝ
  provenanceRecords : ℝ
  unprovenancedRecords : ℝ
  sourceRecords : ℝ
  reproducedRecords : ℝ
  previousIncludedRecords : ℝ
  addedRecords : ℝ
  removedRecords : ℝ
  fieldsPerRecord : ℝ
  observedFieldCells : ℝ
  targetCoverage : ℝ
  tolerance : ℝ

#print axioms InstitutionalEconomicEvidenceDataset.DatasetSystem

/-- One count as a ratio of another. -/
def ratioOf (part : ℝ) (whole : ℝ) : ℝ := part /
  whole

#print axioms InstitutionalEconomicEvidenceDataset.ratioOf

/-- Residual of a stated value against a reference value. -/
def residualOf (stated : ℝ) (reference : ℝ) : ℝ := stated - reference

#print axioms InstitutionalEconomicEvidenceDataset.residualOf

/-- Coverage rate: included over eligible records. -/
def coverageRate (s : DatasetSystem) :
  ℝ := ratioOf s.includedRecords s.eligibleRecords

#print axioms InstitutionalEconomicEvidenceDataset.coverageRate

/-- Completeness rate: complete over included records. -/
def completenessRate (s : DatasetSystem) : ℝ :=
  ratioOf s.completeRecords s.includedRecords

#print axioms InstitutionalEconomicEvidenceDataset.completenessRate

/-- Missing-field total across the four stated categories. -/
def missingFieldTotal (s :
  DatasetSystem) : ℝ := s.missingOwnership + s.missingFinancing + s.missingInstitutional +
  s.missingOutcome

#print axioms InstitutionalEconomicEvidenceDataset.missingFieldTotal

/-- Expected field cells: included records times fields per record. -/
def expectedFieldCells (s : DatasetSystem) : ℝ := s.includedRecords * s.fieldsPerRecord

#print axioms InstitutionalEconomicEvidenceDataset.expectedFieldCells

/-- Missing field cells: expected less observed field cells. -/
def missingFieldCells (s :
  DatasetSystem) : ℝ := expectedFieldCells s - s.observedFieldCells

#print axioms InstitutionalEconomicEvidenceDataset.missingFieldCells

/-- Duplicate rate: duplicate over included records. -/
def duplicateRate (s : DatasetSystem) : ℝ :=
  ratioOf s.duplicateRecords s.includedRecords

#print axioms InstitutionalEconomicEvidenceDataset.duplicateRate

/-- Validation rate: validated over included records. -/
def validationRate (s :
  DatasetSystem) : ℝ := ratioOf s.validatedRecords s.includedRecords

#print axioms InstitutionalEconomicEvidenceDataset.validationRate

/-- Provenance rate: records with provenance over included records. -/
def provenanceRate (s : DatasetSystem) : ℝ :=
  ratioOf s.provenanceRecords s.includedRecords

#print axioms InstitutionalEconomicEvidenceDataset.provenanceRate

/-- Reproduction rate: reproduced over included records. -/
def reproductionRate (s :
  DatasetSystem) : ℝ := ratioOf s.reproducedRecords s.includedRecords

#print axioms InstitutionalEconomicEvidenceDataset.reproductionRate

/-- Reproduction gap: included less reproduced records. -/
def reproductionGap (s : DatasetSystem) : ℝ := s.includedRecords - s.reproducedRecords

#print axioms InstitutionalEconomicEvidenceDataset.reproductionGap

/-- Coverage residual against the target coverage. -/
def coverageResidual (s :
  DatasetSystem) : ℝ := residualOf (coverageRate s) s.targetCoverage

#print axioms InstitutionalEconomicEvidenceDataset.coverageResidual

/-- The concrete witness system. -/
def witnessSystem : DatasetSystem where
  eligibleRecords := 200
  includedRecords := 180
  excludedRecords := 20
  completeRecords := 160
  incompleteRecords := 20
  missingOwnership := 5
  missingFinancing := 7
  missingInstitutional := 3
  missingOutcome := 5
  duplicateRecords := 10
  uniqueRecords := 170
  validatedRecords := 165
  rejectedRecords := 15
  provenanceRecords := 175
  unprovenancedRecords := 5
  sourceRecords := 190
  reproducedRecords := 180
  previousIncludedRecords := 170
  addedRecords := 15
  removedRecords := 5
  fieldsPerRecord := 4
  observedFieldCells := 700
  targetCoverage := 4 / 5
  tolerance := 1 / 10

#print axioms InstitutionalEconomicEvidenceDataset.witnessSystem

/-- **Coverage and exclusion.** The inclusion residual is eligible less included less
  excluded, zero exactly when eligible records are included plus excluded; coverage is
  included over eligible, at most one exactly when included records do not exceed eligible
  ones at a positive eligible count, and extra included records raise coverage exactly. -/
theorem coverage_and_exclusion (s : DatasetSystem) :
    (s.eligibleRecords - s.includedRecords - s.excludedRecords = 0 ↔
      s.eligibleRecords = s.includedRecords + s.excludedRecords) ∧
    (coverageRate s = s.includedRecords / s.eligibleRecords) ∧ (0 < s.eligibleRecords →
      (coverageRate s ≤ 1 ↔ s.includedRecords ≤ s.eligibleRecords)) ∧
    (0 < s.eligibleRecords → (0 < coverageRate s ↔ 0 < s.includedRecords)) ∧
    (s.eligibleRecords ≠ 0 → coverageRate s * s.eligibleRecords = s.includedRecords) ∧
    (∀ (extra : ℝ), s.eligibleRecords - (s.includedRecords + extra) -
        s.excludedRecords =
        (s.eligibleRecords - s.includedRecords - s.excludedRecords) - extra) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro heligible
    unfold coverageRate ratioOf
    rw [div_le_one heligible]
  · intro heligible
    unfold coverageRate ratioOf
    constructor
    · intro h
      by_contra hcon
      have hle : s.includedRecords ≤ 0 := le_of_not_gt hcon
      have hnonpos : s.includedRecords / s.eligibleRecords ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle heligible.le
      linarith
    · intro h
      exact div_pos h heligible
  · intro heligible
    unfold coverageRate ratioOf
    exact div_mul_cancel₀ s.includedRecords heligible
  · intro extra
    ring

#print axioms InstitutionalEconomicEvidenceDataset.coverage_and_exclusion

/-- **Completeness accounting.** The completeness residual is included less complete less
  incomplete, zero exactly when included records split into complete and incomplete;
  completeness is complete over included, at most one exactly when complete records do not
  exceed included ones at a positive included count. -/
theorem completeness_accounting (s : DatasetSystem) :
    (s.includedRecords - s.completeRecords - s.incompleteRecords = 0 ↔
      s.includedRecords = s.completeRecords + s.incompleteRecords) ∧
    (completenessRate s = s.completeRecords / s.includedRecords) ∧
    (0 < s.includedRecords →
      (completenessRate s ≤ 1 ↔ s.completeRecords ≤ s.includedRecords)) ∧
    (s.completeRecords + s.incompleteRecords = s.includedRecords →
      s.includedRecords - s.completeRecords - s.incompleteRecords = 0) ∧
    (∀ (extra : ℝ), s.includedRecords - (s.completeRecords + extra) -
        s.incompleteRecords =
        (s.includedRecords - s.completeRecords - s.incompleteRecords) - extra) ∧
    (s.incompleteRecords = 0 → s.includedRecords = s.completeRecords →
      completenessRate s = 1 ∨ s.includedRecords = 0) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro hincluded
    unfold completenessRate ratioOf
    rw [div_le_one hincluded]
  · intro hsplit
    linarith
  · intro extra
    ring
  · intro _hincomplete hcomplete
    by_cases hincluded : s.includedRecords = 0
    · exact Or.inr hincluded
    · left
      unfold completenessRate ratioOf
      rw [← hcomplete]
      exact div_self hincluded

#print axioms InstitutionalEconomicEvidenceDataset.completeness_accounting

/-- **Missing-field composition.** The missing-field total is the sum of the missing
  ownership, financing, institutional and outcome counts; the total is at least each
  category count at non-negative category counts, and extra missing ownership records
  raise the total by exactly the extra amount. -/
theorem missing_field_composition (s : DatasetSystem) :
    (missingFieldTotal s = s.missingOwnership + s.missingFinancing +
      s.missingInstitutional + s.missingOutcome) ∧
    (0 ≤ s.missingFinancing → 0 ≤ s.missingInstitutional →
      0 ≤ s.missingOutcome → s.missingOwnership ≤ missingFieldTotal s) ∧
    (0 ≤ s.missingOwnership → 0 ≤ s.missingInstitutional →
      0 ≤ s.missingOutcome → s.missingFinancing ≤ missingFieldTotal s) ∧
    (missingFieldTotal s = 0 → s.missingOwnership = 0 →
      s.missingFinancing + s.missingInstitutional + s.missingOutcome = 0) ∧
    (∀ (extra : ℝ), (s.missingOwnership + extra) + s.missingFinancing +
        s.missingInstitutional + s.missingOutcome = missingFieldTotal s + extra) ∧
    (∀ (missing₁ : ℝ), ∀ (missing₂ : ℝ), missing₁ ≤ missing₂ →
      s.includedRecords - missing₂ ≤ s.includedRecords - missing₁) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hfinancing hinstitutional houtcome
    unfold missingFieldTotal
    linarith
  · intro hownership hinstitutional houtcome
    unfold missingFieldTotal
    linarith
  · intro htotal hownership
    unfold missingFieldTotal at htotal
    linarith
  · intro extra
    unfold missingFieldTotal
    ring
  · intro missing₁ missing₂ hmissing
    linarith

#print axioms InstitutionalEconomicEvidenceDataset.missing_field_composition

/-- **Field-cell accounting.** Expected field cells are included records times fields per
  record; missing field cells are expected less observed, zero exactly when observed cells
  equal expected cells, positive exactly when observed cells fall short, and observed plus
  missing cells return expected cells. -/
theorem field_cell_accounting (s : DatasetSystem) :
    (expectedFieldCells s = s.includedRecords * s.fieldsPerRecord) ∧
    (missingFieldCells s = expectedFieldCells s - s.observedFieldCells) ∧
    (missingFieldCells s = 0 ↔ s.observedFieldCells = expectedFieldCells s) ∧
    (0 < missingFieldCells s ↔ s.observedFieldCells < expectedFieldCells s) ∧
    (s.observedFieldCells + missingFieldCells s = expectedFieldCells s) ∧
    (s.observedFieldCells = expectedFieldCells s - missingFieldTotal s →
      missingFieldCells s = missingFieldTotal s) ∧
    (∀ (extra : ℝ), (s.includedRecords + extra) * s.fieldsPerRecord =
        expectedFieldCells s + extra * s.fieldsPerRecord) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold missingFieldCells
    constructor <;> intro h <;> linarith
  · unfold missingFieldCells
    constructor <;> intro h <;> linarith
  · unfold missingFieldCells
    ring
  · intro hobserved
    unfold missingFieldCells
    linarith
  · intro extra
    unfold expectedFieldCells
    ring

#print axioms InstitutionalEconomicEvidenceDataset.field_cell_accounting

/-- **Duplicate and unique records.** The uniqueness residual is included less unique less
  duplicate, zero exactly when included records split into unique and duplicate; the
  duplicate rate is duplicate over included, zero exactly at a zero duplicate count and a
  non-zero included count in the stated direction, and extra duplicates raise the residual
  balance. -/
theorem duplicate_and_unique_records (s : DatasetSystem) :
    (s.includedRecords - s.uniqueRecords - s.duplicateRecords = 0 ↔
      s.includedRecords = s.uniqueRecords + s.duplicateRecords) ∧
    (duplicateRate s = s.duplicateRecords / s.includedRecords) ∧
    (0 < s.includedRecords →
      (duplicateRate s ≤ 1 ↔ s.duplicateRecords ≤ s.includedRecords)) ∧
    (s.duplicateRecords = 0 → duplicateRate s = 0) ∧
    (s.uniqueRecords = s.includedRecords - s.duplicateRecords →
      s.includedRecords - s.uniqueRecords - s.duplicateRecords = 0) ∧
    (∀ (extra : ℝ), s.includedRecords - s.uniqueRecords - (s.duplicateRecords + extra) =
        (s.includedRecords - s.uniqueRecords - s.duplicateRecords) - extra) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro hincluded
    unfold duplicateRate ratioOf
    rw [div_le_one hincluded]
  · intro hduplicate
    unfold duplicateRate ratioOf
    rw [hduplicate]
    exact zero_div s.includedRecords
  · intro hunique
    linarith
  · intro extra
    ring

#print axioms InstitutionalEconomicEvidenceDataset.duplicate_and_unique_records

/-- **Validation and rejection.** The validation residual is included less validated less
  rejected, zero exactly when included records split into validated and rejected; the
  validation rate is validated over included, and rejected records are the included count
  less the validated count exactly at a zero residual. -/
theorem validation_and_rejection (s : DatasetSystem) :
    (s.includedRecords - s.validatedRecords - s.rejectedRecords = 0 ↔
      s.includedRecords = s.validatedRecords + s.rejectedRecords) ∧
    (validationRate s = s.validatedRecords / s.includedRecords) ∧
    (0 < s.includedRecords →
      (validationRate s ≤ 1 ↔ s.validatedRecords ≤ s.includedRecords)) ∧
    (s.includedRecords - s.validatedRecords - s.rejectedRecords = 0 →
      s.rejectedRecords = s.includedRecords - s.validatedRecords) ∧
    (s.rejectedRecords = 0 → s.includedRecords = s.validatedRecords →
      validationRate s = 1 ∨ s.includedRecords = 0) ∧
    (∀ (extra : ℝ), s.includedRecords - (s.validatedRecords + extra) -
        s.rejectedRecords =
        (s.includedRecords - s.validatedRecords - s.rejectedRecords) - extra) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro hincluded
    unfold validationRate ratioOf
    rw [div_le_one hincluded]
  · intro hresidual
    linarith
  · intro _hrejected hvalidated
    by_cases hincluded : s.includedRecords = 0
    · exact Or.inr hincluded
    · left
      unfold validationRate ratioOf
      rw [← hvalidated]
      exact div_self hincluded
  · intro extra
    ring

#print axioms InstitutionalEconomicEvidenceDataset.validation_and_rejection

/-- **Provenance accounting.** The provenance residual is included less records with
  provenance less records without provenance, zero exactly when that split exhausts the
  included records; the provenance rate is records with provenance over included, and
  records without provenance are the included count less the provenance count at a zero
  residual. -/
theorem provenance_accounting (s : DatasetSystem) :
    (s.includedRecords - s.provenanceRecords - s.unprovenancedRecords = 0 ↔
      s.includedRecords = s.provenanceRecords + s.unprovenancedRecords) ∧
    (provenanceRate s = s.provenanceRecords / s.includedRecords) ∧
    (0 < s.includedRecords →
      (provenanceRate s ≤ 1 ↔ s.provenanceRecords ≤ s.includedRecords)) ∧
    (s.includedRecords - s.provenanceRecords - s.unprovenancedRecords = 0 →
      s.unprovenancedRecords = s.includedRecords - s.provenanceRecords) ∧
    (s.unprovenancedRecords = 0 → s.includedRecords = s.provenanceRecords →
      provenanceRate s = 1 ∨ s.includedRecords = 0) ∧
    (∀ (extra : ℝ), s.includedRecords - (s.provenanceRecords + extra) -
        s.unprovenancedRecords =
        (s.includedRecords - s.provenanceRecords - s.unprovenancedRecords) -
          extra) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro hincluded
    unfold provenanceRate ratioOf
    rw [div_le_one hincluded]
  · intro hresidual
    linarith
  · intro _hunprovenanced hprovenance
    by_cases hincluded : s.includedRecords = 0
    · exact Or.inr hincluded
    · left
      unfold provenanceRate ratioOf
      rw [← hprovenance]
      exact div_self hincluded
  · intro extra
    ring

#print axioms InstitutionalEconomicEvidenceDataset.provenance_accounting

/-- **Reproduction accounting.** The reproduction gap is included less reproduced records,
  zero exactly when reproduction returns the included count and positive exactly when it
  falls short; the reproduction rate is reproduced over included, at most one exactly when
  reproduced records do not exceed included ones at a positive included count. -/
theorem reproduction_accounting (s : DatasetSystem) :
    (reproductionGap s = s.includedRecords - s.reproducedRecords) ∧
    (reproductionGap s = 0 ↔ s.reproducedRecords = s.includedRecords) ∧
    (0 < reproductionGap s ↔ s.reproducedRecords < s.includedRecords) ∧
    (reproductionRate s = s.reproducedRecords / s.includedRecords) ∧
    (0 < s.includedRecords →
      (reproductionRate s ≤ 1 ↔ s.reproducedRecords ≤ s.includedRecords)) ∧
    (s.sourceRecords - s.includedRecords =
      (s.sourceRecords - s.reproducedRecords) - reproductionGap s) ∧
    (∀ (extra : ℝ), s.includedRecords - (s.reproducedRecords + extra) =
        reproductionGap s - extra) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · unfold reproductionGap
    constructor <;> intro h <;> linarith
  · unfold reproductionGap
    constructor <;> intro h <;> linarith
  · intro hincluded
    unfold reproductionRate ratioOf
    rw [div_le_one hincluded]
  · unfold reproductionGap
    ring
  · intro extra
    unfold reproductionGap
    ring

#print axioms InstitutionalEconomicEvidenceDataset.reproduction_accounting

/-- **Version-change accounting.** The version residual is included less the previous
  included count less added records plus removed records, zero exactly when the included
  count is the previous count plus additions less removals; the net change is additions
  less removals. -/
theorem version_change_accounting (s : DatasetSystem) :
    (s.includedRecords - s.previousIncludedRecords - s.addedRecords +
        s.removedRecords = 0 ↔
      s.includedRecords = s.previousIncludedRecords + s.addedRecords -
        s.removedRecords) ∧ (s.includedRecords - s.previousIncludedRecords =
      s.addedRecords - s.removedRecords →
      s.includedRecords - s.previousIncludedRecords - s.addedRecords +
        s.removedRecords = 0) ∧ (0 < s.includedRecords - s.previousIncludedRecords ↔
      s.previousIncludedRecords < s.includedRecords) ∧
    (∀ (extra : ℝ), (s.includedRecords + extra) -
        s.previousIncludedRecords - s.addedRecords + s.removedRecords =
        (s.includedRecords - s.previousIncludedRecords - s.addedRecords +
          s.removedRecords) + extra) ∧ (s.addedRecords = s.removedRecords →
      s.includedRecords - s.previousIncludedRecords - s.addedRecords +
        s.removedRecords = s.includedRecords - s.previousIncludedRecords) ∧
    (s.previousIncludedRecords + s.addedRecords - s.removedRecords =
      s.previousIncludedRecords + (s.addedRecords - s.removedRecords)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by ring⟩
  · constructor <;> intro h <;> linarith
  · intro hchange
    linarith
  · constructor <;> intro h <;> linarith
  · intro extra
    ring
  · intro hadded
    linarith

#print axioms InstitutionalEconomicEvidenceDataset.version_change_accounting

/-- **Rate bounds and ordering.** Coverage, completeness, validation, provenance and
  reproduction rates lie between zero and one under the stated non-negative count and
  count-within-denominator conditions; coverage reaches its target exactly when included
  records reach the target times eligible records at a positive eligible count. -/
theorem rate_bounds_and_ordering (s : DatasetSystem) :
    (0 < s.eligibleRecords → 0 ≤ s.includedRecords →
      s.includedRecords ≤ s.eligibleRecords → 0 ≤ coverageRate s ∧ coverageRate s ≤ 1) ∧
    (0 < s.includedRecords → 0 ≤ s.completeRecords →
      s.completeRecords ≤ s.includedRecords →
      0 ≤ completenessRate s ∧ completenessRate s ≤ 1) ∧
    (0 < s.includedRecords → 0 ≤ s.validatedRecords →
      s.validatedRecords ≤ s.includedRecords →
      0 ≤ validationRate s ∧ validationRate s ≤ 1) ∧
    (0 < s.includedRecords → 0 ≤ s.provenanceRecords →
      s.provenanceRecords ≤ s.includedRecords →
      0 ≤ provenanceRate s ∧ provenanceRate s ≤ 1) ∧
    (0 < s.includedRecords → 0 ≤ s.reproducedRecords →
      s.reproducedRecords ≤ s.includedRecords →
      0 ≤ reproductionRate s ∧ reproductionRate s ≤ 1) ∧ (0 < s.eligibleRecords →
      (s.targetCoverage ≤ coverageRate s ↔
        s.targetCoverage * s.eligibleRecords ≤ s.includedRecords)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heligible hincluded hle
    unfold coverageRate ratioOf
    constructor
    · exact div_nonneg hincluded heligible.le
    · rw [div_le_one heligible]
      exact hle
  · intro hincluded hcomplete hle
    unfold completenessRate ratioOf
    constructor
    · exact div_nonneg hcomplete hincluded.le
    · rw [div_le_one hincluded]
      exact hle
  · intro hincluded hvalidated hle
    unfold validationRate ratioOf
    constructor
    · exact div_nonneg hvalidated hincluded.le
    · rw [div_le_one hincluded]
      exact hle
  · intro hincluded hprovenance hle
    unfold provenanceRate ratioOf
    constructor
    · exact div_nonneg hprovenance hincluded.le
    · rw [div_le_one hincluded]
      exact hle
  · intro hincluded hreproduced hle
    unfold reproductionRate ratioOf
    constructor
    · exact div_nonneg hreproduced hincluded.le
    · rw [div_le_one hincluded]
      exact hle
  · intro heligible
    unfold coverageRate ratioOf
    constructor
    · intro htarget
      have hmul : s.targetCoverage * s.eligibleRecords ≤
          (s.includedRecords / s.eligibleRecords) * s.eligibleRecords :=
        mul_le_mul_of_nonneg_right htarget heligible.le
      rw [div_mul_cancel₀ s.includedRecords heligible.ne'] at hmul
      exact hmul
    · intro htarget
      have hdiv : s.targetCoverage * s.eligibleRecords /
            s.eligibleRecords ≤ s.includedRecords / s.eligibleRecords :=
        div_le_div_of_nonneg_right htarget heligible.le
      rw [mul_div_cancel_right₀ s.targetCoverage heligible.ne'] at hdiv
      exact hdiv

#print axioms InstitutionalEconomicEvidenceDataset.rate_bounds_and_ordering

/-- **Target coverage and tolerance.** The coverage residual is the coverage rate less the
  target coverage, zero exactly when coverage equals the target; it lies within tolerance
  exactly when it is between minus tolerance and tolerance, and outside exactly when it is
  below minus tolerance or above tolerance. -/
theorem target_coverage_and_tolerance (s : DatasetSystem) :
    (coverageResidual s = coverageRate s - s.targetCoverage) ∧
    (coverageResidual s = 0 ↔ coverageRate s = s.targetCoverage) ∧
    (0 < coverageResidual s ↔ s.targetCoverage < coverageRate s) ∧
    (|coverageResidual s| ≤ s.tolerance ↔ -s.tolerance ≤ coverageResidual s ∧
        coverageResidual s ≤ s.tolerance) ∧ (s.tolerance < |coverageResidual s| ↔
      coverageResidual s < -s.tolerance ∨ s.tolerance < coverageResidual s) ∧
    (∀ (extra : ℝ), residualOf (coverageRate s + extra) s.targetCoverage =
        coverageResidual s + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold coverageResidual residualOf
    constructor <;> intro h <;> linarith
  · unfold coverageResidual residualOf
    constructor <;> intro h <;> linarith
  · exact abs_le
  · constructor
    · intro h
      by_contra hcon
      have hle : |coverageResidual s| ≤ s.tolerance :=
        abs_le.mpr ⟨le_of_not_gt (not_or.mp hcon).1,
          le_of_not_gt (not_or.mp hcon).2⟩
      linarith
    · intro h
      rcases h with h | h
      · have hle := neg_le_abs (coverageResidual s)
        linarith
      · have hle := le_abs_self (coverageResidual s)
        linarith
  · intro extra
    unfold coverageResidual residualOf
    ring

#print axioms InstitutionalEconomicEvidenceDataset.target_coverage_and_tolerance

/-- **Joint dataset conditions.** Under zero inclusion, completeness, uniqueness,
  validation, provenance and version residuals, a zero reproduction gap, and a coverage
  residual within tolerance, eligible records split into included and excluded, included
  records split each stated way, reproduction returns the included count, and the coverage
  residual is within its band. -/
theorem joint_dataset_conditions (s : DatasetSystem) :
    (s.eligibleRecords - s.includedRecords - s.excludedRecords = 0 →
      s.includedRecords - s.completeRecords - s.incompleteRecords = 0 →
      s.includedRecords - s.uniqueRecords - s.duplicateRecords = 0 →
      s.includedRecords - s.validatedRecords - s.rejectedRecords = 0 →
      s.includedRecords - s.provenanceRecords - s.unprovenancedRecords = 0 →
      s.includedRecords - s.previousIncludedRecords - s.addedRecords +
          s.removedRecords = 0 →
      reproductionGap s = 0 → |coverageResidual s| ≤ s.tolerance →
      (s.eligibleRecords = s.includedRecords + s.excludedRecords) ∧
      (s.includedRecords = s.completeRecords + s.incompleteRecords) ∧
      (s.includedRecords = s.uniqueRecords + s.duplicateRecords) ∧
      (s.includedRecords = s.validatedRecords + s.rejectedRecords) ∧
      (s.includedRecords = s.provenanceRecords + s.unprovenancedRecords) ∧
      (s.includedRecords = s.previousIncludedRecords + s.addedRecords -
        s.removedRecords) ∧ (s.reproducedRecords = s.includedRecords) ∧
      (-s.tolerance ≤ coverageResidual s ∧ coverageResidual s ≤ s.tolerance)) ∧
    (reproductionGap s = 0 → s.reproducedRecords = s.includedRecords) ∧
    (s.eligibleRecords - s.includedRecords - s.excludedRecords = 0 →
      s.eligibleRecords = s.includedRecords + s.excludedRecords) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hinclusion hcompleteness huniqueness hvalidation hprovenance
      hversion hreproduction htolerance
    refine ⟨(coverage_and_exclusion s).1.1 hinclusion,
      (completeness_accounting s).1.1 hcompleteness,
      (duplicate_and_unique_records s).1.1 huniqueness,
      (validation_and_rejection s).1.1 hvalidation,
      (provenance_accounting s).1.1 hprovenance,
      (version_change_accounting s).1.1 hversion,
      (reproduction_accounting s).2.1.1 hreproduction,
      (target_coverage_and_tolerance s).2.2.2.1.1 htolerance⟩
  · intro hreproduction
    exact (reproduction_accounting s).2.1.1 hreproduction
  · intro hinclusion
    exact (coverage_and_exclusion s).1.1 hinclusion

#print axioms InstitutionalEconomicEvidenceDataset.joint_dataset_conditions

/-- **Scale and units for a dataset description.** Scaling included and eligible records by
  the same non-zero factor leaves coverage unchanged, and likewise for complete over
  included and reproduced over included; coverage times eligible records returns included
  records, and expected field cells scale with the included count. -/
theorem scale_and_units_dataset (s : DatasetSystem) :
    (∀ (factor : ℝ), factor ≠ 0 →
      ratioOf (factor * s.includedRecords) (factor * s.eligibleRecords) =
        coverageRate s) ∧ (∀ (factor : ℝ), factor ≠ 0 →
      ratioOf (factor * s.completeRecords) (factor * s.includedRecords) =
        completenessRate s) ∧ (∀ (factor : ℝ), factor ≠ 0 →
      ratioOf (factor * s.reproducedRecords) (factor * s.includedRecords) =
        reproductionRate s) ∧
    (s.eligibleRecords ≠ 0 → coverageRate s * s.eligibleRecords = s.includedRecords) ∧
    (∀ (factor : ℝ), (factor * s.includedRecords) * s.fieldsPerRecord =
        factor * expectedFieldCells s) ∧
    (∀ (factor : ℝ), residualOf (factor * s.includedRecords)
        (factor * s.reproducedRecords) = factor * reproductionGap s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro factor hfactor
    unfold ratioOf coverageRate
    exact mul_div_mul_left s.includedRecords s.eligibleRecords hfactor
  · intro factor hfactor
    unfold ratioOf completenessRate
    exact mul_div_mul_left s.completeRecords s.includedRecords hfactor
  · intro factor hfactor
    unfold ratioOf reproductionRate
    exact mul_div_mul_left s.reproducedRecords s.includedRecords hfactor
  · intro heligible
    exact (coverage_and_exclusion s).2.2.2.2.1 heligible
  · intro factor
    unfold expectedFieldCells
    ring
  · intro factor
    unfold residualOf reproductionGap
    ring

#print axioms InstitutionalEconomicEvidenceDataset.scale_and_units_dataset

/-- **Headline: institutional economic evidence dataset.** Under the stated accounting,
  reproduction and tolerance conditions, eligible records split into included and
  excluded, included records split into complete and incomplete, unique and duplicate,
  validated and rejected, and with and without provenance, the version change accounts for
  the included count, reproduction returns it, the coverage residual is within tolerance,
  and missing field cells are expected less observed cells. -/
theorem institutional_economic_evidence_dataset (s : DatasetSystem) :
    (s.eligibleRecords - s.includedRecords - s.excludedRecords = 0 →
      s.includedRecords - s.completeRecords - s.incompleteRecords = 0 →
      s.includedRecords - s.uniqueRecords - s.duplicateRecords = 0 →
      s.includedRecords - s.validatedRecords - s.rejectedRecords = 0 →
      s.includedRecords - s.provenanceRecords - s.unprovenancedRecords = 0 →
      s.includedRecords - s.previousIncludedRecords - s.addedRecords +
          s.removedRecords = 0 →
      reproductionGap s = 0 → |coverageResidual s| ≤ s.tolerance →
      (s.eligibleRecords = s.includedRecords + s.excludedRecords) ∧
      (s.includedRecords = s.completeRecords + s.incompleteRecords) ∧
      (s.includedRecords = s.uniqueRecords + s.duplicateRecords) ∧
      (s.includedRecords = s.validatedRecords + s.rejectedRecords) ∧
      (s.includedRecords = s.provenanceRecords + s.unprovenancedRecords) ∧
      (s.includedRecords = s.previousIncludedRecords + s.addedRecords -
        s.removedRecords) ∧ (s.reproducedRecords = s.includedRecords) ∧
      (-s.tolerance ≤ coverageResidual s ∧ coverageResidual s ≤ s.tolerance) ∧
      (missingFieldCells s = expectedFieldCells s - s.observedFieldCells)) ∧
    (missingFieldTotal s = s.missingOwnership + s.missingFinancing +
      s.missingInstitutional + s.missingOutcome) ∧
    (0 < reproductionGap s ↔ s.reproducedRecords < s.includedRecords) := by
  refine ⟨?_, rfl, ?_⟩
  · intro hinclusion hcompleteness huniqueness hvalidation hprovenance
      hversion hreproduction htolerance
    have hjoint := (joint_dataset_conditions s).1 hinclusion hcompleteness
      huniqueness hvalidation hprovenance hversion hreproduction htolerance
    refine ⟨hjoint.1, hjoint.2.1, hjoint.2.2.1, hjoint.2.2.2.1,
      hjoint.2.2.2.2.1, hjoint.2.2.2.2.2.1, hjoint.2.2.2.2.2.2.1,
      hjoint.2.2.2.2.2.2.2, rfl⟩
  · exact (reproduction_accounting s).2.2.1

#print axioms InstitutionalEconomicEvidenceDataset.institutional_economic_evidence_dataset

/-- **NEGATIVE: coverage above eligible.** Included records `220`, eligible records `200`:
  coverage `11 / 10`, above one, balance `-20`. -/
theorem coverage_above_eligible_NEGATIVE :
    (ratioOf 220 200 = 11 / 10) ∧ (1 < ratioOf 220 200) ∧
    ((200 : ℝ) - 220 = -20) ∧ ((220 : ℝ) - 200 = 20) ∧
    (∀ (included : ℝ), ∀ (eligible : ℝ), 0 < eligible →
      eligible < included → 1 < ratioOf included eligible) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_⟩
  · norm_num [ratioOf]
  · norm_num [ratioOf]
  · intro included eligible heligible hgt
    unfold ratioOf
    rw [one_lt_div heligible]
    exact hgt

#print axioms InstitutionalEconomicEvidenceDataset.coverage_above_eligible_NEGATIVE

/-- **NEGATIVE: complete and incomplete above included.** Complete `170`, incomplete `30`,
  included `180`: split `200`, residual `-20`. -/
theorem complete_incomplete_above_included_NEGATIVE :
    ((170 : ℝ) + 30 = 200) ∧ ((180 : ℝ) - 170 - 30 = -20) ∧
    ((180 : ℝ) - 170 - 30 < 0) ∧ ((180 : ℝ) < 170 + 30) ∧
    (∀ (included : ℝ), ∀ (complete : ℝ), ∀ (incomplete : ℝ),
      included < complete + incomplete → included - complete - incomplete < 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro included complete incomplete hgt
  linarith

#print axioms InstitutionalEconomicEvidenceDataset.complete_incomplete_above_included_NEGATIVE

/-- **NEGATIVE: duplicate double count.** Unique `170`, duplicate `30`, included `180`:
  counted total `200`, excess `20` over included. -/
theorem duplicate_double_count_NEGATIVE : ((170 : ℝ) + 30 = 200) ∧
    ((170 : ℝ) + 30 - 180 = 20) ∧ ((180 : ℝ) - 170 - 30 = -20) ∧
    ((180 : ℝ) < 170 + 30) ∧ (∀ (included : ℝ), ∀ (unique : ℝ),
      ∀ (duplicate : ℝ), included < unique + duplicate →
      included - unique - duplicate < 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro included unique duplicate hgt
  linarith

#print axioms InstitutionalEconomicEvidenceDataset.duplicate_double_count_NEGATIVE

/-- **NEGATIVE: reproduction shortfall.** Reproduced `150`, included `180`: gap `30`,
  reproduction rate `5 / 6`, below one. -/
theorem reproduction_shortfall_NEGATIVE : ((180 : ℝ) - 150 = 30) ∧
    (ratioOf 150 180 = 5 / 6) ∧ (ratioOf 150 180 < 1) ∧
    ((150 : ℝ) < 180) ∧ (∀ (included : ℝ), ∀ (reproduced : ℝ),
      reproduced < included → 0 < included - reproduced) := by
  refine ⟨by norm_num, ?_, ?_, by norm_num, ?_⟩
  · norm_num [ratioOf]
  · norm_num [ratioOf]
  · intro included reproduced hlt
    linarith

#print axioms InstitutionalEconomicEvidenceDataset.reproduction_shortfall_NEGATIVE

open Classical in
/-- **Cited landed legs.** An evidence rule reading reports alone, enough yes reports
  accepted, and too few false reports rejected; capital income distributed in proportion
  to ownership and total wealth as labour income plus profit; units at a stated value
  recovering the amount raised, net-asset-value payment paying exactly the assets, and par
  claims above assets leaving a holder short. -/
theorem cited_dataset_legs :
    (∀ {A : Type*} [Fintype A] {W : Type*} (report : W → A → Bool)
      (k : ℕ) {w₁ : W} {w₂ : W}, report w₁ = report w₂ →
      EvidenceInterface.accept k (report w₁) = EvidenceInterface.accept k (report w₂)) ∧
    (∀ {A : Type*} [Fintype A] {k : ℕ} {r : A → Bool},
      k ≤ EvidenceInterface.yes r → EvidenceInterface.accept k r = true) ∧
    (∀ {A : Type*} [Fintype A] {k : ℕ} {r : A → Bool},
      (Finset.univ.filter (fun (a : A) =>
        ¬ EvidenceInterface.Honest false r a)).card < k →
      EvidenceInterface.accept k r = false) ∧
    (∀ {H : Type*} [Fintype H] (θ : H → ℝ) (π : ℝ), π ≠ 0 →
      (∑ h, θ h = 1) → ∀ (h : H), θ h * π / ∑ k, θ k * π = θ h) ∧
    (∀ {H : Type*} [Fintype H] (L : H → ℝ) (θ : H → ℝ) (π : ℝ),
      (∑ h, θ h = 1) → ∑ h, OwnershipDistribution.wealth L θ π h = (∑ h, L h) + π) ∧
    (∀ {m : ℝ}, ∀ {v : ℝ}, 0 < v → (m / v) * v = m) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (A : ℝ),
      0 < ∑ i ∈ s, D i → ∑ i ∈ s, A * D i / ∑ j ∈ s, D j = A) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (pay : ι → ℝ) (A : ℝ),
      (∑ i ∈ s, pay i) ≤ A → A < (∑ i ∈ s, D i) → ∃ i ∈ s, pay i < D i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _inst W report k w₁ w₂ hreport
    exact @EvidenceInterface.reads_only_reports A _inst W report k w₁ w₂
      hreport
  · intro A _inst k r hk
    exact @EvidenceInterface.false_reports_settle A _inst k r hk
  · intro A _inst k r hk
    exact @EvidenceInterface.few_liars_reject A _inst k r hk
  · intro H _inst θ π hπ hθ h
    exact @OwnershipDistribution.capital_income_share H _inst θ π hπ hθ h
  · intro H _inst L θ π hθ
    exact @OwnershipDistribution.total_wealth H _inst L θ π hθ
  · intro m v hv
    exact FinancingClaims.units_value (m := m) (v := v) hv
  · intro ι s D A hD
    exact FinancingClaims.nav_total (ι := ι) s D A hD
  · intro ι s D pay A hpay hshort
    exact FinancingClaims.par_trilemma (ι := ι) s D pay A hpay hshort

#print axioms InstitutionalEconomicEvidenceDataset.cited_dataset_legs

/-- **Concrete witness.** Eligible `200`, included `180`, excluded `20`, coverage `9 / 10`;
  complete `160`, incomplete `20`; missing total `20`; expected field cells `720`,
  observed `700`, missing `20`; duplicate `10`, unique `170`; validated `165`, rejected
  `15`; provenance `175`, without `5`; reproduced `180`, gap `0`; previous `170`, added
  `15`, removed `5`; coverage residual `1 / 10` at tolerance `1 / 10`. -/
theorem witness_concrete :
    (coverageRate witnessSystem = 9 / 10) ∧ (completenessRate witnessSystem = 8 / 9) ∧
    (missingFieldTotal witnessSystem = 20) ∧ (expectedFieldCells witnessSystem = 720) ∧
    (missingFieldCells witnessSystem = 20) ∧ (duplicateRate witnessSystem = 1 / 18) ∧
    (validationRate witnessSystem = 11 / 12) ∧
    (provenanceRate witnessSystem = 35 / 36) ∧ (reproductionRate witnessSystem = 1) ∧
    (reproductionGap witnessSystem = 0) ∧ (coverageResidual witnessSystem = 1 / 10) ∧
    (|coverageResidual witnessSystem| ≤ witnessSystem.tolerance) ∧
    (witnessSystem.eligibleRecords = witnessSystem.includedRecords +
      witnessSystem.excludedRecords) ∧
    (witnessSystem.includedRecords = witnessSystem.completeRecords +
      witnessSystem.incompleteRecords) ∧
    (witnessSystem.includedRecords = witnessSystem.uniqueRecords +
      witnessSystem.duplicateRecords) ∧
    (witnessSystem.includedRecords = witnessSystem.validatedRecords +
      witnessSystem.rejectedRecords) ∧
    (witnessSystem.includedRecords = witnessSystem.provenanceRecords +
      witnessSystem.unprovenancedRecords) ∧
    (witnessSystem.includedRecords = witnessSystem.previousIncludedRecords +
      witnessSystem.addedRecords - witnessSystem.removedRecords) ∧
    (witnessSystem.includedRecords - witnessSystem.missingOwnership = 175) ∧
    (witnessSystem.includedRecords - witnessSystem.missingFinancing = 173) ∧
    (witnessSystem.includedRecords - witnessSystem.missingInstitutional = 177) ∧
    (witnessSystem.includedRecords - witnessSystem.missingOutcome = 175) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [coverageRate, completenessRate,
      missingFieldTotal, expectedFieldCells, missingFieldCells, duplicateRate,
      validationRate, provenanceRate, reproductionRate, reproductionGap,
      coverageResidual, ratioOf, residualOf, witnessSystem]

#print axioms InstitutionalEconomicEvidenceDataset.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (witnessSystem.eligibleRecords - witnessSystem.includedRecords - witnessSystem.excludedRecords = 0) ∧
    (witnessSystem.includedRecords - witnessSystem.completeRecords - witnessSystem.incompleteRecords = 0) ∧
    (witnessSystem.includedRecords - witnessSystem.uniqueRecords - witnessSystem.duplicateRecords = 0) ∧
    (witnessSystem.includedRecords - witnessSystem.validatedRecords - witnessSystem.rejectedRecords = 0) ∧
    (witnessSystem.includedRecords - witnessSystem.provenanceRecords - witnessSystem.unprovenancedRecords = 0) ∧
    (witnessSystem.includedRecords - witnessSystem.previousIncludedRecords - witnessSystem.addedRecords +
          witnessSystem.removedRecords = 0) ∧
    (reproductionGap witnessSystem = 0) ∧
    (|coverageResidual witnessSystem| ≤ witnessSystem.tolerance) ∧
    ((witnessSystem.eligibleRecords = witnessSystem.includedRecords + witnessSystem.excludedRecords) ∧
      (witnessSystem.includedRecords = witnessSystem.completeRecords + witnessSystem.incompleteRecords) ∧
      (witnessSystem.includedRecords = witnessSystem.uniqueRecords + witnessSystem.duplicateRecords) ∧
      (witnessSystem.includedRecords = witnessSystem.validatedRecords + witnessSystem.rejectedRecords) ∧
      (witnessSystem.includedRecords = witnessSystem.provenanceRecords + witnessSystem.unprovenancedRecords) ∧
      (witnessSystem.includedRecords = witnessSystem.previousIncludedRecords + witnessSystem.addedRecords -
        witnessSystem.removedRecords) ∧ (witnessSystem.reproducedRecords = witnessSystem.includedRecords) ∧
      (-witnessSystem.tolerance ≤ coverageResidual witnessSystem ∧ coverageResidual witnessSystem ≤ witnessSystem.tolerance) ∧
      (missingFieldCells witnessSystem = expectedFieldCells witnessSystem - witnessSystem.observedFieldCells)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [reproductionGap, witnessSystem]
  · norm_num [coverageResidual, residualOf, coverageRate, ratioOf, witnessSystem]
  · exact (institutional_economic_evidence_dataset witnessSystem).1 (by norm_num [witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [reproductionGap, witnessSystem]) (by norm_num [coverageResidual, residualOf, coverageRate, ratioOf, witnessSystem])
#print axioms InstitutionalEconomicEvidenceDataset.headline_witness

end

end InstitutionalEconomicEvidenceDataset
