/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ObservableMap
import InstitutionalEconomicEvidenceDataset
import EvidenceRecordAndProvenance

/-!
# Measurement error identification (Stage 1760)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Scope-extension block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` (§10, proposed stage 1760; feeds Stage
1759 as a stated boundary only -- no separate draft is imported).
This file composes exact named published base theorems in-proof and
adds only the bounded-error interval algebra below; it redefines no
observable, dataset or provenance predicate. Legs are stated as
separate theorems and are never conjoined into one measurement or
equilibrium claim.

**Headline.** Bounded measurement error identifies an interval,
not a point. If `|observed - true| ≤ ε` then
`true ∈ [observed - ε, observed + ε]`
(`bounded_error_interval`), and two true values both within `ε` of
one observed value differ by at most `2ε`
(`same_observed_truths_within_two_eps`): the identification
interval has width `2ε`, which is the exact attenuation-free
statement available without a noise distribution. The base legs are
separate: valid Stage 1309 observables lie in `[0, 1]`
componentwise (`observable_ranges_leg`, Stage 1309
`ObservableMap.observable_ranges`); dataset reproduction gap is
zero iff reproduced records equal included records, and provenance
rate is `provenanceRecords / includedRecords`
(`dataset_accounting_leg`, Stage 1409
`InstitutionalEconomicEvidenceDataset.reproduction_accounting` and
`provenance_accounting`); honest-record acceptance is the Stage
1548 provenance leg (`provenance_acceptance_leg`,
`EvidenceRecordAndProvenance.headline`).

**Kill criterion applied.** An attenuation coefficient, a noise
variance, or the claim that a named real dataset measures a
joint-tuple coordinate would each need supplied fields (error
distribution/variances; record-to-coordinate identification) that
are not in the named base. Those claims are PARTIAL and the stage
stops at the interval above; the error bound `ε` itself is a
supplied hypothesis here, not derived from data. Empirical scope
remains stopped unless resumed; no real dataset is measured here.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| True value, observed value, error bound `ε` and the bound hypothesis | Supplied (hypotheses of the interval lemmas) |
| Identification interval `[observed - ε, observed + ε]`; `2ε` width bound | Derived in-proof from the supplied bound |
| Observable ranges `[0, 1]`; reproduction/provenance accounting; honest acceptance | Derived in-proof from Stage 1309 / 1409 / 1548 named theorems |
| Noise distribution, attenuation coefficient, proxy validity, record-to-coordinate identification with the joint tuple | Not claimed; PARTIAL residual, stage stops |

**NEGATIVE.** `same_observed_distinct_truths_NEGATIVE`: the single
observed value `1 / 2` is within `1 / 10` of both distinct truths
`2 / 5` and `3 / 5` -- noisy observation alone does not point-
identify the coordinate. Separately, Stage 1548
`all_false_NEGATIVE` (`provenance_rejection_NEGATIVE`): with no
honest record, acceptance fails.

**Non-vacuity.** `witness_concrete`: the bounded-error interval is
inhabited at `true = 2 / 5`, `observed = 1 / 2`, `ε = 1 / 10`, and
the Stage 1548 honest-record witness accepts.

**Status: PARTIAL (BRIDGE).** The interval and base legs are exact;
measurement-error identification beyond the interval is not
discharged and must not be quoted as closed.
-/

namespace MeasurementErrorIdentification

open scoped Classical

/-- **Headline.** Bounded error identifies the interval
`[observed - ε, observed + ε]` for the true value. -/
theorem bounded_error_interval {true observed ε : ℝ}
    (h : |observed - true| ≤ ε) :
    true ∈ Set.Icc (observed - ε) (observed + ε) := by
  have h' := abs_le.mp h
  constructor <;> linarith

/-- **Interval width.** Two truths within `ε` of one observed value
differ by at most `2ε`. -/
theorem same_observed_truths_within_two_eps
    {true₁ true₂ observed ε : ℝ}
    (h₁ : |observed - true₁| ≤ ε) (h₂ : |observed - true₂| ≤ ε) :
    |true₁ - true₂| ≤ 2 * ε := by
  have h₁' := abs_le.mp h₁
  have h₂' := abs_le.mp h₂
  rw [abs_le]
  constructor <;> linarith

/-- **Separate observable-range leg (Stage 1309).** Valid
observables lie in `[0, 1]` componentwise. -/
theorem observable_ranges_leg {I : Type*} [Fintype I] [Nonempty I]
    {q : ObservableMap.ModelQuantities I}
    (hq : ObservableMap.QuantitiesValid q) :
    (ObservableMap.observableMap q).landCollateralShare ∈
        Set.Icc (0 : ℝ) 1 ∧
      (ObservableMap.observableMap q).investmentRate ∈
        Set.Icc (0 : ℝ) 1 ∧
      (ObservableMap.observableMap q).topShare ∈ Set.Icc (0 : ℝ) 1 ∧
      (ObservableMap.observableMap q).herf ∈ Set.Icc (0 : ℝ) 1 ∧
      (ObservableMap.observableMap q).defaultRate ∈
        Set.Icc (0 : ℝ) 1 :=
  ObservableMap.observable_ranges hq

/-- **Separate dataset leg (Stage 1409).** Reproduction gap zero
iff full reproduction; provenance rate identity. Not identified
with any tuple coordinate. -/
theorem dataset_accounting_leg
    (s : InstitutionalEconomicEvidenceDataset.DatasetSystem) :
    (InstitutionalEconomicEvidenceDataset.reproductionGap s = 0 ↔
      s.reproducedRecords = s.includedRecords) ∧
    InstitutionalEconomicEvidenceDataset.provenanceRate s
      = s.provenanceRecords / s.includedRecords :=
  ⟨(InstitutionalEconomicEvidenceDataset.reproduction_accounting
      s).2.1,
    (InstitutionalEconomicEvidenceDataset.provenance_accounting
      s).2.1⟩

/-- **Separate provenance leg (Stage 1548).** Enough honest records
implies acceptance. -/
theorem provenance_acceptance_leg {A : Type*} [Fintype A] {k : ℕ}
    {r : A → Bool}
    (hk : k ≤ (Finset.univ.filter
      (EvidenceInterface.Honest true r)).card) :
    EvidenceInterface.accept k r = true :=
  (EvidenceRecordAndProvenance.headline hk).1

/-- **NEGATIVE.** One observed value, two distinct truths within
the error bound: no point identification from noisy observation
alone. -/
theorem same_observed_distinct_truths_NEGATIVE :
    |(1 / 2 : ℝ) - 2 / 5| ≤ 1 / 10 ∧
      |(1 / 2 : ℝ) - 3 / 5| ≤ 1 / 10 ∧
      (2 / 5 : ℝ) ≠ 3 / 5 := by
  norm_num

/-- **NEGATIVE (Stage 1548).** No honest record, no acceptance. -/
theorem provenance_rejection_NEGATIVE :
    EvidenceInterface.accept 1 (Function.const (Fin 1) false)
      = false :=
  EvidenceRecordAndProvenance.all_false_NEGATIVE

/-- **Non-vacuity witness.** Interval inhabited at concrete numbers;
honest-record witness accepts. -/
theorem witness_concrete :
    (2 / 5 : ℝ) ∈ Set.Icc (1 / 2 - 1 / 10) (1 / 2 + 1 / 10) ∧
      EvidenceInterface.accept 1 (Function.const (Fin 1) true)
        = true :=
  ⟨bounded_error_interval (by norm_num),
    EvidenceRecordAndProvenance.witness_concrete⟩

end MeasurementErrorIdentification

#print axioms MeasurementErrorIdentification.bounded_error_interval
#print axioms
  MeasurementErrorIdentification.same_observed_truths_within_two_eps
#print axioms MeasurementErrorIdentification.observable_ranges_leg
#print axioms MeasurementErrorIdentification.dataset_accounting_leg
#print axioms MeasurementErrorIdentification.provenance_acceptance_leg
#print axioms
  MeasurementErrorIdentification.same_observed_distinct_truths_NEGATIVE
#print axioms MeasurementErrorIdentification.provenance_rejection_NEGATIVE
#print axioms MeasurementErrorIdentification.witness_concrete
