/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EvidenceInterface
import OwnershipDistribution
import FinancingClaims

/-!
# Out-of-sample economic validation (Stage 1411)

Roadmap 1367--1416, Milestone 19 (1407--1411), Stage 1411, the
Milestone 19 capstone: predictions and robustness tested against
evidence not used for calibration. The landed base already has the
pieces separately: settlement reads reports alone, and enough yes
reports are accepted whatever happened (`EvidenceInterface`
`reads_only_reports`, `false_reports_settle`, Stage 532); capital
income is distributed in proportion to ownership and total wealth is
labour income plus profit (`OwnershipDistribution`
`capital_income_share`, `total_wealth`, Stage 250); and claims above
the assets cannot all be paid at par, while payment at net asset
value pays out exactly the assets and units at a stated value recover
the amount raised (`FinancingClaims.par_trilemma`, `nav_total`,
`units_value`). The neighbouring Milestone 19 stages state the rest
of the empirical programme in prose for this stage: the observable
implications to be taken to data (1407), identification and
calibration (1408), the evidence dataset (1409), and the matched
comparison of financial architectures (1410). What no landed stage
joins is the validation question stated before any held-out evidence
is consulted: given a calibration count, a test count, an overlap
count between them, a tolerance, predicted and actual values and
benchmark predictions for output, investment, broad ownership share
and downside loss, a prediction interval with its hit count and
nominal coverage, a within-tolerance count, squared-error totals in
sample and out of sample, an alternative-sample error and a
worst-case error, and predicted and actual architecture gaps, which
validation statements the stated numbers support, which they do not,
and exactly where the boundaries lie -- overlap between calibration
and test records, a benchmark that beats the model out of sample, an
actual value outside its interval with coverage far below nominal,
and a perfect in-sample fit that degrades out of sample. This stage
builds that join and closes Milestone 19.

The restricted layer is one stated calibration/test split and one
stated set of predictions against stated actual values, with no
dataset in hand and none claimed. Every number is a supplied count,
a supplied prediction, a supplied actual value, or a supplied error
total; a validation statement here is a conditional arithmetic
statement of the form: if the split and the predictions and the
actual values take these values, then the stated error, coverage
rate, benchmark improvement, or degradation must take that value.
Nothing is estimated, sampled, or attributed to a model as a cause
in this layer, and no prediction is asserted to succeed or fail on
any real economy. In particular a zero overlap count is an
arithmetic condition on stated counts, not a proof that two real
record sets are disjoint, and a coverage rate at nominal level is
an arithmetic identity at supplied counts, not evidence that an
interval is calibrated anywhere.

As the Milestone 19 capstone this stage also fixes the order in
which the milestone's questions must be answered before any of its
numbers mean anything. First the split: calibration and test counts
with a stated overlap, since every later rate is a count over the
test count and every claim of held-out evidence stands or falls
with the overlap being zero as stated, not merely small. Then the
point predictions against stated actual values, outcome by
outcome, since an output error inside tolerance can coexist with a
broad share error of the opposite sign and a downside loss error
that flatters the model. Then the benchmark, since an error is
only an improvement relative to a stated alternative prediction
and the sign of that comparison is itself a derived quantity, not
a supplied verdict. Then the interval and the tolerance count,
since a point prediction can land close while the stated interval
misses far more often than its nominal coverage allows. Then the
squared error totals and the in-sample comparison, since
degradation from the calibration fit is the arithmetic signature
of a model that was tuned to the records it already saw. Finally
robustness: an alternative-sample error and a worst-case error,
since a validation that holds at one stated split and reverses at
a neighbouring one has located a boundary, not a result. Each of
these is a conditional statement about supplied numbers. Joined
together in the headline they are the strongest statement this
layer supports: if the split is as stated, the coverage is as
stated, and the tolerance hits are as stated, then the errors,
the improvement, and the degradation must be as derived. Anything
stronger -- that the model will predict the next economy, the next
period, or the next architecture -- is exactly what this stage
does not claim.

**Results.**

* `split_accounting`: unique records are calibration plus test less
  overlap; zero overlap gives unique records as calibration plus
  test, the test share is test over unique records, and the overlap
  rate is zero exactly at zero overlap for positive unique records.
* `output_prediction_error`: the output error is actual less
  predicted output, positive exactly when actual exceeds predicted,
  zero exactly at equality, and within tolerance exactly when it
  lies between minus tolerance and tolerance.
* `benchmark_comparison`: the benchmark output error is actual less
  benchmark prediction; the improvement is benchmark error less
  model error, and the absolute model error ratio
  against the benchmark error is below one exactly when the stated
  absolute model error is below a positive stated absolute benchmark
  error.
* `investment_and_share_prediction`: investment and broad share
  errors are actual less predicted values, with sign and zero forms,
  and the broad share complement error reverses the broad share
  error.
* `downside_loss_prediction`: the downside loss error is actual less
  predicted loss, negative exactly when actual loss is below
  predicted loss; the benchmark loss error and the loss improvement
  split in the same way.
* `interval_coverage`: interval width is upper less lower bound,
  misses are test count less hits, the coverage rate is hits over
  test count, and the coverage residual against nominal coverage is
  zero exactly when the coverage rate equals nominal coverage.
* `tolerance_hit_rate`: the within-tolerance rate is the
  within-tolerance count over the test count, misses against
  tolerance are the test count less that count, and the rate is one
  exactly when every test record is within tolerance at positive
  test count.
* `squared_error_accounting`: mean squared error is the squared
  error total over the test count, the benchmark mean squared error
  likewise, and their difference is the squared error total
  difference over the test count.
* `in_vs_out_sample_degradation`: degradation is out-of-sample mean
  squared error less in-sample mean squared error, positive exactly
  when the out-of-sample value exceeds the in-sample value, and the
  degradation ratio exceeds one exactly at positive in-sample error
  below the out-of-sample error.
* `robustness_and_shift`: the alternative-sample shift is
  alternative error less test error, the worst-case margin is
  worst-case error less test error, and a worst-case error within
  tolerance bounds the test error when the margin is non-negative.
* `sign_and_gap_prediction`: the gap error is actual gap less
  predicted gap; predicted and actual gaps of the same strict sign
  have a positive product, and a zero gap error gives the actual gap
  as the predicted gap.
* `joint_out_of_sample_conditions`: under zero overlap, coverage at
  nominal level, and every test record within tolerance, unique
  records split as calibration plus test, the coverage residual is
  zero, the within-tolerance rate is one, and the output error is
  actual less predicted output.
* `scale_and_units_validation`: scaling actual and predicted output
  by the same factor scales the output error; scaling both by a
  non-zero factor leaves the predicted-to-actual ratio unchanged;
  mean squared error times test count returns the squared error
  total at non-zero test count.
* `out_of_sample_economic_validation` (headline, Milestone 19
  capstone): under zero overlap, nominal coverage, and full
  within-tolerance hits, the split adds up, coverage is at nominal
  level, the tolerance rate is one, the output error and benchmark
  improvement take their stated forms, and degradation is
  out-of-sample less in-sample mean squared error.
* `calibration_test_overlap_NEGATIVE` (NEGATIVE): calibration `120`,
  test `80`, overlap `15` give unique records `185`, not `200`, and
  an overlap rate of `3 / 37` of unique records. Records used for
  calibration are not held out, whatever the errors then say.
* `benchmark_beats_model_NEGATIVE` (NEGATIVE): actual output `1000`,
  model prediction `940`, benchmark prediction `990` give model
  error `60` against benchmark error `10`. Beating a stated
  tolerance is not beating the benchmark.
* `interval_miss_and_coverage_shortfall_NEGATIVE` (NEGATIVE): actual
  output `1100` lies `50` above an interval ending at `1050`, and
  `40` hits in `80` test records give coverage `1 / 2` against
  nominal `9 / 10`, a residual of `-2 / 5`.
* `in_sample_perfection_NEGATIVE` (NEGATIVE): in-sample mean squared
  error `0` with out-of-sample mean squared error `400` gives
  degradation `400`. A perfect fit where the parameters were chosen
  says nothing, by itself, about held-out records.
* `cited_validation_legs`: landed legs cited whole -- settlement
  reading reports alone and enough yes reports being accepted
  (Stage 532); capital income in proportion to ownership and total
  wealth as labour income plus profit (Stage 250); par claims above
  assets leaving a holder short, net-asset-value payment paying
  exactly the assets, and units at a stated value recovering the
  amount raised (`FinancingClaims`).
* `witness_concrete`: total records `200`, calibration `120`, test
  `80`, overlap `0`, unique `200`, test share `2 / 5`; predicted
  output `980`, actual `1000`, error `20`, benchmark prediction
  `940`, benchmark error `60`, improvement `40`; predicted
  investment `240`, actual `250`, error `10`; predicted broad share
  `3 / 5`, actual `11 / 20`, error `-1 / 20`; predicted downside
  loss `70`, actual `60`, error `-10`; interval `950` to `1050`,
  width `100`, hits `72`, misses `8`, coverage `9 / 10` at nominal
  `9 / 10`; within tolerance `68`, rate `17 / 20`; squared error
  total `32000`, mean squared error `400`, benchmark total `288000`,
  benchmark mean `3600`; in-sample mean `100`, degradation `300`,
  ratio `4`; alternative error `24`, shift `4`, worst case `30`,
  margin `10`; predicted gap `50`, actual gap `40`, gap error `-10`.

**Supplied:** calibration, test and overlap counts; tolerance;
predicted, actual and benchmark values for output, investment,
broad share and downside loss; interval bounds, hit count and
nominal coverage; within-tolerance count; squared error totals for
model and benchmark and the in-sample mean squared error;
alternative-sample and worst-case errors; and predicted and actual
architecture gaps. No dataset is supplied or claimed in hand; these
are the counts, predictions and actual values a validation exercise
would have to report, at whatever values it reports them.
**Derived:** unique records, test share and overlap rate; prediction
errors and benchmark improvements; interval width, misses, coverage
rate and residual; within-tolerance rate; mean squared errors and
their difference; degradation and its ratio; robustness shift and
worst-case margin; gap error; and all four NEGATIVEs.

**Built on.** `EvidenceInterface` (Stage 532),
`OwnershipDistribution` (Stage 250), `FinancingClaims`, cited as
proved there, not re-derived. Neighbouring Milestone 19 stages
1407--1410 are prose-cited only, not imported.

**Status: PARTIAL.** The one-split, stated-prediction validation
arithmetic is complete as stated and closes Milestone 19 as a
checked set of conditional statements. Not yet joined: any dataset
or held-out sample (1409); the observable implications behind the
predictions (1407); identification or calibration of the parameters
behind the predictions (1408); the matched architecture comparison
whose gap is predicted here (1410); sampling variation, standard
errors, or any probability model for the errors; multiple splits,
rolling origins, or regime change between calibration and test
periods; causal attribution of any error to a model feature; join
to landed GE.

**Not claimed.** No data are in hand and none are claimed; supplied
numbers are not predictions or outcomes of any real model or
economy, estimates, or forecasts; a small stated error is not
evidence a model predicts well anywhere; zero stated overlap is not
a proof that real record sets are disjoint or that no information
leaked through feature construction, tuning, or repeated testing;
coverage at nominal level at supplied counts is not calibrated
uncertainty; beating a stated benchmark at supplied numbers is not
superiority over conventional models; no number about any real
country, sector, firm or household. -/

namespace OutOfSampleEconomicValidation

noncomputable section

/-- One stated calibration/test split with stated predictions, actual values and benchmark
predictions. Each field on its own line with its own type. -/
structure ValidationSystem where
  calibrationCount : ℝ
  testCount : ℝ
  overlapCount : ℝ
  tolerance : ℝ
  predictedOutput : ℝ
  actualOutput : ℝ
  benchmarkPredictedOutput : ℝ
  predictedInvestment : ℝ
  actualInvestment : ℝ
  benchmarkPredictedInvestment : ℝ
  predictedBroadShare : ℝ
  actualBroadShare : ℝ
  predictedDownsideLoss : ℝ
  actualDownsideLoss : ℝ
  benchmarkPredictedDownsideLoss : ℝ
  intervalLower : ℝ
  intervalUpper : ℝ
  intervalHits : ℝ
  nominalCoverage : ℝ
  withinToleranceCount : ℝ
  squaredErrorTotal : ℝ
  benchmarkSquaredErrorTotal : ℝ
  inSampleMeanSquaredError : ℝ
  alternativeSampleError : ℝ
  worstCaseError : ℝ
  predictedGap : ℝ
  actualGap : ℝ

#print axioms OutOfSampleEconomicValidation.ValidationSystem

/-- Difference of a stated value against a reference value. -/
def differenceOf (stated : ℝ) (reference : ℝ) : ℝ := stated - reference

#print axioms OutOfSampleEconomicValidation.differenceOf

/-- One stated value as a ratio of another. -/
def ratioOf (part : ℝ) (whole : ℝ) : ℝ := part / whole

#print axioms OutOfSampleEconomicValidation.ratioOf

/-- Prediction error: actual less predicted. -/
def errorOf (actual : ℝ) (predicted : ℝ) : ℝ := differenceOf actual predicted

#print axioms OutOfSampleEconomicValidation.errorOf

/-- Unique records across the calibration and test counts. -/
def uniqueRecords (s : ValidationSystem) : ℝ :=
  s.calibrationCount + s.testCount - s.overlapCount

#print axioms OutOfSampleEconomicValidation.uniqueRecords

/-- Output prediction error. -/
def outputError (s : ValidationSystem) : ℝ :=
  errorOf s.actualOutput s.predictedOutput

#print axioms OutOfSampleEconomicValidation.outputError

/-- Benchmark output prediction error. -/
def benchmarkOutputError (s : ValidationSystem) : ℝ :=
  errorOf s.actualOutput s.benchmarkPredictedOutput

#print axioms OutOfSampleEconomicValidation.benchmarkOutputError

/-- Interval width: upper less lower bound. -/
def intervalWidth (s : ValidationSystem) : ℝ :=
  differenceOf s.intervalUpper s.intervalLower

#print axioms OutOfSampleEconomicValidation.intervalWidth

/-- Coverage rate: interval hits over test count. -/
def coverageRate (s : ValidationSystem) : ℝ :=
  ratioOf s.intervalHits s.testCount

#print axioms OutOfSampleEconomicValidation.coverageRate

/-- Within-tolerance rate over the test count. -/
def withinToleranceRate (s : ValidationSystem) : ℝ :=
  ratioOf s.withinToleranceCount s.testCount

#print axioms OutOfSampleEconomicValidation.withinToleranceRate

/-- Mean squared error over the test count. -/
def meanSquaredError (s : ValidationSystem) : ℝ :=
  ratioOf s.squaredErrorTotal s.testCount

#print axioms OutOfSampleEconomicValidation.meanSquaredError

/-- Benchmark mean squared error over the test count. -/
def benchmarkMeanSquaredError (s : ValidationSystem) : ℝ :=
  ratioOf s.benchmarkSquaredErrorTotal s.testCount

#print axioms OutOfSampleEconomicValidation.benchmarkMeanSquaredError

/-- Degradation: out-of-sample less in-sample mean squared error. -/
def degradation (s : ValidationSystem) : ℝ :=
  differenceOf (meanSquaredError s) s.inSampleMeanSquaredError

#print axioms OutOfSampleEconomicValidation.degradation

/-- The concrete witness system. -/
def witnessSystem : ValidationSystem where
  calibrationCount := 120
  testCount := 80
  overlapCount := 0
  tolerance := 25
  predictedOutput := 980
  actualOutput := 1000
  benchmarkPredictedOutput := 940
  predictedInvestment := 240
  actualInvestment := 250
  benchmarkPredictedInvestment := 220
  predictedBroadShare := 3 / 5
  actualBroadShare := 11 / 20
  predictedDownsideLoss := 70
  actualDownsideLoss := 60
  benchmarkPredictedDownsideLoss := 100
  intervalLower := 950
  intervalUpper := 1050
  intervalHits := 72
  nominalCoverage := 9 / 10
  withinToleranceCount := 68
  squaredErrorTotal := 32000
  benchmarkSquaredErrorTotal := 288000
  inSampleMeanSquaredError := 100
  alternativeSampleError := 24
  worstCaseError := 30
  predictedGap := 50
  actualGap := 40

#print axioms OutOfSampleEconomicValidation.witnessSystem

/-- **Split accounting.** Unique records are calibration plus test less overlap; zero
overlap gives the split adding up, and the overlap rate is zero exactly at zero overlap
for positive unique records. -/
theorem split_accounting (s : ValidationSystem) :
    (uniqueRecords s = s.calibrationCount + s.testCount - s.overlapCount) ∧
    (s.overlapCount = 0 →
      uniqueRecords s = s.calibrationCount + s.testCount) ∧
    (ratioOf s.testCount (uniqueRecords s) =
      s.testCount / uniqueRecords s) ∧
    (0 < uniqueRecords s →
      (ratioOf s.overlapCount (uniqueRecords s) = 0 ↔
        s.overlapCount = 0)) ∧
    (uniqueRecords s + s.overlapCount =
      s.calibrationCount + s.testCount) ∧
    (∀ (extra : ℝ), uniqueRecords s + extra =
      s.calibrationCount + s.testCount - s.overlapCount + extra) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  · intro hoverlap
    unfold uniqueRecords
    rw [hoverlap]
    ring
  · intro hunique
    unfold ratioOf
    constructor
    · intro hzero
      rcases (div_eq_zero_iff).1 hzero with hnum | hden
      · exact hnum
      · exact absurd hden (ne_of_gt hunique)
    · intro hoverlap
      rw [hoverlap]
      exact zero_div (uniqueRecords s)
  · unfold uniqueRecords
    ring
  · intro extra
    unfold uniqueRecords
    ring

#print axioms OutOfSampleEconomicValidation.split_accounting

/-- **Output prediction error.** The output error is actual less predicted output,
positive exactly when actual exceeds predicted, zero exactly at equality, and within
tolerance exactly in its band. -/
theorem output_prediction_error (s : ValidationSystem) :
    (outputError s = s.actualOutput - s.predictedOutput) ∧
    (0 < outputError s ↔ s.predictedOutput < s.actualOutput) ∧
    (outputError s = 0 ↔ s.actualOutput = s.predictedOutput) ∧
    (|outputError s| ≤ s.tolerance ↔
      -s.tolerance ≤ outputError s ∧ outputError s ≤ s.tolerance) ∧
    (s.tolerance < |outputError s| ↔
      outputError s < -s.tolerance ∨ s.tolerance < outputError s) ∧
    (s.actualOutput = s.predictedOutput + outputError s) := by
  refine ⟨rfl, ?_, ?_, abs_le, ?_, ?_⟩
  · unfold outputError errorOf differenceOf
    constructor <;> intro h <;> linarith
  · unfold outputError errorOf differenceOf
    constructor <;> intro h <;> linarith
  · constructor
    · intro h
      rw [lt_abs] at h
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · intro h
      rw [lt_abs]
      rcases h with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl h
  · unfold outputError errorOf differenceOf
    ring

#print axioms OutOfSampleEconomicValidation.output_prediction_error

/-- **Benchmark comparison.** The benchmark output error is actual less benchmark
prediction; the improvement is benchmark error less model error, and the absolute error
ratio is below one exactly when the absolute model error is below a positive absolute
benchmark error. -/
theorem benchmark_comparison (s : ValidationSystem) :
    (benchmarkOutputError s =
      s.actualOutput - s.benchmarkPredictedOutput) ∧
    (benchmarkOutputError s - outputError s =
      s.predictedOutput - s.benchmarkPredictedOutput) ∧
    (0 < benchmarkOutputError s - outputError s ↔
      s.benchmarkPredictedOutput < s.predictedOutput) ∧
    (0 < |benchmarkOutputError s| →
      (ratioOf |outputError s| |benchmarkOutputError s| < 1 ↔
        |outputError s| < |benchmarkOutputError s|)) ∧
    (outputError s = benchmarkOutputError s →
      s.predictedOutput = s.benchmarkPredictedOutput) ∧
    (∀ (extra : ℝ), errorOf (s.actualOutput + extra)
        (s.predictedOutput + extra) = outputError s) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold benchmarkOutputError outputError errorOf differenceOf
    ring
  · unfold benchmarkOutputError outputError errorOf differenceOf
    constructor <;> intro h <;> linarith
  · intro hbenchmark
    unfold ratioOf
    rw [div_lt_one hbenchmark]
  · intro hequal
    unfold benchmarkOutputError outputError errorOf differenceOf at hequal
    linarith
  · intro extra
    unfold outputError errorOf differenceOf
    ring

#print axioms OutOfSampleEconomicValidation.benchmark_comparison

/-- **Investment and broad share prediction.** Investment and broad share errors are
actual less predicted values with sign and zero forms; the broad share complement error
reverses the broad share error, and the benchmark investment error splits likewise. -/
theorem investment_and_share_prediction (s : ValidationSystem) :
    (errorOf s.actualInvestment s.predictedInvestment =
      s.actualInvestment - s.predictedInvestment) ∧
    (0 < errorOf s.actualInvestment s.predictedInvestment ↔
      s.predictedInvestment < s.actualInvestment) ∧
    (errorOf s.actualBroadShare s.predictedBroadShare = 0 ↔
      s.actualBroadShare = s.predictedBroadShare) ∧
    ((1 - s.actualBroadShare) - (1 - s.predictedBroadShare) =
      -errorOf s.actualBroadShare s.predictedBroadShare) ∧
    (errorOf s.actualInvestment s.benchmarkPredictedInvestment -
        errorOf s.actualInvestment s.predictedInvestment =
      s.predictedInvestment - s.benchmarkPredictedInvestment) ∧
    (s.actualBroadShare = s.predictedBroadShare +
      errorOf s.actualBroadShare s.predictedBroadShare) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold errorOf differenceOf
    constructor <;> intro h <;> linarith
  · unfold errorOf differenceOf
    constructor <;> intro h <;> linarith
  · unfold errorOf differenceOf
    ring
  · unfold errorOf differenceOf
    ring
  · unfold errorOf differenceOf
    ring

#print axioms OutOfSampleEconomicValidation.investment_and_share_prediction

/-- **Downside loss prediction.** The downside loss error is actual less predicted loss,
negative exactly when actual loss is below predicted loss; the benchmark loss error and
the loss improvement take the same forms. -/
theorem downside_loss_prediction (s : ValidationSystem) :
    (errorOf s.actualDownsideLoss s.predictedDownsideLoss =
      s.actualDownsideLoss - s.predictedDownsideLoss) ∧
    (errorOf s.actualDownsideLoss s.predictedDownsideLoss < 0 ↔
      s.actualDownsideLoss < s.predictedDownsideLoss) ∧
    (errorOf s.actualDownsideLoss s.predictedDownsideLoss = 0 ↔
      s.actualDownsideLoss = s.predictedDownsideLoss) ∧
    (errorOf s.actualDownsideLoss s.benchmarkPredictedDownsideLoss -
        errorOf s.actualDownsideLoss s.predictedDownsideLoss =
      s.predictedDownsideLoss - s.benchmarkPredictedDownsideLoss) ∧
    (s.predictedDownsideLoss = s.actualDownsideLoss -
      errorOf s.actualDownsideLoss s.predictedDownsideLoss) ∧
    (∀ (extra : ℝ), errorOf s.actualDownsideLoss
        (s.predictedDownsideLoss + extra) =
        errorOf s.actualDownsideLoss s.predictedDownsideLoss - extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold errorOf differenceOf
    constructor <;> intro h <;> linarith
  · unfold errorOf differenceOf
    constructor <;> intro h <;> linarith
  · unfold errorOf differenceOf
    ring
  · unfold errorOf differenceOf
    ring
  · intro extra
    unfold errorOf differenceOf
    ring

#print axioms OutOfSampleEconomicValidation.downside_loss_prediction

/-- **Interval coverage.** Interval width is upper less lower bound, misses are test
count less hits, the coverage rate is hits over test count, and the coverage residual
is zero exactly at nominal coverage. -/
theorem interval_coverage (s : ValidationSystem) :
    (intervalWidth s = s.intervalUpper - s.intervalLower) ∧
    (s.testCount - s.intervalHits + s.intervalHits = s.testCount) ∧
    (coverageRate s = s.intervalHits / s.testCount) ∧
    (coverageRate s - s.nominalCoverage = 0 ↔
      coverageRate s = s.nominalCoverage) ∧
    (s.testCount ≠ 0 → coverageRate s * s.testCount = s.intervalHits) ∧
    (s.intervalLower ≤ s.actualOutput → s.actualOutput ≤ s.intervalUpper →
      s.actualOutput - s.intervalLower ≤ intervalWidth s) := by
  refine ⟨rfl, by ring, rfl, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro htest
    unfold coverageRate ratioOf
    exact div_mul_cancel₀ s.intervalHits htest
  · intro hlower hupper
    unfold intervalWidth differenceOf
    linarith

#print axioms OutOfSampleEconomicValidation.interval_coverage

/-- **Tolerance hit rate.** The within-tolerance rate is the within-tolerance count
over the test count; it is one exactly when every test record is within tolerance at
positive test count, and misses against tolerance complete the count. -/
theorem tolerance_hit_rate (s : ValidationSystem) :
    (withinToleranceRate s = s.withinToleranceCount / s.testCount) ∧
    (s.testCount - s.withinToleranceCount + s.withinToleranceCount =
      s.testCount) ∧
    (0 < s.testCount → (withinToleranceRate s = 1 ↔
      s.withinToleranceCount = s.testCount)) ∧
    (0 < s.testCount → s.withinToleranceCount ≤ s.testCount →
      withinToleranceRate s ≤ 1) ∧
    (s.testCount ≠ 0 →
      withinToleranceRate s * s.testCount = s.withinToleranceCount) ∧
    (s.withinToleranceCount - s.testCount =
      -(s.testCount - s.withinToleranceCount)) := by
  refine ⟨rfl, by ring, ?_, ?_, ?_, ?_⟩
  · intro htest
    unfold withinToleranceRate ratioOf
    constructor
    · intro hone
      have hmul : s.withinToleranceCount / s.testCount * s.testCount =
          1 * s.testCount := by rw [hone]
      rw [div_mul_cancel₀ s.withinToleranceCount (ne_of_gt htest)] at hmul
      linarith
    · intro hcount
      rw [hcount]
      exact div_self (ne_of_gt htest)
  · intro htest hcount
    unfold withinToleranceRate ratioOf
    rw [div_le_one htest]
    exact hcount
  · intro htest
    unfold withinToleranceRate ratioOf
    exact div_mul_cancel₀ s.withinToleranceCount htest
  · ring

#print axioms OutOfSampleEconomicValidation.tolerance_hit_rate

/-- **Squared error accounting.** Mean squared error is the squared error total over
the test count, the benchmark mean squared error likewise, and their difference is the
squared error total difference over the test count. -/
theorem squared_error_accounting (s : ValidationSystem) :
    (meanSquaredError s = s.squaredErrorTotal / s.testCount) ∧
    (benchmarkMeanSquaredError s =
      s.benchmarkSquaredErrorTotal / s.testCount) ∧
    (benchmarkMeanSquaredError s - meanSquaredError s =
      (s.benchmarkSquaredErrorTotal - s.squaredErrorTotal) /
        s.testCount) ∧
    (s.testCount ≠ 0 →
      meanSquaredError s * s.testCount = s.squaredErrorTotal) ∧
    (0 < s.testCount → 0 ≤ s.squaredErrorTotal →
      0 ≤ meanSquaredError s) ∧
    (∀ (extra : ℝ), ratioOf (s.squaredErrorTotal + extra) s.testCount =
      meanSquaredError s + ratioOf extra s.testCount) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold benchmarkMeanSquaredError meanSquaredError ratioOf
    rw [sub_div]
  · intro htest
    unfold meanSquaredError ratioOf
    exact div_mul_cancel₀ s.squaredErrorTotal htest
  · intro htest htotal
    unfold meanSquaredError ratioOf
    exact div_nonneg htotal (le_of_lt htest)
  · intro extra
    unfold meanSquaredError ratioOf
    rw [add_div]

#print axioms OutOfSampleEconomicValidation.squared_error_accounting

/-- **In-sample against out-of-sample degradation.** Degradation is out-of-sample less
in-sample mean squared error, positive exactly when the out-of-sample value exceeds
the in-sample value, with the ratio form at positive in-sample error. -/
theorem in_vs_out_sample_degradation (s : ValidationSystem) :
    (degradation s =
      meanSquaredError s - s.inSampleMeanSquaredError) ∧
    (0 < degradation s ↔
      s.inSampleMeanSquaredError < meanSquaredError s) ∧
    (degradation s = 0 ↔
      meanSquaredError s = s.inSampleMeanSquaredError) ∧
    (0 < s.inSampleMeanSquaredError →
      (1 < ratioOf (meanSquaredError s) s.inSampleMeanSquaredError ↔
        s.inSampleMeanSquaredError < meanSquaredError s)) ∧
    (meanSquaredError s = s.inSampleMeanSquaredError + degradation s) ∧
    (∀ (extra : ℝ), differenceOf (meanSquaredError s + extra)
        s.inSampleMeanSquaredError = degradation s + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold degradation differenceOf
    constructor <;> intro h <;> linarith
  · unfold degradation differenceOf
    constructor <;> intro h <;> linarith
  · intro hin
    unfold ratioOf
    rw [one_lt_div hin]
  · unfold degradation differenceOf
    ring
  · intro extra
    unfold degradation differenceOf
    ring

#print axioms OutOfSampleEconomicValidation.in_vs_out_sample_degradation

/-- **Robustness and shift.** The alternative-sample shift is alternative error less
test error, the worst-case margin is worst-case error less test error, and a worst-case
error within tolerance bounds the test error when the margin is non-negative. -/
theorem robustness_and_shift (s : ValidationSystem) :
    (s.alternativeSampleError - outputError s =
      differenceOf s.alternativeSampleError (outputError s)) ∧
    (0 < s.alternativeSampleError - outputError s ↔
      outputError s < s.alternativeSampleError) ∧
    (0 ≤ s.worstCaseError - outputError s →
      s.worstCaseError ≤ s.tolerance → outputError s ≤ s.tolerance) ∧
    (s.worstCaseError - outputError s = 0 ↔
      s.worstCaseError = outputError s) ∧
    (s.alternativeSampleError = outputError s +
      (s.alternativeSampleError - outputError s)) ∧
    (∀ (extra : ℝ), (s.alternativeSampleError + extra) - outputError s =
      (s.alternativeSampleError - outputError s) + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, by ring, ?_⟩
  · constructor <;> intro h <;> linarith
  · intro hmargin hworst
    linarith
  · constructor <;> intro h <;> linarith
  · intro extra
    ring

#print axioms OutOfSampleEconomicValidation.robustness_and_shift

/-- **Sign and gap prediction.** The gap error is actual gap less predicted gap;
predicted and actual gaps of the same strict sign have a positive product, opposite
strict signs a negative product, and a zero gap error gives equality. -/
theorem sign_and_gap_prediction (s : ValidationSystem) :
    (errorOf s.actualGap s.predictedGap =
      s.actualGap - s.predictedGap) ∧
    (errorOf s.actualGap s.predictedGap = 0 ↔
      s.actualGap = s.predictedGap) ∧
    (0 < s.predictedGap → 0 < s.actualGap →
      0 < s.predictedGap * s.actualGap) ∧
    (0 < s.predictedGap → s.actualGap < 0 →
      s.predictedGap * s.actualGap < 0) ∧
    (s.actualGap = s.predictedGap +
      errorOf s.actualGap s.predictedGap) ∧
    (0 < errorOf s.actualGap s.predictedGap ↔
      s.predictedGap < s.actualGap) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold errorOf differenceOf
    constructor <;> intro h <;> linarith
  · intro hpredicted hactual
    exact mul_pos hpredicted hactual
  · intro hpredicted hactual
    exact mul_neg_of_pos_of_neg hpredicted hactual
  · unfold errorOf differenceOf
    ring
  · unfold errorOf differenceOf
    constructor <;> intro h <;> linarith

#print axioms OutOfSampleEconomicValidation.sign_and_gap_prediction

/-- **Joint out-of-sample conditions.** Under zero overlap, coverage at nominal level,
and every test record within tolerance, the split adds up, the coverage residual is
zero, the within-tolerance rate is one, and the output error takes its stated form. -/
theorem joint_out_of_sample_conditions (s : ValidationSystem) :
    (s.overlapCount = 0 → coverageRate s = s.nominalCoverage →
      s.withinToleranceCount = s.testCount → 0 < s.testCount →
      (uniqueRecords s = s.calibrationCount + s.testCount) ∧
      (coverageRate s - s.nominalCoverage = 0) ∧
      (withinToleranceRate s = 1) ∧
      (outputError s = s.actualOutput - s.predictedOutput) ∧
      (s.testCount - s.intervalHits + s.intervalHits = s.testCount)) ∧
    (s.overlapCount = 0 →
      uniqueRecords s = s.calibrationCount + s.testCount) ∧
    (coverageRate s = s.nominalCoverage →
      coverageRate s - s.nominalCoverage = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hoverlap hcoverage hwithin htest
    have hrate : withinToleranceRate s = 1 :=
      ((tolerance_hit_rate s).2.2.1 htest).2 hwithin
    refine ⟨(split_accounting s).2.1 hoverlap, by linarith, hrate, rfl,
      by ring⟩
  · intro hoverlap
    exact (split_accounting s).2.1 hoverlap
  · intro hcoverage
    linarith

#print axioms OutOfSampleEconomicValidation.joint_out_of_sample_conditions

/-- **Scale and units for validation.** Scaling actual and predicted output by the same
factor scales the output error; scaling both by a non-zero factor leaves their ratio
unchanged; mean squared error times test count returns the squared error total. -/
theorem scale_and_units_validation (s : ValidationSystem) :
    (∀ (factor : ℝ), errorOf (factor * s.actualOutput)
        (factor * s.predictedOutput) = factor * outputError s) ∧
    (∀ (factor : ℝ), factor ≠ 0 →
      ratioOf (factor * s.predictedOutput) (factor * s.actualOutput) =
        ratioOf s.predictedOutput s.actualOutput) ∧
    (s.testCount ≠ 0 →
      meanSquaredError s * s.testCount = s.squaredErrorTotal) ∧
    (∀ (factor : ℝ), intervalWidth s * factor =
      (s.intervalUpper - s.intervalLower) * factor) ∧
    (∀ (factor : ℝ), differenceOf (factor * s.actualGap)
        (factor * s.predictedGap) =
        factor * errorOf s.actualGap s.predictedGap) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro factor
    unfold outputError errorOf differenceOf
    ring
  · intro factor hfactor
    unfold ratioOf
    exact mul_div_mul_left s.predictedOutput s.actualOutput hfactor
  · intro htest
    exact (squared_error_accounting s).2.2.2.1 htest
  · intro factor
    unfold intervalWidth differenceOf
    ring
  · intro factor
    unfold errorOf differenceOf
    ring

#print axioms OutOfSampleEconomicValidation.scale_and_units_validation

/-- **Headline: out-of-sample economic validation, Milestone 19 capstone.** Under zero
overlap, nominal coverage, and full within-tolerance hits, the split adds up, coverage
is at nominal level, the tolerance rate is one, the output error and benchmark
improvement take their stated forms, and degradation is out-of-sample less in-sample
mean squared error. -/
theorem out_of_sample_economic_validation (s : ValidationSystem) :
    (s.overlapCount = 0 → coverageRate s = s.nominalCoverage →
      s.withinToleranceCount = s.testCount → 0 < s.testCount →
      (uniqueRecords s = s.calibrationCount + s.testCount) ∧
      (coverageRate s - s.nominalCoverage = 0) ∧
      (withinToleranceRate s = 1) ∧
      (outputError s = s.actualOutput - s.predictedOutput) ∧
      (benchmarkOutputError s - outputError s =
        s.predictedOutput - s.benchmarkPredictedOutput) ∧
      (degradation s =
        meanSquaredError s - s.inSampleMeanSquaredError) ∧
      (errorOf s.actualGap s.predictedGap =
        s.actualGap - s.predictedGap)) ∧
    (0 < outputError s ↔ s.predictedOutput < s.actualOutput) ∧
    (0 < degradation s ↔
      s.inSampleMeanSquaredError < meanSquaredError s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hoverlap hcoverage hwithin htest
    have hjoint := (joint_out_of_sample_conditions s).1 hoverlap hcoverage
      hwithin htest
    refine ⟨hjoint.1, hjoint.2.1, hjoint.2.2.1, hjoint.2.2.2.1,
      (benchmark_comparison s).2.1, rfl, rfl⟩
  · exact (output_prediction_error s).2.1
  · exact (in_vs_out_sample_degradation s).2.1

#print axioms OutOfSampleEconomicValidation.out_of_sample_economic_validation

/-- **NEGATIVE: calibration/test overlap.** Calibration `120`, test `80`, overlap `15`:
unique records `185`, not `200`, overlap rate `3 / 37` of unique records. -/
theorem calibration_test_overlap_NEGATIVE :
    ((120 : ℝ) + 80 - 15 = 185) ∧ ((185 : ℝ) ≠ 200) ∧
    (ratioOf 15 185 = 3 / 37) ∧ ((200 : ℝ) - 185 = 15) ∧
    (∀ (calibration : ℝ), ∀ (test : ℝ), ∀ (overlap : ℝ),
      0 < overlap → calibration + test - overlap <
        calibration + test) := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · norm_num [ratioOf]
  · intro calibration test overlap hoverlap
    linarith

#print axioms OutOfSampleEconomicValidation.calibration_test_overlap_NEGATIVE

/-- **NEGATIVE: benchmark beats model.** Actual output `1000`, model prediction `940`,
benchmark prediction `990`: model error `60`, benchmark error `10`, improvement `-50`. -/
theorem benchmark_beats_model_NEGATIVE :
    (errorOf 1000 940 = 60) ∧ (errorOf 1000 990 = 10) ∧
    (errorOf 1000 990 - errorOf 1000 940 = -50) ∧
    ((10 : ℝ) < 60) ∧
    (∀ (actual : ℝ), ∀ (model : ℝ), ∀ (benchmark : ℝ),
      errorOf actual benchmark - errorOf actual model =
        model - benchmark) := by
  refine ⟨?_, ?_, ?_, by norm_num, ?_⟩
  · norm_num [errorOf, differenceOf]
  · norm_num [errorOf, differenceOf]
  · norm_num [errorOf, differenceOf]
  · intro actual model benchmark
    unfold errorOf differenceOf
    ring

#print axioms OutOfSampleEconomicValidation.benchmark_beats_model_NEGATIVE

/-- **NEGATIVE: interval miss and coverage shortfall.** Actual output `1100` lies `50`
above an interval ending at `1050`; `40` hits in `80` test records give coverage
`1 / 2` against nominal `9 / 10`, residual `-2 / 5`. -/
theorem interval_miss_and_coverage_shortfall_NEGATIVE :
    ((1100 : ℝ) - 1050 = 50) ∧ (¬ ((1100 : ℝ) ≤ 1050)) ∧
    (ratioOf 40 80 = 1 / 2) ∧ (ratioOf 40 80 - 9 / 10 = -2 / 5) ∧
    (∀ (actual : ℝ), ∀ (upper : ℝ), upper < actual →
      ¬ (actual ≤ upper)) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · norm_num [ratioOf]
  · norm_num [ratioOf]
  · intro actual upper hupper hle
    linarith

#print axioms OutOfSampleEconomicValidation.interval_miss_and_coverage_shortfall_NEGATIVE

/-- **NEGATIVE: in-sample perfection.** In-sample mean squared error `0` with
out-of-sample mean squared error `400`: degradation `400`, and the ratio form has no
positive in-sample denominator to stand on. -/
theorem in_sample_perfection_NEGATIVE :
    (differenceOf 400 0 = 400) ∧ ((0 : ℝ) < 400) ∧
    (¬ ((0 : ℝ) < 0)) ∧ (ratioOf 400 0 = 0) ∧
    (∀ (outSample : ℝ), 0 < outSample →
      differenceOf outSample 0 = outSample) := by
  refine ⟨?_, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [differenceOf]
  · norm_num [ratioOf]
  · intro outSample hout
    unfold differenceOf
    ring

#print axioms OutOfSampleEconomicValidation.in_sample_perfection_NEGATIVE

/-- **Cited landed legs.** Settlement reading reports alone and enough yes reports
being accepted; capital income in proportion to ownership and total wealth as labour
income plus profit; par claims above assets leaving a holder short, net-asset-value
payment paying exactly the assets, and units at a stated value recovering the amount
raised. -/
theorem cited_validation_legs :
    (∀ {A : Type*} [Fintype A] {W : Type*} (report : W → A → Bool)
      (k : ℕ) {w₁ : W} {w₂ : W}, report w₁ = report w₂ →
      EvidenceInterface.accept k (report w₁) =
        EvidenceInterface.accept k (report w₂)) ∧
    (∀ {A : Type*} [Fintype A] {k : ℕ} {r : A → Bool},
      k ≤ EvidenceInterface.yes r →
        EvidenceInterface.accept k r = true) ∧
    (∀ {H : Type*} [Fintype H] (θ : H → ℝ) (π : ℝ), π ≠ 0 →
      (∑ h, θ h = 1) → ∀ (h : H), θ h * π / ∑ k, θ k * π = θ h) ∧
    (∀ {H : Type*} [Fintype H] (L : H → ℝ) (θ : H → ℝ) (π : ℝ),
      (∑ h, θ h = 1) →
        ∑ h, OwnershipDistribution.wealth L θ π h = (∑ h, L h) + π) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (pay : ι → ℝ) (A : ℝ),
      (∑ i ∈ s, pay i) ≤ A → A < (∑ i ∈ s, D i) → ∃ i ∈ s, pay i < D i) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (A : ℝ),
      0 < ∑ i ∈ s, D i → ∑ i ∈ s, A * D i / ∑ j ∈ s, D j = A) ∧
    (∀ {m : ℝ}, ∀ {v : ℝ}, 0 < v → (m / v) * v = m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A _inst W report k w₁ w₂ hreport
    exact @EvidenceInterface.reads_only_reports A _inst W report k w₁ w₂
      hreport
  · intro A _inst k r hk
    exact @EvidenceInterface.false_reports_settle A _inst k r hk
  · intro H _inst θ π hπ hθ h
    exact @OwnershipDistribution.capital_income_share H _inst θ π hπ hθ h
  · intro H _inst L θ π hθ
    exact @OwnershipDistribution.total_wealth H _inst L θ π hθ
  · intro ι s D pay A hpay hshort
    exact FinancingClaims.par_trilemma (ι := ι) s D pay A hpay hshort
  · intro ι s D A hD
    exact FinancingClaims.nav_total (ι := ι) s D A hD
  · intro m v hv
    exact FinancingClaims.units_value (m := m) (v := v) hv

#print axioms OutOfSampleEconomicValidation.cited_validation_legs

/-- **Concrete witness.** Calibration `120`, test `80`, overlap `0`, unique `200`;
output error `20`, benchmark error `60`; investment error `10`; broad share error
`-1 / 20`; downside loss error `-10`; interval width `100`, coverage `9 / 10`;
within-tolerance rate `17 / 20`; mean squared error `400`, benchmark `3600`;
degradation `300`; alternative shift `4`, worst-case margin `10`; gap error `-10`. -/
theorem witness_concrete :
    (uniqueRecords witnessSystem = 200) ∧
    (ratioOf witnessSystem.testCount (uniqueRecords witnessSystem) =
      2 / 5) ∧
    (outputError witnessSystem = 20) ∧
    (benchmarkOutputError witnessSystem = 60) ∧
    (benchmarkOutputError witnessSystem - outputError witnessSystem =
      40) ∧
    (errorOf witnessSystem.actualInvestment
      witnessSystem.predictedInvestment = 10) ∧
    (errorOf witnessSystem.actualBroadShare
      witnessSystem.predictedBroadShare = -1 / 20) ∧
    (errorOf witnessSystem.actualDownsideLoss
      witnessSystem.predictedDownsideLoss = -10) ∧
    (intervalWidth witnessSystem = 100) ∧
    (coverageRate witnessSystem = 9 / 10) ∧
    (coverageRate witnessSystem - witnessSystem.nominalCoverage = 0) ∧
    (withinToleranceRate witnessSystem = 17 / 20) ∧
    (meanSquaredError witnessSystem = 400) ∧
    (benchmarkMeanSquaredError witnessSystem = 3600) ∧
    (degradation witnessSystem = 300) ∧
    (ratioOf (meanSquaredError witnessSystem)
      witnessSystem.inSampleMeanSquaredError = 4) ∧
    (witnessSystem.alternativeSampleError - outputError witnessSystem =
      4) ∧
    (witnessSystem.worstCaseError - outputError witnessSystem = 10) ∧
    (errorOf witnessSystem.actualGap witnessSystem.predictedGap =
      -10) ∧
    (witnessSystem.testCount - witnessSystem.intervalHits = 8) ∧
    (|outputError witnessSystem| ≤ witnessSystem.tolerance) ∧
    (witnessSystem.overlapCount = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [uniqueRecords, ratioOf,
      outputError, benchmarkOutputError, errorOf, intervalWidth,
      coverageRate, withinToleranceRate, meanSquaredError,
      benchmarkMeanSquaredError, degradation, differenceOf,
      witnessSystem]

#print axioms OutOfSampleEconomicValidation.witness_concrete

end

end OutOfSampleEconomicValidation
