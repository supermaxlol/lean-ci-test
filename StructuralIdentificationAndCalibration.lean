/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ReserveChoice
import FinancingClaims
import EndogenousMoney

/-!
# Structural identification and calibration (Stage 1408)

Roadmap 1367--1416, Milestone 19 (1407--1411), Stage 1408: identification
of parameters, estimation and calibration methodology. The landed base
already has the pieces separately: reserve cover holds exactly when
capacity reaches the largest claim, and the covering pair with the largest
payout has capacity exactly at that claim and no other covering capacity
(`ReserveChoice.covers_iff`, `best_worst_case`, Stage 829); units issued at
a stated value recover exactly the amount raised, and payment at net asset
value pays out exactly the assets (`FinancingClaims.units_value`,
`nav_total`); and money's price return and the real wealth identity are
derived, not assumed (`EndogenousMoney.price_return`, `cons_id`). The
neighbouring Milestone 19 stages state the rest of the empirical programme
in prose for this stage: the observable implications to be taken to data
(1407), the evidence dataset (1409), matched comparison of financial
architectures (1410), and out-of-sample validation (1411). What no landed
stage joins is the identification question stated before any data are
consulted: given supplied parameters, candidate parameters, a scale, an
observed moment, a target moment with a stated tolerance, a moment weight,
a prior value, sum and difference moments, a third moment, parameter bounds
and a normalisation factor, which parameters a moment determines and which
it cannot, what a calibration residual and its loss are, when a candidate
calibration is within tolerance of its target, and exactly where the
boundaries lie -- two parameter pairs with the same product, one moment for
two parameters, a zero scale that identifies nothing, and a calibration
miss outside tolerance. This stage builds that join.

The restricted layer is two parameters and stated moments, with no dataset
in hand and none claimed. A moment here is a supplied number related to the
parameters by a stated equation; identification means the stated equations
determine the parameters uniquely as arithmetic, and calibration means a
candidate parameter pair is compared with a stated target through its
residual and loss. Nothing is estimated from observations, no estimator is
defined, and no parameter value is asserted for any real economy.

**Results.**

* `moment_mapping_and_residual`: the moment of a parameter at a stated
  scale is the parameter times the scale; the calibration residual is the
  candidate moment less the observed moment, zero exactly when they agree,
  and extra candidate parameter moves the residual by the scale times the
  extra amount.
* `single_parameter_identification`: at a non-zero scale, two parameters
  giving the same moment are equal; the parameter is recovered as the
  observed moment over the scale exactly when its moment is the observed
  moment; at a positive scale the moment's sign is the parameter's sign.
* `two_parameter_identification`: sum and difference moments recover the
  two parameters as half their sum and half their difference; two parameter
  pairs with the same sum and difference moments are equal pair by pair.
* `observational_equivalence_boundary`: rescaling one parameter of a
  product up and the other down by the same non-zero factor leaves the
  product moment unchanged, so a product moment alone does not separate
  the pair; the rescaled pair differs from the original at stated values.
* `calibration_loss`: the squared loss of a residual is non-negative, zero
  exactly when the residual is zero, positive exactly when it is not; the
  loss of a residual and of its negative agree, and a larger absolute
  residual at non-negative values gives a larger loss.
* `weighted_moments_and_ordering`: a weighted loss is the weight times the
  squared loss; at a positive weight it is zero exactly when the loss is,
  and it preserves the ordering of two losses; at weight one it is the loss.
* `sensitivity_finite_difference`: the change in a moment between two
  parameter values is the scale times the parameter change; at a positive
  scale a higher parameter gives a higher moment, at a negative scale a
  lower one, and at zero scale the moment does not move.
* `target_and_tolerance_calibration`: the target residual is the candidate
  moment less the target moment; it lies within tolerance exactly when it
  is between minus tolerance and tolerance, and outside exactly when it is
  below minus tolerance or above tolerance.
* `parameter_bounds_and_moments`: a parameter between zero and one at a
  positive scale gives a moment between zero and the scale; a parameter at
  its lower or upper bound gives the bound times the scale; a moment above
  the scale at positive scale rules out a parameter at or below one.
* `overidentification_consistency`: the third-moment residual is the third
  moment less the sum of the two parameters; it is zero exactly when the
  third moment equals that sum, and when the sum moment also holds the
  third moment equals the sum moment exactly at a zero residual.
* `prior_deviation_and_candidate_distance`: the prior deviation is the
  parameter less its prior value, zero exactly at the prior; the candidate
  moment less the parameter moment is the scale times the candidate
  distance.
* `candidate_pair_and_moments`: the candidate pair's sum and difference
  moments differ from the parameter pair's by the sums and differences of
  the candidate distances; a candidate pair matching both moments is the
  parameter pair.
* `joint_identification_conditions`: under a non-zero scale with the
  candidate moment at the observed moment, sum and difference moments
  matching the parameters, and the target residual within tolerance, the
  candidate parameter equals the parameter, the parameters are recovered
  from the sum and difference moments, and the residual is within its band.
* `normalisation_and_scale`: normalising a parameter by a non-zero factor
  and scaling the moment scale by the same factor leaves the moment
  unchanged; the normalised parameter is recovered from the moment at the
  rescaled scale; a prior deviation is the parameter less its prior value,
  zero exactly at the prior.
* `structural_identification_and_calibration` (headline): under the stated
  non-zero-scale, moment-matching and tolerance conditions, the candidate
  parameter is the parameter, both parameters are recovered from sum and
  difference moments, the calibration loss at a zero residual is zero, the
  target residual is within tolerance, and a positive weight preserves the
  loss ordering; a product moment alone does not separate its pair.
* `product_equivalence_NEGATIVE` (NEGATIVE): parameter pairs `2, 6` and
  `3, 4` both give a product moment of `12`, with neither parameter equal
  across the pairs. A product moment identifies the product, not the pair.
* `one_moment_two_parameters_NEGATIVE` (NEGATIVE): pairs `1, 4` and `2, 3`
  both give a sum moment of `5`, with neither parameter equal across the
  pairs. One moment does not identify two parameters.
* `zero_scale_NEGATIVE` (NEGATIVE): at scale `0`, parameters `2 / 5` and
  `3 / 5` both give a moment of `0`. A moment that does not move with the
  parameter identifies nothing about it.
* `calibration_miss_NEGATIVE` (NEGATIVE): a candidate moment of `55`
  against a target of `40` leaves a residual of `15`, outside a tolerance
  of `5` by `10`, with squared loss `225`. A calibration stated with a
  tolerance misses, in this layer, exactly by landing outside it.
* `cited_identification_legs`: landed legs cited whole -- reserve cover
  exactly at capacity reaching the largest claim, with the largest-payout
  covering capacity unique (Stage 829); units at a stated value recovering
  the amount raised and net-asset-value payment paying exactly the assets
  (`FinancingClaims`); money's price return and real wealth identity
  (`EndogenousMoney`).
* `witness_concrete`: parameters `2 / 5` and `1 / 5`, candidate parameters
  the same, scale `100`, candidate and observed moments `40`, calibration
  residual and loss `0`; sum moment `3 / 5`, difference moment `1 / 5`,
  recovered parameters `2 / 5` and `1 / 5`; target moment `40`, tolerance
  `5`, target residual `0`; weight `2`, weighted loss `0`; prior value
  `1 / 2`, prior deviation `-1 / 10`; third moment `3 / 5`, third-moment
  residual `0`; bounds `0` and `1`; normalisation factor `2`, normalised
  parameter `1 / 5`, moment at rescaled scale `40`.

**Supplied:** the two parameters, the two candidate parameters, the scale,
the observed moment, the target moment, the tolerance, the moment weight,
the prior value, the sum, difference and third moments, the parameter
bounds, and the normalisation factor. No dataset is supplied or claimed in
hand; these are the objects an identification argument and a calibration
exercise would have to state, at whatever values they state them.
**Derived:** candidate and parameter moments, calibration and target
residuals, squared and weighted losses, recovered parameters from single,
sum and difference moments, product moments under rescaling, moment
sensitivity to parameter changes, bound moments, the third-moment residual,
the normalised parameter and its moment, the prior deviation, and all four
NEGATIVEs.

**Built on.** `ReserveChoice` (Stage 829), `FinancingClaims`,
`EndogenousMoney`, cited as proved there, not re-derived. Neighbouring
Milestone 19 stages 1407 and 1409--1411 are prose-cited only, not imported.

**Status: PARTIAL.** The two-parameter, stated-moment identification and
calibration arithmetic is complete as stated. Not yet joined: any dataset
or measurement definition for the moments (1409); the observable
implications the moments are drawn from (1407); estimation from sampled
observations, with sampling variation, standard errors, or a likelihood;
identification in the full landed model rather than in stated moment
equations; matched comparison of architectures at calibrated parameters
(1410); out-of-sample validation of a calibration (1411); join to landed GE.

**Not claimed.** No data are in hand and none are claimed; supplied numbers
are not estimates, calibrated values for any economy, or evidence about any
parameter; uniqueness from stated moment equations is not identification
from real observations; a zero calibration loss at supplied numbers is not
a successful calibration; a prior deviation is not a posterior; no number
about any real country, sector, firm or household. -/

namespace StructuralIdentificationAndCalibration

noncomputable section

/-- Two structural parameters, candidate values, and stated moments. Each
field on its own line with its own type. -/
structure CalibrationSystem where
  alpha : ℝ
  beta : ℝ
  candidateAlpha : ℝ
  candidateBeta : ℝ
  scale : ℝ
  observedMoment : ℝ
  targetMoment : ℝ
  tolerance : ℝ
  weight : ℝ
  priorAlpha : ℝ
  sumMoment : ℝ
  differenceMoment : ℝ
  thirdMoment : ℝ
  lowerBound : ℝ
  upperBound : ℝ
  normalisationFactor : ℝ

#print axioms StructuralIdentificationAndCalibration.CalibrationSystem

/-- Moment of a parameter at a stated scale. -/
def momentOf (parameter : ℝ) (scale : ℝ) : ℝ := parameter * scale

#print axioms StructuralIdentificationAndCalibration.momentOf

/-- Residual of a candidate value against a stated value. -/
def residualOf (candidate : ℝ) (stated : ℝ) : ℝ := candidate - stated

#print axioms StructuralIdentificationAndCalibration.residualOf

/-- Squared loss of a residual. -/
def squaredLossOf (residual : ℝ) : ℝ := residual * residual

#print axioms StructuralIdentificationAndCalibration.squaredLossOf

/-- Weighted loss of a residual at a stated weight. -/
def weightedLossOf (weight : ℝ) (residual : ℝ) : ℝ :=
  weight * squaredLossOf residual

#print axioms StructuralIdentificationAndCalibration.weightedLossOf

/-- First parameter recovered from sum and difference moments. -/
def recoveredAlphaOf (sumMoment : ℝ) (differenceMoment : ℝ) : ℝ :=
  (sumMoment + differenceMoment) / 2

#print axioms StructuralIdentificationAndCalibration.recoveredAlphaOf

/-- Second parameter recovered from sum and difference moments. -/
def recoveredBetaOf (sumMoment : ℝ) (differenceMoment : ℝ) : ℝ :=
  (sumMoment - differenceMoment) / 2

#print axioms StructuralIdentificationAndCalibration.recoveredBetaOf

/-- Product moment of a parameter pair. -/
def productMomentOf (alpha : ℝ) (beta : ℝ) : ℝ := alpha * beta

#print axioms StructuralIdentificationAndCalibration.productMomentOf

/-- Candidate calibration residual against the observed moment. -/
def calibrationResidual (s : CalibrationSystem) : ℝ :=
  residualOf (momentOf s.candidateAlpha s.scale) s.observedMoment

#print axioms StructuralIdentificationAndCalibration.calibrationResidual

/-- Candidate target residual against the target moment. -/
def targetResidual (s : CalibrationSystem) : ℝ :=
  residualOf (momentOf s.candidateAlpha s.scale) s.targetMoment

#print axioms StructuralIdentificationAndCalibration.targetResidual

/-- Third-moment residual against the sum of the parameters. -/
def thirdMomentResidual (s : CalibrationSystem) : ℝ :=
  s.thirdMoment - (s.alpha + s.beta)

#print axioms StructuralIdentificationAndCalibration.thirdMomentResidual

/-- Parameter normalised by a stated factor. -/
def normalisedOf (parameter : ℝ) (factor : ℝ) : ℝ := parameter / factor

#print axioms StructuralIdentificationAndCalibration.normalisedOf

/-- The concrete witness system. -/
def witnessSystem : CalibrationSystem where
  alpha := 2 / 5
  beta := 1 / 5
  candidateAlpha := 2 / 5
  candidateBeta := 1 / 5
  scale := 100
  observedMoment := 40
  targetMoment := 40
  tolerance := 5
  weight := 2
  priorAlpha := 1 / 2
  sumMoment := 3 / 5
  differenceMoment := 1 / 5
  thirdMoment := 3 / 5
  lowerBound := 0
  upperBound := 1
  normalisationFactor := 2

#print axioms StructuralIdentificationAndCalibration.witnessSystem

/-- **Moment mapping and residual.** The moment of a parameter at a stated
scale is the parameter times the scale; the calibration residual is the
candidate moment less the observed moment, zero exactly when they agree,
and extra candidate parameter moves it by the scale times the extra. -/
theorem moment_mapping_and_residual (s : CalibrationSystem) :
    (momentOf s.alpha s.scale = s.alpha * s.scale) ∧
    (calibrationResidual s = s.candidateAlpha * s.scale - s.observedMoment) ∧
    (calibrationResidual s = 0 ↔
      momentOf s.candidateAlpha s.scale = s.observedMoment) ∧
    (0 < calibrationResidual s ↔ s.observedMoment <
      momentOf s.candidateAlpha s.scale) ∧ (∀ (extra : ℝ),
      residualOf (momentOf (s.candidateAlpha + extra) s.scale) s.observedMoment =
        calibrationResidual s + extra * s.scale) ∧
    (momentOf 0 s.scale = 0) ∧ (momentOf s.alpha 0 = 0) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold calibrationResidual residualOf
    constructor <;> intro h <;> linarith
  · unfold calibrationResidual residualOf
    constructor <;> intro h <;> linarith
  · intro extra
    unfold calibrationResidual residualOf momentOf
    ring
  · unfold momentOf
    ring
  · unfold momentOf
    ring

#print axioms StructuralIdentificationAndCalibration.moment_mapping_and_residual

/-- **Single-parameter identification.** At a non-zero scale, two
parameters giving the same moment are equal; the parameter is recovered as
the observed moment over the scale exactly when its moment is the observed
moment; at a positive scale the moment's sign is the parameter's. -/
theorem single_parameter_identification (s : CalibrationSystem) :
    (s.scale ≠ 0 → ∀ (parameter₁ : ℝ), ∀ (parameter₂ : ℝ),
      momentOf parameter₁ s.scale = momentOf parameter₂ s.scale →
      parameter₁ = parameter₂) ∧
    (s.scale ≠ 0 → (momentOf s.alpha s.scale = s.observedMoment ↔
      s.alpha = s.observedMoment / s.scale)) ∧
    (0 < s.scale → (0 < momentOf s.alpha s.scale ↔ 0 < s.alpha)) ∧
    (0 < s.scale → (momentOf s.alpha s.scale < 0 ↔ s.alpha < 0)) ∧
    (s.scale ≠ 0 → momentOf (s.observedMoment / s.scale) s.scale =
      s.observedMoment) ∧
    (∀ (parameter : ℝ), momentOf parameter 1 = parameter) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hscale parameter₁ parameter₂ hmoment
    unfold momentOf at hmoment
    exact mul_right_cancel₀ hscale hmoment
  · intro hscale
    unfold momentOf
    constructor
    · intro h
      have hrecover : s.alpha = (s.alpha * s.scale) / s.scale :=
        (mul_div_cancel_right₀ s.alpha hscale).symm
      rw [h] at hrecover
      exact hrecover
    · intro h
      rw [h]
      exact div_mul_cancel₀ s.observedMoment hscale
  · intro hscale
    unfold momentOf
    constructor
    · intro h
      by_contra hcon
      have hle : s.alpha ≤ 0 := le_of_not_gt hcon
      have hnonpos : s.alpha * s.scale ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hscale.le
      linarith
    · intro h
      exact mul_pos h hscale
  · intro hscale
    unfold momentOf
    constructor
    · intro h
      by_contra hcon
      have hge : 0 ≤ s.alpha := le_of_not_gt hcon
      have hnonneg : 0 ≤ s.alpha * s.scale := mul_nonneg hge hscale.le
      linarith
    · intro h
      exact mul_neg_of_neg_of_pos h hscale
  · intro hscale
    unfold momentOf
    exact div_mul_cancel₀ s.observedMoment hscale
  · intro parameter
    unfold momentOf
    ring

#print axioms StructuralIdentificationAndCalibration.single_parameter_identification

/-- **Two-parameter identification.** Sum and difference moments recover
the two parameters as half their sum and half their difference; two
parameter pairs with the same sum and difference moments are equal pair by
pair; the recovered pair reproduces both moments. -/
theorem two_parameter_identification (s : CalibrationSystem) :
    (s.sumMoment = s.alpha + s.beta → s.differenceMoment = s.alpha - s.beta →
      recoveredAlphaOf s.sumMoment s.differenceMoment = s.alpha) ∧
    (s.sumMoment = s.alpha + s.beta → s.differenceMoment = s.alpha - s.beta →
      recoveredBetaOf s.sumMoment s.differenceMoment = s.beta) ∧
    (∀ (alpha₁ : ℝ), ∀ (beta₁ : ℝ), ∀ (alpha₂ : ℝ), ∀ (beta₂ : ℝ),
      alpha₁ + beta₁ = alpha₂ + beta₂ → alpha₁ - beta₁ = alpha₂ - beta₂ →
      alpha₁ = alpha₂ ∧ beta₁ = beta₂) ∧
    (recoveredAlphaOf s.sumMoment s.differenceMoment +
        recoveredBetaOf s.sumMoment s.differenceMoment = s.sumMoment) ∧
    (recoveredAlphaOf s.sumMoment s.differenceMoment -
        recoveredBetaOf s.sumMoment s.differenceMoment = s.differenceMoment) ∧
    (recoveredAlphaOf (s.alpha + s.beta) (s.alpha - s.beta) = s.alpha) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsum hdiff
    unfold recoveredAlphaOf
    rw [hsum, hdiff]
    ring
  · intro hsum hdiff
    unfold recoveredBetaOf
    rw [hsum, hdiff]
    ring
  · intro alpha₁ beta₁ alpha₂ beta₂ hsum hdiff
    constructor <;> linarith
  · unfold recoveredAlphaOf recoveredBetaOf
    ring
  · unfold recoveredAlphaOf recoveredBetaOf
    ring
  · unfold recoveredAlphaOf
    ring

#print axioms StructuralIdentificationAndCalibration.two_parameter_identification

/-- **Observational equivalence boundary.** Rescaling one parameter of a
product up and the other down by the same non-zero factor leaves the
product moment unchanged; the product is symmetric in the pair; a zero
parameter gives a zero product at any value of the other. -/
theorem observational_equivalence_boundary (s : CalibrationSystem) :
    (∀ (factor : ℝ), factor ≠ 0 →
      productMomentOf (factor * s.alpha) (s.beta / factor) =
        productMomentOf s.alpha s.beta) ∧
    (productMomentOf s.alpha s.beta = productMomentOf s.beta s.alpha) ∧
    (productMomentOf 0 s.beta = 0) ∧ (productMomentOf s.alpha 0 = 0) ∧
    (∀ (factor : ℝ), productMomentOf (factor * s.alpha) s.beta =
        factor * productMomentOf s.alpha s.beta) ∧
    (s.alpha ≠ 0 → s.beta = productMomentOf s.alpha s.beta / s.alpha) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro factor hfactor
    unfold productMomentOf
    calc factor * s.alpha * (s.beta / factor) =
        s.alpha * s.beta * (factor / factor) := by ring
      _ = s.alpha * s.beta := by rw [div_self hfactor]; ring
  · unfold productMomentOf
    ring
  · unfold productMomentOf
    ring
  · unfold productMomentOf
    ring
  · intro factor
    unfold productMomentOf
    ring
  · intro halpha
    unfold productMomentOf
    exact (mul_div_cancel_left₀ s.beta halpha).symm

#print axioms StructuralIdentificationAndCalibration.observational_equivalence_boundary

/-- **Calibration loss.** The squared loss of a residual is non-negative,
zero exactly when the residual is zero and positive exactly when it is not;
the loss of a residual and of its negative agree; at non-negative
residuals a larger residual gives a larger loss. -/
theorem calibration_loss (s : CalibrationSystem) :
    (0 ≤ squaredLossOf (calibrationResidual s)) ∧
    (squaredLossOf (calibrationResidual s) = 0 ↔ calibrationResidual s = 0) ∧
    (0 < squaredLossOf (calibrationResidual s) ↔ calibrationResidual s ≠ 0) ∧
    (∀ (residual : ℝ), squaredLossOf (-residual) = squaredLossOf residual) ∧
    (∀ (residual₁ : ℝ), ∀ (residual₂ : ℝ), 0 ≤ residual₁ →
      residual₁ ≤ residual₂ → squaredLossOf residual₁ ≤ squaredLossOf residual₂) ∧
    (squaredLossOf 0 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold squaredLossOf
    exact mul_self_nonneg _
  · unfold squaredLossOf
    exact mul_self_eq_zero
  · unfold squaredLossOf
    constructor
    · intro h hzero
      rw [hzero] at h
      norm_num at h
    · intro hne
      exact mul_self_pos.2 hne
  · intro residual
    unfold squaredLossOf
    ring
  · intro residual₁ residual₂ hnonneg hle
    unfold squaredLossOf
    nlinarith [mul_nonneg (sub_nonneg.2 hle)
      (add_nonneg (le_trans hnonneg hle) hnonneg)]
  · unfold squaredLossOf
    ring

#print axioms StructuralIdentificationAndCalibration.calibration_loss

/-- **Weighted moments and ordering.** A weighted loss is the weight times
the squared loss; at a positive weight it is zero exactly when the loss is
and it preserves the ordering of two losses; at weight one it is the loss,
and at weight zero it vanishes at any residual. -/
theorem weighted_moments_and_ordering (s : CalibrationSystem) :
    (weightedLossOf s.weight (calibrationResidual s) =
        s.weight * squaredLossOf (calibrationResidual s)) ∧
    (0 < s.weight → (weightedLossOf s.weight (calibrationResidual s) = 0 ↔
        squaredLossOf (calibrationResidual s) = 0)) ∧
    (0 < s.weight → ∀ (residual₁ : ℝ), ∀ (residual₂ : ℝ),
      squaredLossOf residual₁ ≤ squaredLossOf residual₂ →
      weightedLossOf s.weight residual₁ ≤ weightedLossOf s.weight residual₂) ∧
    (∀ (residual : ℝ), weightedLossOf 1 residual = squaredLossOf residual) ∧
    (∀ (residual : ℝ), weightedLossOf 0 residual = 0) ∧
    (0 ≤ s.weight → 0 ≤ weightedLossOf s.weight (calibrationResidual s)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hweight
    unfold weightedLossOf
    constructor
    · intro h
      exact (mul_eq_zero.1 h).resolve_left hweight.ne'
    · intro h
      rw [h]
      ring
  · intro hweight residual₁ residual₂ hle
    unfold weightedLossOf
    exact mul_le_mul_of_nonneg_left hle hweight.le
  · intro residual
    unfold weightedLossOf
    ring
  · intro residual
    unfold weightedLossOf
    ring
  · intro hweight
    unfold weightedLossOf squaredLossOf
    exact mul_nonneg hweight (mul_self_nonneg _)

#print axioms StructuralIdentificationAndCalibration.weighted_moments_and_ordering

/-- **Sensitivity as a finite difference.** The change in a moment between
two parameter values is the scale times the parameter change; at a
positive scale a higher parameter gives a higher moment, at a negative
scale a lower one, and at zero scale the moment does not move. -/
theorem sensitivity_finite_difference (s : CalibrationSystem) :
    (∀ (parameter₁ : ℝ), ∀ (parameter₂ : ℝ),
      momentOf parameter₂ s.scale - momentOf parameter₁ s.scale =
        s.scale * (parameter₂ - parameter₁)) ∧
    (0 < s.scale → ∀ (parameter₁ : ℝ), ∀ (parameter₂ : ℝ),
      parameter₁ < parameter₂ →
      momentOf parameter₁ s.scale < momentOf parameter₂ s.scale) ∧
    (s.scale < 0 → ∀ (parameter₁ : ℝ), ∀ (parameter₂ : ℝ),
      parameter₁ < parameter₂ →
      momentOf parameter₂ s.scale < momentOf parameter₁ s.scale) ∧
    (∀ (parameter₁ : ℝ), ∀ (parameter₂ : ℝ),
      momentOf parameter₁ 0 = momentOf parameter₂ 0) ∧
    (∀ (extra : ℝ), momentOf (s.alpha + extra) s.scale =
        momentOf s.alpha s.scale + extra * s.scale) ∧
    (s.scale = 1 → momentOf s.alpha s.scale = s.alpha) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro parameter₁ parameter₂
    unfold momentOf
    ring
  · intro hscale parameter₁ parameter₂ hlt
    unfold momentOf
    exact mul_lt_mul_of_pos_right hlt hscale
  · intro hscale parameter₁ parameter₂ hlt
    unfold momentOf
    exact mul_lt_mul_of_neg_right hlt hscale
  · intro parameter₁ parameter₂
    unfold momentOf
    ring
  · intro extra
    unfold momentOf
    ring
  · intro hscale
    unfold momentOf
    rw [hscale]
    ring

#print axioms StructuralIdentificationAndCalibration.sensitivity_finite_difference

/-- **Target and tolerance calibration.** The target residual is the
candidate moment less the target moment; it lies within tolerance exactly
when it is between minus tolerance and tolerance, and outside exactly when
it is below minus tolerance or above tolerance. -/
theorem target_and_tolerance_calibration (s : CalibrationSystem) :
    (targetResidual s = s.candidateAlpha * s.scale - s.targetMoment) ∧
    (targetResidual s = 0 ↔ momentOf s.candidateAlpha s.scale = s.targetMoment) ∧
    (0 < targetResidual s ↔ s.targetMoment < momentOf s.candidateAlpha s.scale) ∧
    (|targetResidual s| ≤ s.tolerance ↔
      -s.tolerance ≤ targetResidual s ∧ targetResidual s ≤ s.tolerance) ∧
    (s.tolerance < |targetResidual s| ↔
      targetResidual s < -s.tolerance ∨ s.tolerance < targetResidual s) ∧
    (∀ (extra : ℝ), residualOf (momentOf (s.candidateAlpha + extra) s.scale)
        s.targetMoment = targetResidual s + extra * s.scale) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold targetResidual residualOf
    constructor <;> intro h <;> linarith
  · unfold targetResidual residualOf
    constructor <;> intro h <;> linarith
  · exact abs_le
  · constructor
    · intro h
      by_contra hcon
      have hle : |targetResidual s| ≤ s.tolerance :=
        abs_le.mpr ⟨le_of_not_gt (not_or.mp hcon).1,
          le_of_not_gt (not_or.mp hcon).2⟩
      linarith
    · intro h
      rcases h with h | h
      · have hle := neg_le_abs (targetResidual s)
        linarith
      · have hle := le_abs_self (targetResidual s)
        linarith
  · intro extra
    unfold targetResidual residualOf momentOf
    ring

#print axioms StructuralIdentificationAndCalibration.target_and_tolerance_calibration

/-- **Parameter bounds and moments.** A parameter between zero and one at a
positive scale gives a moment between zero and the scale; a parameter at a
bound gives the bound times the scale; a moment above the scale at
positive scale rules out a parameter at or below one. -/
theorem parameter_bounds_and_moments (s : CalibrationSystem) :
    (0 < s.scale → 0 ≤ s.alpha → s.alpha ≤ 1 →
      0 ≤ momentOf s.alpha s.scale ∧ momentOf s.alpha s.scale ≤ s.scale) ∧
    (momentOf s.lowerBound s.scale = s.lowerBound * s.scale) ∧
    (momentOf s.upperBound s.scale = s.upperBound * s.scale) ∧
    (0 < s.scale → s.scale < momentOf s.alpha s.scale → 1 < s.alpha) ∧
    (s.lowerBound ≤ s.alpha → s.alpha ≤ s.upperBound →
      s.lowerBound ≤ s.upperBound) ∧
    (0 ≤ s.scale → s.lowerBound ≤ s.alpha →
      momentOf s.lowerBound s.scale ≤ momentOf s.alpha s.scale) := by
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro hscale hnonneg hle
    unfold momentOf
    constructor
    · exact mul_nonneg hnonneg hscale.le
    · have hle' : s.alpha * s.scale ≤ 1 * s.scale :=
        mul_le_mul_of_nonneg_right hle hscale.le
      linarith
  · intro hscale hmoment
    by_contra hcon
    have hle : s.alpha ≤ 1 := le_of_not_gt hcon
    have hle' : s.alpha * s.scale ≤ 1 * s.scale :=
      mul_le_mul_of_nonneg_right hle hscale.le
    unfold momentOf at hmoment
    linarith
  · intro hlower hupper
    linarith
  · intro hscale hlower
    unfold momentOf
    exact mul_le_mul_of_nonneg_right hlower hscale

#print axioms StructuralIdentificationAndCalibration.parameter_bounds_and_moments

/-- **Overidentification consistency.** The third-moment residual is the
third moment less the sum of the parameters, zero exactly when the third
moment equals that sum; when the sum moment holds, the third moment equals
the sum moment exactly at a zero residual; extra third moment moves the
residual exactly. -/
theorem overidentification_consistency (s : CalibrationSystem) :
    (thirdMomentResidual s = s.thirdMoment - (s.alpha + s.beta)) ∧
    (thirdMomentResidual s = 0 ↔ s.thirdMoment = s.alpha + s.beta) ∧
    (s.sumMoment = s.alpha + s.beta →
      (thirdMomentResidual s = 0 ↔ s.thirdMoment = s.sumMoment)) ∧
    (0 < thirdMomentResidual s ↔ s.alpha + s.beta < s.thirdMoment) ∧
    (∀ (extra : ℝ), (s.thirdMoment + extra) - (s.alpha + s.beta) =
        thirdMomentResidual s + extra) ∧
    (s.thirdMoment = s.alpha + s.beta → thirdMomentResidual s = 0) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold thirdMomentResidual
    constructor <;> intro h <;> linarith
  · intro hsum
    unfold thirdMomentResidual
    constructor <;> intro h <;> linarith
  · unfold thirdMomentResidual
    constructor <;> intro h <;> linarith
  · intro extra
    unfold thirdMomentResidual
    ring
  · intro hthird
    unfold thirdMomentResidual
    linarith

#print axioms StructuralIdentificationAndCalibration.overidentification_consistency

/-- **Prior deviation and candidate distance.** The prior deviation is the
parameter less its prior value, zero exactly at the prior; the candidate
distance is the candidate parameter less the parameter, and the candidate
moment less the parameter moment is the scale times that distance. -/
theorem prior_deviation_and_candidate_distance (s : CalibrationSystem) :
    (residualOf s.alpha s.priorAlpha = s.alpha - s.priorAlpha) ∧
    (residualOf s.alpha s.priorAlpha = 0 ↔ s.alpha = s.priorAlpha) ∧
    (0 < residualOf s.alpha s.priorAlpha ↔ s.priorAlpha < s.alpha) ∧
    (momentOf s.candidateAlpha s.scale - momentOf s.alpha s.scale =
        s.scale * (s.candidateAlpha - s.alpha)) ∧
    (s.candidateAlpha = s.alpha →
      momentOf s.candidateAlpha s.scale = momentOf s.alpha s.scale) ∧
    (∀ (extra : ℝ), residualOf (s.alpha + extra) s.priorAlpha =
        residualOf s.alpha s.priorAlpha + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold residualOf
    constructor <;> intro h <;> linarith
  · unfold residualOf
    constructor <;> intro h <;> linarith
  · unfold momentOf
    ring
  · intro hcandidate
    rw [hcandidate]
  · intro extra
    unfold residualOf
    ring

#print axioms StructuralIdentificationAndCalibration.prior_deviation_and_candidate_distance

/-- **Candidate pair and sum moment.** The candidate pair's sum moment less
the parameter pair's sum moment is the sum of the two candidate distances;
equal candidate and parameter pairs give equal sum and difference moments;
a candidate pair matching both moments is the parameter pair. -/
theorem candidate_pair_and_moments (s : CalibrationSystem) :
    ((s.candidateAlpha + s.candidateBeta) - (s.alpha + s.beta) =
        (s.candidateAlpha - s.alpha) + (s.candidateBeta - s.beta)) ∧
    ((s.candidateAlpha - s.candidateBeta) - (s.alpha - s.beta) =
        (s.candidateAlpha - s.alpha) - (s.candidateBeta - s.beta)) ∧
    (s.candidateAlpha + s.candidateBeta = s.alpha + s.beta →
      s.candidateAlpha - s.candidateBeta = s.alpha - s.beta →
      s.candidateAlpha = s.alpha ∧ s.candidateBeta = s.beta) ∧
    (s.candidateAlpha = s.alpha → s.candidateBeta = s.beta →
      s.candidateAlpha + s.candidateBeta = s.alpha + s.beta) ∧
    (recoveredAlphaOf (s.candidateAlpha + s.candidateBeta)
        (s.candidateAlpha - s.candidateBeta) = s.candidateAlpha) ∧
    (recoveredBetaOf (s.candidateAlpha + s.candidateBeta)
        (s.candidateAlpha - s.candidateBeta) = s.candidateBeta) := by
  refine ⟨by ring, by ring, ?_, ?_, ?_, ?_⟩
  · intro hsum hdiff
    exact (two_parameter_identification s).2.2.1
      s.candidateAlpha s.candidateBeta s.alpha s.beta hsum hdiff
  · intro halpha hbeta
    rw [halpha, hbeta]
  · unfold recoveredAlphaOf
    ring
  · unfold recoveredBetaOf
    ring

#print axioms StructuralIdentificationAndCalibration.candidate_pair_and_moments

/-- **Joint identification conditions.** Under a non-zero scale with the
candidate moment at the observed moment and the parameter moment also at
the observed moment, sum and difference moments matching the parameters,
and the target residual within tolerance, the candidate parameter equals
the parameter, the parameters are recovered from the moments, and the
target residual is within its band. -/
theorem joint_identification_conditions (s : CalibrationSystem) :
    (s.scale ≠ 0 → momentOf s.candidateAlpha s.scale = s.observedMoment →
      momentOf s.alpha s.scale = s.observedMoment →
      s.sumMoment = s.alpha + s.beta → s.differenceMoment = s.alpha - s.beta →
      |targetResidual s| ≤ s.tolerance →
      (s.candidateAlpha = s.alpha) ∧
      (recoveredAlphaOf s.sumMoment s.differenceMoment = s.alpha) ∧
      (recoveredBetaOf s.sumMoment s.differenceMoment = s.beta) ∧
      (-s.tolerance ≤ targetResidual s ∧ targetResidual s ≤ s.tolerance) ∧
      (calibrationResidual s = 0)) ∧
    (s.scale ≠ 0 → momentOf s.candidateAlpha s.scale = s.observedMoment →
      momentOf s.alpha s.scale = s.observedMoment →
      s.candidateAlpha = s.alpha) ∧
    (s.sumMoment = s.alpha + s.beta → s.differenceMoment = s.alpha - s.beta →
      recoveredAlphaOf s.sumMoment s.differenceMoment = s.alpha) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hscale hcandidate halpha hsum hdiff htolerance
    have hmoment : momentOf s.candidateAlpha s.scale =
        momentOf s.alpha s.scale := by rw [hcandidate, halpha]
    refine ⟨(single_parameter_identification s).1 hscale
        s.candidateAlpha s.alpha hmoment,
      (two_parameter_identification s).1 hsum hdiff,
      (two_parameter_identification s).2.1 hsum hdiff,
      (target_and_tolerance_calibration s).2.2.2.1.1 htolerance,
      (moment_mapping_and_residual s).2.2.1.2 hcandidate⟩
  · intro hscale hcandidate halpha
    have hmoment : momentOf s.candidateAlpha s.scale =
        momentOf s.alpha s.scale := by rw [hcandidate, halpha]
    exact (single_parameter_identification s).1 hscale
      s.candidateAlpha s.alpha hmoment
  · intro hsum hdiff
    exact (two_parameter_identification s).1 hsum hdiff

#print axioms StructuralIdentificationAndCalibration.joint_identification_conditions

/-- **Normalisation and scale.** Normalising a parameter by a non-zero
factor and scaling the moment scale by the same factor leaves the moment
unchanged; the normalised parameter is recovered from the moment at the
rescaled scale; normalising by one leaves the parameter unchanged. -/
theorem normalisation_and_scale (s : CalibrationSystem) :
    (∀ (factor : ℝ), factor ≠ 0 →
      momentOf (normalisedOf s.alpha factor) (factor * s.scale) =
        momentOf s.alpha s.scale) ∧
    (s.normalisationFactor ≠ 0 →
      momentOf (normalisedOf s.alpha s.normalisationFactor)
          (s.normalisationFactor * s.scale) = momentOf s.alpha s.scale) ∧
    (normalisedOf s.alpha 1 = s.alpha) ∧
    (∀ (factor : ℝ), normalisedOf (factor * s.alpha) factor =
        s.alpha ∨ factor = 0) ∧
    (∀ (factor : ℝ), momentOf s.alpha (factor * s.scale) =
        factor * momentOf s.alpha s.scale) ∧
    (s.normalisationFactor ≠ 0 → normalisedOf s.alpha s.normalisationFactor *
        s.normalisationFactor = s.alpha) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro factor hfactor
    unfold momentOf normalisedOf
    calc s.alpha / factor * (factor * s.scale) =
        s.alpha * s.scale * (factor / factor) := by ring
      _ = s.alpha * s.scale := by rw [div_self hfactor]; ring
  · intro hfactor
    unfold momentOf normalisedOf
    calc s.alpha / s.normalisationFactor *
          (s.normalisationFactor * s.scale) =
        s.alpha * s.scale *
          (s.normalisationFactor / s.normalisationFactor) := by ring
      _ = s.alpha * s.scale := by rw [div_self hfactor]; ring
  · unfold normalisedOf
    ring
  · intro factor
    by_cases hfactor : factor = 0
    · exact Or.inr hfactor
    · left
      unfold normalisedOf
      exact mul_div_cancel_left₀ s.alpha hfactor
  · intro factor
    unfold momentOf
    ring
  · intro hfactor
    unfold normalisedOf
    exact div_mul_cancel₀ s.alpha hfactor

#print axioms StructuralIdentificationAndCalibration.normalisation_and_scale

/-- **Headline: structural identification and calibration.** Under the
stated non-zero-scale, moment-matching and tolerance conditions, the
candidate parameter is the parameter, both parameters are recovered from
sum and difference moments, the calibration loss at the zero residual is
zero, the target residual is within tolerance, and a positive weight
preserves the loss ordering. -/
theorem structural_identification_and_calibration (s : CalibrationSystem) :
    (s.scale ≠ 0 → momentOf s.candidateAlpha s.scale = s.observedMoment →
      momentOf s.alpha s.scale = s.observedMoment →
      s.sumMoment = s.alpha + s.beta → s.differenceMoment = s.alpha - s.beta →
      |targetResidual s| ≤ s.tolerance → 0 < s.weight →
      (s.candidateAlpha = s.alpha) ∧
      (recoveredAlphaOf s.sumMoment s.differenceMoment = s.alpha) ∧
      (recoveredBetaOf s.sumMoment s.differenceMoment = s.beta) ∧
      (squaredLossOf (calibrationResidual s) = 0) ∧
      (-s.tolerance ≤ targetResidual s ∧ targetResidual s ≤ s.tolerance) ∧
      (∀ (residual₁ : ℝ), ∀ (residual₂ : ℝ),
        squaredLossOf residual₁ ≤ squaredLossOf residual₂ →
        weightedLossOf s.weight residual₁ ≤
          weightedLossOf s.weight residual₂)) ∧
    (∀ (factor : ℝ), factor ≠ 0 →
      productMomentOf (factor * s.alpha) (s.beta / factor) =
        productMomentOf s.alpha s.beta) ∧
    (thirdMomentResidual s = 0 ↔ s.thirdMoment = s.alpha + s.beta) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hscale hcandidate halpha hsum hdiff htolerance hweight
    have hjoint := (joint_identification_conditions s).1
      hscale hcandidate halpha hsum hdiff htolerance
    refine ⟨hjoint.1, hjoint.2.1, hjoint.2.2.1,
      (calibration_loss s).2.1.2 hjoint.2.2.2.2, hjoint.2.2.2.1,
      (weighted_moments_and_ordering s).2.2.1 hweight⟩
  · exact (observational_equivalence_boundary s).1
  · exact (overidentification_consistency s).2.1

#print axioms StructuralIdentificationAndCalibration.structural_identification_and_calibration

/-- **NEGATIVE: product equivalence.** Pairs `2, 6` and `3, 4` both give a
product moment of `12`, with neither parameter equal across the pairs. -/
theorem product_equivalence_NEGATIVE : (productMomentOf 2 6 = 12) ∧
    (productMomentOf 3 4 = 12) ∧
    (productMomentOf 2 6 = productMomentOf 3 4) ∧ ((2 : ℝ) ≠ 3) ∧
    ((6 : ℝ) ≠ 4) ∧ (∀ (alpha : ℝ), ∀ (beta : ℝ),
      productMomentOf alpha beta = alpha * beta) := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · norm_num [productMomentOf]
  · norm_num [productMomentOf]
  · norm_num [productMomentOf]
  · intro alpha beta
    rfl

#print axioms StructuralIdentificationAndCalibration.product_equivalence_NEGATIVE

/-- **NEGATIVE: one moment, two parameters.** Pairs `1, 4` and `2, 3` both
give a sum moment of `5`, with neither parameter equal across the pairs;
their difference moments, `-3` and `-1`, are what separates them. -/
theorem one_moment_two_parameters_NEGATIVE : ((1 : ℝ) + 4 = 5) ∧
    ((2 : ℝ) + 3 = 5) ∧ ((1 : ℝ) + 4 = 2 + 3) ∧ ((1 : ℝ) ≠ 2) ∧
    ((4 : ℝ) ≠ 3) ∧ ((1 : ℝ) - 4 = -3) ∧ ((2 : ℝ) - 3 = -1) ∧
    (∀ (alpha₁ : ℝ), ∀ (beta₁ : ℝ), ∀ (alpha₂ : ℝ), ∀ (beta₂ : ℝ),
      alpha₁ + beta₁ = alpha₂ + beta₂ → alpha₁ - beta₁ = alpha₂ - beta₂ →
      alpha₁ = alpha₂ ∧ beta₁ = beta₂) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  intro alpha₁ beta₁ alpha₂ beta₂ hsum hdiff
  constructor <;> linarith

#print axioms StructuralIdentificationAndCalibration.one_moment_two_parameters_NEGATIVE

/-- **NEGATIVE: zero scale.** At scale `0`, parameters `2 / 5` and `3 / 5`
both give a moment of `0`, though the parameters differ. -/
theorem zero_scale_NEGATIVE : (momentOf (2 / 5) 0 = 0) ∧
    (momentOf (3 / 5) 0 = 0) ∧ (momentOf (2 / 5) 0 = momentOf (3 / 5) 0) ∧
    ((2 / 5 : ℝ) ≠ 3 / 5) ∧ (∀ (parameter : ℝ), momentOf parameter 0 = 0) ∧
    (∀ (parameter₁ : ℝ), ∀ (parameter₂ : ℝ),
      momentOf parameter₁ 0 = momentOf parameter₂ 0) := by
  refine ⟨?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · norm_num [momentOf]
  · norm_num [momentOf]
  · norm_num [momentOf]
  · intro parameter
    unfold momentOf
    ring
  · intro parameter₁ parameter₂
    unfold momentOf
    ring

#print axioms StructuralIdentificationAndCalibration.zero_scale_NEGATIVE

/-- **NEGATIVE: calibration miss.** A candidate moment of `55` against a
target of `40` leaves a residual of `15`, outside a tolerance of `5` by
`10`, with squared loss `225`. -/
theorem calibration_miss_NEGATIVE : (residualOf 55 40 = 15) ∧
    ((5 : ℝ) < residualOf 55 40) ∧ (residualOf 55 40 - 5 = 10) ∧
    (¬ (|residualOf 55 40| ≤ 5)) ∧ (squaredLossOf (residualOf 55 40) = 225) ∧
    (∀ (residual : ℝ), ∀ (tolerance : ℝ), tolerance < residual →
      tolerance < |residual|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [residualOf]
  · norm_num [residualOf]
  · norm_num [residualOf]
  · norm_num [residualOf]
  · norm_num [squaredLossOf, residualOf]
  · intro residual tolerance hgt
    exact lt_of_lt_of_le hgt (le_abs_self residual)

#print axioms StructuralIdentificationAndCalibration.calibration_miss_NEGATIVE

/-- **Cited landed legs.** Reserve cover exactly at capacity reaching the
largest claim, with the largest-payout covering capacity unique; units at
a stated value recovering the amount raised and net-asset-value payment
paying exactly the assets; money's price return and real wealth identity. -/
theorem cited_identification_legs :
    (∀ (Lmax : ℝ), ∀ (C : ℝ), ∀ (T : ℝ), 0 ≤ T → 0 ≤ Lmax →
      (ReserveChoice.covers Lmax C T ↔ Lmax ≤ C)) ∧
    (∀ (Lmax : ℝ), ∀ (I : ℝ), 0 ≤ Lmax →
      (∀ (T : ℝ), 0 ≤ T → ReserveChoice.covers Lmax Lmax T) ∧
      (∀ (C : ℝ), ∀ (T : ℝ), 0 ≤ T → ReserveChoice.covers Lmax C T →
        I - C ≤ I - Lmax) ∧
      (∀ (C : ℝ), ∀ (T : ℝ), 0 ≤ T → ReserveChoice.covers Lmax C T →
        I - C = I - Lmax → C = Lmax)) ∧
    (∀ {m : ℝ}, ∀ {v : ℝ}, 0 < v → (m / v) * v = m) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (A : ℝ),
      0 < ∑ i ∈ s, D i → ∑ i ∈ s, A * D i / ∑ j ∈ s, D j = A) ∧
    (∀ (M0 : ℝ), ∀ (N0 : ℝ), ∀ (G : ℝ), ∀ (μ : ℝ), ∀ (m : ℝ),
      0 < M0 → 0 < N0 → 0 < G → -1 < μ → 0 < m → ∀ (t : ℕ),
        EndogenousMoney.price M0 N0 G μ m t /
            EndogenousMoney.price M0 N0 G μ m (t + 1) = EndogenousMoney.ret G μ) ∧
    (∀ (G : ℝ), ∀ (μ : ℝ), ∀ (y : ℝ), ∀ (m : ℝ), -1 < μ →
      y + EndogenousMoney.tr G μ m + EndogenousMoney.ret G μ * m = y + G * m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Lmax C T hT hLmax
    exact ReserveChoice.covers_iff (Lmax := Lmax) (C := C) (T := T) hT hLmax
  · intro Lmax I hLmax
    exact ReserveChoice.best_worst_case (Lmax := Lmax) (I := I) hLmax
  · intro m v hv
    exact FinancingClaims.units_value (m := m) (v := v) hv
  · intro ι s D A hD
    exact FinancingClaims.nav_total (ι := ι) s D A hD
  · intro M0 N0 G μ m hM hN hG hμ hm t
    exact EndogenousMoney.price_return (M0 := M0)
      (N0 := N0) (G := G) (μ := μ) (m := m) hM hN hG hμ hm t
  · intro G μ y m hμ
    exact EndogenousMoney.cons_id (G := G) (μ := μ) (y := y) (m := m) hμ

#print axioms StructuralIdentificationAndCalibration.cited_identification_legs

/-- **Concrete witness.** Parameters and candidates `2 / 5` and `1 / 5`,
scale `100`, moments `40`, residual and loss `0`; sum and difference
moments `3 / 5` and `1 / 5` recover both parameters; target residual `0`
within tolerance `5`; weighted loss `0` at weight `2`; prior deviation
`-1 / 10`; third-moment residual `0`; normalised parameter `1 / 5` at
factor `2`, moment at rescaled scale `40`. -/
theorem witness_concrete :
    (momentOf witnessSystem.alpha witnessSystem.scale = 40) ∧
    (momentOf witnessSystem.candidateAlpha witnessSystem.scale = 40) ∧
    (calibrationResidual witnessSystem = 0) ∧
    (squaredLossOf (calibrationResidual witnessSystem) = 0) ∧
    (weightedLossOf witnessSystem.weight (calibrationResidual witnessSystem) =
      0) ∧
    (recoveredAlphaOf witnessSystem.sumMoment witnessSystem.differenceMoment =
      2 / 5) ∧
    (recoveredBetaOf witnessSystem.sumMoment witnessSystem.differenceMoment =
      1 / 5) ∧
    (targetResidual witnessSystem = 0) ∧
    (|targetResidual witnessSystem| ≤ witnessSystem.tolerance) ∧
    (residualOf witnessSystem.alpha witnessSystem.priorAlpha = -1 / 10) ∧
    (thirdMomentResidual witnessSystem = 0) ∧
    (productMomentOf witnessSystem.alpha witnessSystem.beta = 2 / 25) ∧
    (normalisedOf witnessSystem.alpha witnessSystem.normalisationFactor =
      1 / 5) ∧
    (momentOf (normalisedOf witnessSystem.alpha
        witnessSystem.normalisationFactor)
        (witnessSystem.normalisationFactor * witnessSystem.scale) = 40) ∧
    (witnessSystem.alpha + witnessSystem.beta = 3 / 5) ∧
    (witnessSystem.alpha - witnessSystem.beta = 1 / 5) ∧
    (witnessSystem.candidateAlpha = witnessSystem.alpha) ∧
    (witnessSystem.lowerBound ≤ witnessSystem.alpha) ∧
    (witnessSystem.alpha ≤ witnessSystem.upperBound) ∧
    (momentOf witnessSystem.beta witnessSystem.scale = 20) ∧
    (witnessSystem.observedMoment / witnessSystem.scale = 2 / 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;> norm_num [momentOf, calibrationResidual,
      squaredLossOf, weightedLossOf, recoveredAlphaOf, recoveredBetaOf,
      targetResidual, residualOf, thirdMomentResidual, productMomentOf,
      normalisedOf, witnessSystem]

#print axioms StructuralIdentificationAndCalibration.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (witnessSystem.scale ≠ 0) ∧
    (momentOf witnessSystem.candidateAlpha witnessSystem.scale = witnessSystem.observedMoment) ∧
    (momentOf witnessSystem.alpha witnessSystem.scale = witnessSystem.observedMoment) ∧
    (witnessSystem.sumMoment = witnessSystem.alpha + witnessSystem.beta) ∧
    (witnessSystem.differenceMoment = witnessSystem.alpha - witnessSystem.beta) ∧
    (|targetResidual witnessSystem| ≤ witnessSystem.tolerance) ∧
    (0 < witnessSystem.weight) ∧
    ((witnessSystem.candidateAlpha = witnessSystem.alpha) ∧
      (recoveredAlphaOf witnessSystem.sumMoment witnessSystem.differenceMoment = witnessSystem.alpha) ∧
      (recoveredBetaOf witnessSystem.sumMoment witnessSystem.differenceMoment = witnessSystem.beta) ∧
      (squaredLossOf (calibrationResidual witnessSystem) = 0) ∧
      (-witnessSystem.tolerance ≤ targetResidual witnessSystem ∧ targetResidual witnessSystem ≤ witnessSystem.tolerance) ∧
      (∀ (residual₁ : ℝ), ∀ (residual₂ : ℝ),
        squaredLossOf residual₁ ≤ squaredLossOf residual₂ →
        weightedLossOf witnessSystem.weight residual₁ ≤
          weightedLossOf witnessSystem.weight residual₂)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [witnessSystem]
  · norm_num [momentOf, witnessSystem]
  · norm_num [momentOf, witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [witnessSystem]
  · norm_num [targetResidual, momentOf, residualOf, witnessSystem]
  · norm_num [witnessSystem]
  · exact (structural_identification_and_calibration witnessSystem).1 (by norm_num [witnessSystem]) (by norm_num [momentOf, witnessSystem]) (by norm_num [momentOf, witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [witnessSystem]) (by norm_num [targetResidual, momentOf, residualOf, witnessSystem]) (by norm_num [witnessSystem])
#print axioms StructuralIdentificationAndCalibration.headline_witness

end

end StructuralIdentificationAndCalibration
