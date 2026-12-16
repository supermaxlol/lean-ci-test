/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import StructuralIdentificationAndCalibration
import EmpiricalIdentificationAndCalibration
import ObservableMap
import JointEquilibriumIdentification

/-!
# Estimator consistency bridge (Stage 1759)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Scope-extension block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` (§1, proposed stage 1759). This file
composes exact named published base theorems in-proof; it redefines
no equilibrium, observable or calibration predicate and imports no
separate draft. Duplicate handling: BRIDGE only -- where the base
already proves the leg, this stage names and extracts it, it does
not reprove it. Legs are stated as separate theorems and are never
conjoined into one estimation or equilibrium claim.

**Headline.** The proved content is a non-estimability boundary,
not estimator consistency. No estimator reading only the Stage 1309
observable vector returns the right regime for both witness
economies (`no_observable_only_estimator_NEGATIVE`, extracting
Stage 1360
`EmpiricalIdentificationAndCalibration.regime_not_identified_from_observables`),
and a product moment does not identify its two parameters
separately: rescaling one up and the other down leaves it fixed
(`weak_identification_rescaling`, Stage 1408
`StructuralIdentificationAndCalibration.observational_equivalence_boundary`).
Exact recovery exists only where the base supplies it: at nonzero
scale, `alpha = observedMoment / scale` is equivalent to the moment
equation (`exact_recovery_at_nonzero_scale`, Stage 1408
`single_parameter_identification`) -- exact fibre algebra, not
asymptotic consistency of an estimator from noisy samples.
Widening the calibration tolerance only widens the approximate
fibre (`tolerance_widens_fibre`, Stage 1360 `approx_fibre_mono`),
so tolerance cannot manufacture identification. The Stage 1664
falsifier leg is separate (`falsifier_leg_1664`): accounting
consistency does not imply the joint-equilibrium income prediction.

**Kill criterion applied.** Consistency, standard errors or weak-
identification diagnostics for an estimator of `(s, κ, m, price)`
would need a supplied estimator, a supplied sampling/noise model
and a supplied identification of sample observables with joint-tuple
coordinates. None is in the named base; adding any of them is a new
supplied field, so that claim is PARTIAL and the stage stops at the
boundary above. No sampling distribution is asserted.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Calibration system fields (`alpha`, `beta`, `scale`, `observedMoment`); target vector and tolerance `ε, δ` | Supplied (base hypotheses/fields) |
| Nonzero-scale exact recovery equivalence | Derived in-proof from Stage 1408 `single_parameter_identification` |
| Product-moment rescaling invariance | Derived in-proof from Stage 1408 `observational_equivalence_boundary` |
| Approximate-fibre tolerance monotonicity | Derived in-proof from Stage 1360 `approx_fibre_mono` |
| No observable-only regime estimator; Stage 1664 falsifier | Derived in-proof from Stage 1360 / Stage 1664 named theorems |
| Estimator, sampling model, consistency/asymptotics, standard errors, identification of observables with `(s, κ, m, price)` | Not claimed; PARTIAL residual, stage stops |

**NEGATIVE.** `no_observable_only_estimator_NEGATIVE`: there is no
function from the observable vector to the regime that is correct
on both valid witness economies -- the fibre, not sample size, is
the obstruction on this observable list.

**Non-vacuity.** `witness_concrete`: both regime economies are
valid (Stage 1360 `calibration_witness` leg) and the product moment
`12` is attained at the distinct parameter pairs `(2, 6)` and
`(4, 3)`, so the weak-identification fibre is inhabited.

**Status: PARTIAL (BRIDGE).** The boundary legs are exact; estimator
consistency is not discharged and must not be quoted as closed.
-/

namespace EstimatorConsistencyBridge

/-- **Exact recovery leg (not consistency).** At nonzero scale the
Stage 1408 moment equation is equivalent to
`alpha = observedMoment / scale`. -/
theorem exact_recovery_at_nonzero_scale
    (s : StructuralIdentificationAndCalibration.CalibrationSystem)
    (hscale : s.scale ≠ 0) :
    (StructuralIdentificationAndCalibration.momentOf s.alpha s.scale
        = s.observedMoment ↔
      s.alpha = s.observedMoment / s.scale) :=
  (StructuralIdentificationAndCalibration.single_parameter_identification
    s).2.1 hscale

/-- **Weak-identification leg.** Rescaling the two parameters in
opposite directions leaves the product moment fixed (Stage 1408). -/
theorem weak_identification_rescaling
    (s : StructuralIdentificationAndCalibration.CalibrationSystem)
    (factor : ℝ) (hfactor : factor ≠ 0) :
    StructuralIdentificationAndCalibration.productMomentOf
        (factor * s.alpha) (s.beta / factor)
      = StructuralIdentificationAndCalibration.productMomentOf
          s.alpha s.beta :=
  (StructuralIdentificationAndCalibration.observational_equivalence_boundary
    s).1 factor hfactor

/-- **Tolerance leg.** Widening the tolerance widens the Stage 1360
approximate fibre; tolerance cannot manufacture identification. -/
theorem tolerance_widens_fibre {I : Type*} [Fintype I] [Nonempty I]
    (y : ObservableMap.ObservableVector) {ε δ : ℝ} (hεδ : ε ≤ δ) :
    EmpiricalIdentificationAndCalibration.approxFibre (I := I) y ε ⊆
      EmpiricalIdentificationAndCalibration.approxFibre (I := I) y δ :=
  EmpiricalIdentificationAndCalibration.approx_fibre_mono y hεδ

/-- **Separate falsifier leg (Stage 1664).** Accounting consistency
does not imply the joint-equilibrium income prediction. Stated
separately; not identified with any estimator above. -/
theorem falsifier_leg_1664 :
    ObservableImplicationsOfOwnershipEconomies.accountingResidual
        ObservableImplicationsOfOwnershipEconomies.witnessSystem
      = 0 ∧
    (150 : ℝ) ≠
      ObservableImplicationsOfOwnershipEconomies.broadIncome
        ObservableImplicationsOfOwnershipEconomies.witnessSystem ∧
    ObservableImplicationsOfOwnershipEconomies.ratioOf 150
        ObservableImplicationsOfOwnershipEconomies.witnessSystem.profit
      ≠ ObservableImplicationsOfOwnershipEconomies.witnessSystem.broadShare :=
  JointEquilibriumIdentification.accounting_viable_not_joint_equilibrium_NEGATIVE

/-- **NEGATIVE.** No estimator reading only the Stage 1309
observable vector returns the right regime for both valid witness
economies (Stage 1360). -/
theorem no_observable_only_estimator_NEGATIVE :
    ¬ ∃ est : ObservableMap.ObservableVector →
          IdentificationLimits.Regime,
        est (IdentificationLimits.regimeObservables
            IdentificationLimits.r0Economy) =
          IdentificationLimits.Regime.R0 ∧
        est (IdentificationLimits.regimeObservables
            IdentificationLimits.r1Economy) =
          IdentificationLimits.Regime.R1 :=
  (EmpiricalIdentificationAndCalibration.regime_not_identified_from_observables.{0}).2.2.2.2.2.2.1

/-- **Non-vacuity witness.** Both regimes valid, and one product
moment at two distinct parameter pairs. -/
theorem witness_concrete :
    IdentificationLimits.RegimeValid
        IdentificationLimits.r0Economy ∧
      IdentificationLimits.RegimeValid
        IdentificationLimits.r1Economy ∧
      StructuralIdentificationAndCalibration.productMomentOf 2 6
        = 12 ∧
      StructuralIdentificationAndCalibration.productMomentOf 4 3
        = 12 ∧
      (2 : ℝ) ≠ 4 := by
  refine ⟨EmpiricalIdentificationAndCalibration.calibration_witness.1,
    EmpiricalIdentificationAndCalibration.calibration_witness.2.1,
    ?_, ?_, by norm_num⟩ <;>
    norm_num [StructuralIdentificationAndCalibration.productMomentOf]

end EstimatorConsistencyBridge

#print axioms EstimatorConsistencyBridge.exact_recovery_at_nonzero_scale
#print axioms EstimatorConsistencyBridge.weak_identification_rescaling
#print axioms EstimatorConsistencyBridge.tolerance_widens_fibre
#print axioms EstimatorConsistencyBridge.falsifier_leg_1664
#print axioms
  EstimatorConsistencyBridge.no_observable_only_estimator_NEGATIVE
#print axioms EstimatorConsistencyBridge.witness_concrete
