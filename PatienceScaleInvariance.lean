/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstrainedShares

/-!
# Patience scale invariance (Stage 1677)

Roadmap closure 1667--1696, Milestone 47, Stage 1677:
`PatienceScaleInvariance`. Separate draft; not integrated into the
formal library and not published. Classified BRIDGE by the overlap
audit: the rescaling leg is already inside Stage 1318
`HouseholdOptimalityBinding.kappa_not_identified_on_path` and Stage
1249 `EndogenousIncomeExpenditureSaving.saving_weights_not_identified`;
the new content is the standalone scale/ratio characterisation of
the Stage 909 saving step, stated without an equilibrium tuple so
Stages 1678--1679 can cite the exact fibre.

**Results.** `saveStep_scale_invariant`: rescaling every patience
weight by one nonzero constant leaves `ConstrainedShares.saveStep`
unchanged, at arbitrary shares. `saveStep_ratio`: when the
normalising sum and the denominator share are nonzero, the ratio of
two successor shares equals the ratio of the two patience-weighted
current shares, so ratios -- not levels -- are what the successor
carries.

**Built on.** Stage 909 `ConstrainedShares.saveStep` (definition
unfolded in proof); Stage 1318 `kappa_not_identified_on_path` is the
on-path form this bridges, not re-proved here.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Weights `w`, shares `x`, scale `c ≠ 0` | Supplied |
| Successor shares under `c • w` equal those under `w` | Derived |
| Successor-share ratios equal weighted-share ratios | Derived, under the named nonzero hypotheses |
| Level of patience from successor shares | Not identified; NEGATIVE |
| That `w` equals any equilibrium `par.κ` or `par.βi` | Not claimed; Stages 1318/1679 |

**NEGATIVE.** `level_not_identified_NEGATIVE`: distinct positive
weight profiles `(1, 2)` and `(2, 4)` give the identical saving step
at shares `(1/2, 1/2)`. Successor shares alone cannot pin the level
of patience; this is the fibre Stage 1678 normalises and Stage 1679
closes only with an extra condition.

**Non-vacuity.** `witness_concrete`: at weights `(1, 2)` and equal
shares the successor is `(1/3, 2/3)`, computed from the definition.

**Status: PROVED (BRIDGE).** Scale invariance and the ratio
characterisation are proved as stated. This closes no part of the
Stage 1656 PARTIAL by itself: it names the exact non-identification
fibre that a normalisation or an identification condition must cut.

**Not claimed.** Identification of patience levels, of `par.κ`, or
of saving fractions in any equilibrium tuple.
-/

namespace PatienceScaleInvariance

variable {I : Type*} [Fintype I]

/-- **Headline (BRIDGE).** One common nonzero rescaling of all
patience weights leaves the Stage 909 saving step unchanged. -/
theorem saveStep_scale_invariant (w x : I → ℝ) {c : ℝ} (hc : c ≠ 0) :
    ConstrainedShares.saveStep (fun i => c * w i) x
      = ConstrainedShares.saveStep w x := by
  funext i
  unfold ConstrainedShares.saveStep
  have hsum : (∑ j, c * w j * x j) = c * ∑ j, w j * x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  field_simp

/-- **Ratios are carried.** The ratio of two successor shares is
the ratio of the patience-weighted current shares. -/
theorem saveStep_ratio (w x : I → ℝ) {i j : I}
    (hsum : (∑ k, w k * x k) ≠ 0) (_hj : w j * x j ≠ 0) :
    ConstrainedShares.saveStep w x i
        / ConstrainedShares.saveStep w x j
      = (w i * x i) / (w j * x j) := by
  unfold ConstrainedShares.saveStep
  field_simp

/-- **NEGATIVE.** Distinct positive patience levels, one successor:
`(1, 2)` and `(2, 4)` at equal shares. -/
theorem level_not_identified_NEGATIVE :
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 2)
      ≠ (fun i : Fin 2 => if i = 0 then 2 else 4) ∧
    ConstrainedShares.saveStep (fun i : Fin 2 => if i = 0 then 1 else 2)
        (fun _ => 1 / 2)
      = ConstrainedShares.saveStep
          (fun i : Fin 2 => if i = 0 then 2 else 4) (fun _ => 1 / 2) := by
  refine ⟨fun h => by
    have := congrFun h 0
    norm_num at this, ?_⟩
  funext i
  fin_cases i <;>
    simp [ConstrainedShares.saveStep, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] <;> norm_num

/-- **Non-vacuity witness.** Weights `(1, 2)`, equal shares,
successor `(1/3, 2/3)`. -/
theorem witness_concrete :
    ConstrainedShares.saveStep (fun i : Fin 2 => if i = 0 then 1 else 2)
        (fun _ => 1 / 2)
      = fun i => if i = 0 then 1 / 3 else 2 / 3 := by
  funext i
  fin_cases i <;>
    simp [ConstrainedShares.saveStep, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] <;> norm_num

end PatienceScaleInvariance

#print axioms PatienceScaleInvariance.saveStep_scale_invariant
#print axioms PatienceScaleInvariance.saveStep_ratio
#print axioms PatienceScaleInvariance.level_not_identified_NEGATIVE
#print axioms PatienceScaleInvariance.witness_concrete
