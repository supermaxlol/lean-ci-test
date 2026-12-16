/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IdentificationLimits

/-!
# Formula identification (Stage 1489)

Full Formula roadmap 1467--1516, Stage 1489: `FormulaIdentification`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `identificationGap`
* `observableOf`
* `gap_zero_iff`
* `exact_gap_zero`
* `observable_not_identify_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the observed value, the predicted value and the tolerance.
**Derived:** the identification gap, exact identification, and the NEGATIVE.

**Built on.** `IdentificationLimits` (Stage 1313): `regime_not_identified_from_observables`, `more_of_same_data_no_help`, `identification_witness`. This stage states identification at a stated tolerance and preserves the non-identification NEGATIVE in miniature.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that fitting observables identifies the regime (Stage 1313 says it does not), or a measured parameter. Witness numbers are stated
numbers, not measurements.
-/

namespace FormulaIdentification

noncomputable section

def identificationGap (observed : ℝ) (predicted : ℝ) : ℝ :=
  observed - predicted

def observableOf (parameter : ℝ) : ℝ := parameter ^ 2

theorem gap_zero_iff (observed : ℝ) (predicted : ℝ) :
    identificationGap observed predicted = 0 ↔ observed = predicted := by
  unfold identificationGap; constructor <;> intro h <;> linarith

theorem exact_gap_zero (observed : ℝ) :
    identificationGap observed observed = 0 := by
  unfold identificationGap; ring

/-- NEGATIVE: two distinct parameters give one observable, so the
observable does not identify the parameter. -/
theorem observable_not_identify_NEGATIVE :
    observableOf 2 = observableOf (-2) ∧ (2 : ℝ) ≠ -2 ∧
    observableOf 2 = 4 := by
  unfold observableOf; norm_num

theorem headline (observed : ℝ) (predicted : ℝ)
    (h : observed = predicted) :
    identificationGap observed predicted = 0 ∧
    identificationGap observed observed = 0 :=
  ⟨(gap_zero_iff observed predicted).2 h, exact_gap_zero observed⟩

theorem witness_concrete :
    identificationGap 7 5 = 2 ∧ observableOf 3 = 9 := by
  unfold identificationGap observableOf; norm_num

/-- Cited landed leg, whole: regime not identified from observables
(`IdentificationLimits.regime_not_identified_from_observables`). -/
theorem cited_leg :
    IdentificationLimits.RegimeValid IdentificationLimits.r0Economy ∧
    IdentificationLimits.RegimeValid IdentificationLimits.r1Economy ∧
    IdentificationLimits.r0Economy ≠ IdentificationLimits.r1Economy :=
  ⟨IdentificationLimits.regime_not_identified_from_observables.1,
   IdentificationLimits.regime_not_identified_from_observables.2.1,
   IdentificationLimits.regime_not_identified_from_observables.2.2.2.2.2.2.1⟩

#print axioms FormulaIdentification.identificationGap
#print axioms FormulaIdentification.observableOf
#print axioms FormulaIdentification.gap_zero_iff
#print axioms FormulaIdentification.exact_gap_zero
#print axioms FormulaIdentification.observable_not_identify_NEGATIVE
#print axioms FormulaIdentification.headline
#print axioms FormulaIdentification.witness_concrete
#print axioms FormulaIdentification.cited_leg

end

end FormulaIdentification
