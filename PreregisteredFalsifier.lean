/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IdentificationLimits

/-!
# Preregistered falsifier (Stage 1491)

Full Formula roadmap 1467--1516, Stage 1491: `PreregisteredFalsifier`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `falsificationMargin`
* `falsifiedAt`
* `falsified_iff_margin_pos`
* `exact_not_falsified`
* `inside_tolerance_not_falsified_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the preregistered prediction, the tolerance fixed in advance, and the observed value.
**Derived:** the falsification margin, when the falsifier fires, and the NEGATIVE.

**Built on.** `IdentificationLimits` (Stage 1313): `more_of_same_data_no_help`, `regime_not_identified_from_observables`, `identification_not_estimation`. This stage states the preregistered falsifier as a tolerance test fixed before observation; it is a formal statement, not an empirical result.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that any prediction has been falsified or confirmed on real data, or that tolerance may be chosen after observation. Witness numbers are stated
numbers, not measurements.
-/

namespace PreregisteredFalsifier

noncomputable section

def falsificationMargin (prediction : ℝ) (observed : ℝ)
    (tolerance : ℝ) : ℝ :=
  |prediction - observed| - tolerance

def falsifiedAt (prediction : ℝ) (observed : ℝ)
    (tolerance : ℝ) : Prop :=
  tolerance < |prediction - observed|

theorem falsified_iff_margin_pos (prediction : ℝ) (observed : ℝ)
    (tolerance : ℝ) :
    falsifiedAt prediction observed tolerance ↔
      0 < falsificationMargin prediction observed tolerance := by
  unfold falsifiedAt falsificationMargin
  constructor <;> intro h <;> linarith

theorem exact_not_falsified (prediction : ℝ) (tolerance : ℝ)
    (h : 0 ≤ tolerance) :
    ¬ falsifiedAt prediction prediction tolerance := by
  unfold falsifiedAt
  simp only [sub_self, abs_zero]
  linarith

/-- NEGATIVE: a nonzero error inside the preregistered tolerance does
not fire the falsifier. -/
theorem inside_tolerance_not_falsified_NEGATIVE :
    ¬ falsifiedAt 10 11 2 ∧ falsificationMargin 10 11 2 = -1 ∧
    (10 : ℝ) ≠ 11 := by
  unfold falsifiedAt falsificationMargin; norm_num

theorem headline (prediction : ℝ) (observed : ℝ) (tolerance : ℝ)
    (h : tolerance < |prediction - observed|) :
    falsifiedAt prediction observed tolerance ∧
    0 < falsificationMargin prediction observed tolerance :=
  ⟨h, (falsified_iff_margin_pos prediction observed tolerance).1 h⟩

theorem witness_concrete :
    falsifiedAt 10 15 2 ∧ falsificationMargin 10 15 2 = 3 := by
  unfold falsifiedAt falsificationMargin; norm_num

/-- Cited landed leg, whole: more of the same data does not identify
(`IdentificationLimits.more_of_same_data_no_help`). -/
theorem cited_leg :
    ∀ β : Type*, ∀ g : ObservableMap.ObservableVector → β,
      g (IdentificationLimits.regimeObservables
          IdentificationLimits.r0Economy) =
        g (IdentificationLimits.regimeObservables
          IdentificationLimits.r1Economy) :=
  IdentificationLimits.more_of_same_data_no_help.1

#print axioms PreregisteredFalsifier.falsificationMargin
#print axioms PreregisteredFalsifier.falsifiedAt
#print axioms PreregisteredFalsifier.falsified_iff_margin_pos
#print axioms PreregisteredFalsifier.exact_not_falsified
#print axioms PreregisteredFalsifier.inside_tolerance_not_falsified_NEGATIVE
#print axioms PreregisteredFalsifier.headline
#print axioms PreregisteredFalsifier.witness_concrete
#print axioms PreregisteredFalsifier.cited_leg

end

end PreregisteredFalsifier
