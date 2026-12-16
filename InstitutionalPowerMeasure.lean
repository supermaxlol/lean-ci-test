/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VotingPower

/-!
# Institutional power measure (Stage 1488)

Full Formula roadmap 1467--1516, Stage 1488: `InstitutionalPowerMeasure`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `institutionalPowerMeasure`
* `powerThresholdGap`
* `measure_pos`
* `measure_le_one`
* `positive_weight_below_threshold_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the actor weight, the total weight and the stated threshold.
**Derived:** the normalised measure, its bounds, and the NEGATIVE.

**Built on.** `VotingPower`: `Decisive`, `decisive_mono`, `single_decisive_iff`, `quota_proper`. Decisiveness is imported; this stage states the normalised institutional power measure and its threshold gap.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that normalised weight is realised political power, or a measured weight. Witness numbers are stated
numbers, not measurements.
-/

namespace InstitutionalPowerMeasure

noncomputable section

def institutionalPowerMeasure (weight : ℝ) (total : ℝ) : ℝ :=
  weight / total

def powerThresholdGap (weight : ℝ) (total : ℝ)
    (threshold : ℝ) : ℝ :=
  institutionalPowerMeasure weight total - threshold

theorem measure_pos (weight : ℝ) (total : ℝ)
    (h1 : 0 < weight) (h2 : 0 < total) :
    0 < institutionalPowerMeasure weight total := by
  unfold institutionalPowerMeasure
  exact div_pos h1 h2

theorem measure_le_one (weight : ℝ) (total : ℝ)
    (h1 : weight ≤ total) (h2 : 0 < total) :
    institutionalPowerMeasure weight total ≤ 1 := by
  unfold institutionalPowerMeasure
  exact (div_le_one h2).2 h1

/-- NEGATIVE: positive weight can sit below a stated power threshold. -/
theorem positive_weight_below_threshold_NEGATIVE :
    institutionalPowerMeasure 1 10 = 1 / 10 ∧
    powerThresholdGap 1 10 (1 / 2) = -2 / 5 ∧
    powerThresholdGap 1 10 (1 / 2) < 0 := by
  unfold powerThresholdGap institutionalPowerMeasure; norm_num

theorem headline (weight : ℝ) (total : ℝ)
    (h1 : 0 < weight) (h2 : weight ≤ total) (h3 : 0 < total) :
    0 < institutionalPowerMeasure weight total ∧
    institutionalPowerMeasure weight total ≤ 1 :=
  ⟨measure_pos weight total h1 h3, measure_le_one weight total h2 h3⟩

theorem witness_concrete :
    institutionalPowerMeasure 3 12 = 1 / 4 ∧
    powerThresholdGap 3 12 (1 / 5) = 1 / 20 := by
  unfold powerThresholdGap institutionalPowerMeasure; norm_num

/-- Cited landed leg, whole: `VotingPower.decisive_mono`. -/
theorem cited_leg {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i : ι, 0 ≤ w i) {q : ℝ} {S : Finset ι} {T : Finset ι}
    (hST : S ⊆ T) (hS : VotingPower.Decisive w q S) :
    VotingPower.Decisive w q T :=
  VotingPower.decisive_mono hw hST hS

#print axioms InstitutionalPowerMeasure.institutionalPowerMeasure
#print axioms InstitutionalPowerMeasure.powerThresholdGap
#print axioms InstitutionalPowerMeasure.measure_pos
#print axioms InstitutionalPowerMeasure.measure_le_one
#print axioms InstitutionalPowerMeasure.positive_weight_below_threshold_NEGATIVE
#print axioms InstitutionalPowerMeasure.headline
#print axioms InstitutionalPowerMeasure.witness_concrete
#print axioms InstitutionalPowerMeasure.cited_leg

end

end InstitutionalPowerMeasure
