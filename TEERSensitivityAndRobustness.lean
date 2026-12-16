/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ParameterRobustness

/-!
# TEERSensitivityAndRobustness (Stage 1612)

TEER roadmap 1517--1616, Stage 1612: `TEERSensitivityAndRobustness`. Separate draft, not
integrated into the formal library. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `teer_sensitivity_and_robustness` is wired directly to the audit-named existing
theorem `ParameterRobustness.output_robust` (imported from `ParameterRobustness`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Duplicate scalar content reduced to the bridge/interface headline above plus the NEGATIVE and the concrete witness below; the remaining definition is kept only to state those two.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `robustnessMargin`, `robustnessMargin_below_required_NEGATIVE`, `teer_sensitivity_and_robustness`, `witness_concrete`.

**Supplied:** the hypotheses of `ParameterRobustness.output_robust` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `ParameterRobustness`: `ParameterRobustness.output_robust`, applied in `teer_sensitivity_and_robustness`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `ParameterRobustness.output_robust`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace TEERSensitivityAndRobustness

/-- Stage margin: robustness capacity available over capacity required. -/
def robustnessMargin (available required : ℝ) : ℝ := available - required

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem robustnessMargin_below_required_NEGATIVE :
    robustnessMargin 3 10 = -7 ∧ robustnessMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ robustnessMargin 3 10 := by
  unfold robustnessMargin
  norm_num

/-- Headline bridge/interface corollary: applies `ParameterRobustness.output_robust` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem teer_sensitivity_and_robustness {G : Type*} [inst : Fintype G] {A : G → G → ℝ} (h1 : (∀ (g j : G), 0 ≤ A g j)) (h2 : SelfReproduction.Productive A) :
    ∀ {xb c c' x x' : G → ℝ} {e : ℝ}, (∀ (g : G), |c' g - c g| ≤ e * (xb g - SelfReproduction.mulVec A xb g)) → (∀ (g : G), x g = SelfReproduction.mulVec A x g + c g) → (∀ (g : G), x' g = SelfReproduction.mulVec A x' g + c' g) → ∀ (g : G), |x' g - x g| ≤ e * xb g :=
  (@ParameterRobustness.output_robust G inst A h1 h2)

theorem witness_concrete :
    robustnessMargin 12 5 = 7 ∧ 0 ≤ robustnessMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold robustnessMargin
  norm_num

end TEERSensitivityAndRobustness

#print axioms TEERSensitivityAndRobustness.robustnessMargin
#print axioms TEERSensitivityAndRobustness.robustnessMargin_below_required_NEGATIVE
#print axioms TEERSensitivityAndRobustness.teer_sensitivity_and_robustness
#print axioms TEERSensitivityAndRobustness.witness_concrete
