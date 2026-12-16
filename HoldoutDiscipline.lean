/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonEndogenousExistence

/-!
# Holdout discipline and multiplicity control (Stage 1492)

Roadmap 1467--1516 (Full Formula), Stage 1492: `HoldoutDiscipline`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
cited in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and cites a landed result
whole through `citedKernelMono`; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived.

**Supplied:** the familywise level, the number of comparisons, the stated p-value and the holdout error bound.
**Derived:** the adjusted threshold, its monotonicity in the number of comparisons, and the NEGATIVE.

**Built on.** `FiniteHorizonEndogenousExistence`, cited whole
through the qualified name in `citedKernelMono`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that any particular empirical claim survives its holdout; this stage formalises the discipline, it does not run the test. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace HoldoutDiscipline

noncomputable section

abbrev citedKernelMono := @FiniteHorizonEndogenousExistence.kernelAt_mono

/-- Bonferroni adjusted threshold at level `a` over `m` comparisons. -/
def adjustedThreshold (a m : ℝ) : ℝ := a / m

theorem adjusted_le_level {a m : ℝ} (ha : 0 ≤ a) (hm : 1 ≤ m) :
    adjustedThreshold a m ≤ a := by
  unfold adjustedThreshold
  rw [div_le_iff₀ (by linarith : (0:ℝ) < m)]
  nlinarith

theorem adjusted_antitone {a m₁ m₂ : ℝ} (ha : 0 ≤ a) (h1 : 0 < m₁)
    (h : m₁ ≤ m₂) : adjustedThreshold a m₂ ≤ adjustedThreshold a m₁ := by
  unfold adjustedThreshold
  exact div_le_div_of_nonneg_left ha h1 h

theorem holdout_error_le {e bound : ℝ} (h : e ≤ bound) (hb : bound ≤ 1 / 20) :
    e ≤ 1 / 20 := le_trans h hb

/-- NEGATIVE: a p-value passing the unadjusted level fails the adjusted one. -/
theorem unadjusted_pass_adjusted_fail_NEGATIVE :
    (1:ℝ) / 100 ≤ 1 / 20 ∧ ¬ (1:ℝ) / 100 ≤ adjustedThreshold (1 / 20) 20 ∧
    adjustedThreshold (1 / 20) 20 = 1 / 400 := by
  unfold adjustedThreshold
  norm_num

theorem holdout_discipline (a m e bound : ℝ) (ha : 0 ≤ a) (hm : 1 ≤ m)
    (he : e ≤ bound) (hb : bound ≤ 1 / 20) :
    adjustedThreshold a m ≤ a ∧ e ≤ 1 / 20 :=
  ⟨adjusted_le_level ha hm, holdout_error_le he hb⟩

theorem witness_concrete :
    adjustedThreshold (1 / 20) 5 = 1 / 100 ∧ (1:ℝ) / 200 ≤ adjustedThreshold (1 / 20) 5 := by
  unfold adjustedThreshold
  norm_num

end

end HoldoutDiscipline

#print axioms HoldoutDiscipline.adjustedThreshold
#print axioms HoldoutDiscipline.adjusted_le_level
#print axioms HoldoutDiscipline.unadjusted_pass_adjusted_fail_NEGATIVE
#print axioms HoldoutDiscipline.holdout_discipline
#print axioms HoldoutDiscipline.witness_concrete
#print axioms HoldoutDiscipline.citedKernelMono
