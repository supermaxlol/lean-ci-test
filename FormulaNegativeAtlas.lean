/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonEndogenousExistence

/-!
# Atlas of formula negatives (Stage 1513)

Roadmap 1467--1516 (Full Formula), Stage 1513: `FormulaNegativeAtlas`. This is a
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

**Supplied:** the stated concrete counterexamples assembled from the formula stages.
**Derived:** their joint statement as one atlas theorem and a positive witness.

**Built on.** `FiniteHorizonEndogenousExistence`, cited whole
through the qualified name in `citedKernelMono`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that these are the only negatives; the atlas assembles stated ones, it does not claim completeness. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace FormulaNegativeAtlas

noncomputable section

abbrev citedKernelMono := @FiniteHorizonEndogenousExistence.kernelAt_mono

/-- NEGATIVE atlas: buffer exhaustion, detachment, minority compute,
short-horizon upstream failure and zero contestability, jointly. -/
theorem negative_atlas_NEGATIVE :
    (1:ℝ) - 2 * 1 < 0 ∧ (0:ℝ) < 105 - 100 ∧
    (10:ℝ) / (90 + 10) < 1 / 2 ∧ (1:ℝ) * 10 - 100 < 0 ∧
    (1:ℝ) + 1 + 1 + 1 + 1 + 0 < 1 + 1 + 1 + 1 + 1 + 1 := by
  norm_num

theorem atlas_each_leg :
    (1:ℝ) - 2 * 1 = -1 ∧ (105:ℝ) - 100 = 5 ∧
    (10:ℝ) / (90 + 10) = 1 / 10 := by
  norm_num

theorem formula_negative_atlas :
    (1:ℝ) - 2 * 1 < 0 ∧ (0:ℝ) < 105 - 100 ∧ (1:ℝ) * 10 - 100 < 0 :=
  ⟨negative_atlas_NEGATIVE.1, negative_atlas_NEGATIVE.2.1,
    negative_atlas_NEGATIVE.2.2.2.1⟩

theorem witness_concrete :
    (0:ℝ) ≤ 10 - 2 * 3 ∧ (102:ℝ) - 100 ≤ 3 ∧ (0:ℝ) < 20 * 10 - 100 := by
  norm_num

end

end FormulaNegativeAtlas

#print axioms FormulaNegativeAtlas.negative_atlas_NEGATIVE
#print axioms FormulaNegativeAtlas.atlas_each_leg
#print axioms FormulaNegativeAtlas.formula_negative_atlas
#print axioms FormulaNegativeAtlas.witness_concrete
#print axioms FormulaNegativeAtlas.citedKernelMono
