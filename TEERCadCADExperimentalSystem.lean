/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReproducibleEconomicExperiments

/-!
# TEERCadCADExperimentalSystem (Stage 1611)

TEER roadmap 1517--1616, Stage 1611: `TEERCadCADExperimentalSystem`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `teer_cadcad_experimental_system` is wired directly to the audit-named existing
theorem `ReproducibleEconomicExperiments.trace_length` (imported from `ReproducibleEconomicExperiments`): it applies that theorem to
the same objects and derives the equality read right-to-left. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `experimentMargin`, `experimentMargin_nonneg_iff`, `experimentMargin_mono_available`, `experimentMargin_below_required_NEGATIVE`, `teer_cadcad_experimental_system`, `witness_concrete`.

**Supplied:** the hypotheses of `ReproducibleEconomicExperiments.trace_length` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `ReproducibleEconomicExperiments`: `ReproducibleEconomicExperiments.trace_length`, applied in `teer_cadcad_experimental_system`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `ReproducibleEconomicExperiments.trace_length`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace TEERCadCADExperimentalSystem

/-- Stage margin: experiment capacity available over capacity required. -/
def experimentMargin (available required : ℝ) : ℝ := available - required

theorem experimentMargin_nonneg_iff (available required : ℝ) :
    0 ≤ experimentMargin available required ↔ required ≤ available := by
  unfold experimentMargin
  constructor <;> intro h <;> linarith

theorem experimentMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    experimentMargin a₁ required ≤ experimentMargin a₂ required := by
  unfold experimentMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem experimentMargin_below_required_NEGATIVE :
    experimentMargin 3 10 = -7 ∧ experimentMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ experimentMargin 3 10 := by
  unfold experimentMargin
  norm_num

/-- Headline bridge/interface corollary: applies `ReproducibleEconomicExperiments.trace_length` to the
same objects and derives the equality read right-to-left. -/
theorem teer_cadcad_experimental_system (step : ReproducibleEconomicExperiments.ExperimentSpec → Nat → ReproducibleEconomicExperiments.EconState → ReproducibleEconomicExperiments.EconState) (spec : ReproducibleEconomicExperiments.ExperimentSpec) :
    spec.horizon + 1 = (ReproducibleEconomicExperiments.runExperiment step spec).length :=
  ((@ReproducibleEconomicExperiments.trace_length step spec)).symm

theorem witness_concrete :
    experimentMargin 12 5 = 7 ∧ 0 ≤ experimentMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold experimentMargin
  norm_num

end TEERCadCADExperimentalSystem

#print axioms TEERCadCADExperimentalSystem.experimentMargin
#print axioms TEERCadCADExperimentalSystem.experimentMargin_nonneg_iff
#print axioms TEERCadCADExperimentalSystem.experimentMargin_mono_available
#print axioms TEERCadCADExperimentalSystem.experimentMargin_below_required_NEGATIVE
#print axioms TEERCadCADExperimentalSystem.teer_cadcad_experimental_system
#print axioms TEERCadCADExperimentalSystem.witness_concrete
