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
# TEER experimental system record (Stage 1611)

Roadmap TEER 1517--1616, Stage 1611: `TEERCadCADExperimentalSystem`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `teer_cadcad_experimental_system` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the experiment step, the experiment specification, and the capacity quantities.
**Derived:** that the experiment trace has horizon plus one states, the capacity threshold, and the NEGATIVE.

**Built on.** `ReproducibleEconomicExperiments`, cited whole through the exact qualified name
`ReproducibleEconomicExperiments.trace_length` in `cited_leg`, which the headline theorem applies.
Draft 1463 (comparative simulation note) and drafts 1493--1495 are prose-cited only; no experiment object is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No dynamic experiment is run and no simulation result is claimed in this file; it is a Lean gate record for the experimental system only. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace TEERCadCADExperimentalSystem

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @ReproducibleEconomicExperiments.trace_length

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

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem teer_cadcad_experimental_system (step : ReproducibleEconomicExperiments.ExperimentSpec → Nat →
      ReproducibleEconomicExperiments.EconState →
      ReproducibleEconomicExperiments.EconState)
    (spec : ReproducibleEconomicExperiments.ExperimentSpec)
    {available required : ℝ} (hm : required ≤ available) :
    (ReproducibleEconomicExperiments.runExperiment step spec).length =
        spec.horizon + 1 ∧
      0 ≤ experimentMargin available required :=
  ⟨cited_leg step spec, (experimentMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    experimentMargin 12 5 = 7 ∧ 0 ≤ experimentMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold experimentMargin
  norm_num

end TEERCadCADExperimentalSystem

#print axioms TEERCadCADExperimentalSystem.cited_leg
#print axioms TEERCadCADExperimentalSystem.experimentMargin_nonneg_iff
#print axioms TEERCadCADExperimentalSystem.experimentMargin_mono_available
#print axioms TEERCadCADExperimentalSystem.experimentMargin_below_required_NEGATIVE
#print axioms TEERCadCADExperimentalSystem.teer_cadcad_experimental_system
#print axioms TEERCadCADExperimentalSystem.witness_concrete
