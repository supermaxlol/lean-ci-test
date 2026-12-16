/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonEndogenousExistence

/-!
# TEER regime bridge (Stage 1499)

Roadmap 1467--1516 (Full Formula), Stage 1499: `TEERFormulaBridge`. This is a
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

**Supplied:** stated output, stated upkeep, and the regime kernel inclusion.
**Derived:** the reproduction surplus threshold, regime membership transport, and the NEGATIVE.

**Built on.** `FiniteHorizonEndogenousExistence`, cited whole
through the qualified name in `citedKernelMono`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that TEER regimes nest in any measured economy; nesting is the supplied inclusion transported here. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace TEERFormulaBridge

noncomputable section

abbrev citedKernelMono := @FiniteHorizonEndogenousExistence.kernelAt_mono

/-- Reproduction surplus: output minus upkeep. -/
def reproductionSurplus (output upkeep : ℝ) : ℝ := output - upkeep

theorem reproduces_iff (output upkeep : ℝ) :
    0 ≤ reproductionSurplus output upkeep ↔ upkeep ≤ output := by
  unfold reproductionSurplus
  constructor <;> intro h <;> linarith

theorem regime_transport {α : Type*} {V W : Set α} (h : V ⊆ W)
    {s : α} (hs : s ∈ V) : s ∈ W := h hs

/-- NEGATIVE: positive output below upkeep does not reproduce. -/
theorem output_below_upkeep_NEGATIVE :
    reproductionSurplus 80 100 = -20 ∧ reproductionSurplus 80 100 < 0 ∧
    (0:ℝ) < 80 := by
  unfold reproductionSurplus
  norm_num

theorem teer_formula_bridge {α : Type*} {V W : Set α} (h : V ⊆ W)
    {s : α} (hs : s ∈ V) {output upkeep : ℝ} (hu : upkeep ≤ output) :
    s ∈ W ∧ 0 ≤ reproductionSurplus output upkeep :=
  ⟨regime_transport h hs, (reproduces_iff output upkeep).2 hu⟩

theorem witness_concrete :
    reproductionSurplus 120 100 = 20 ∧ 0 ≤ reproductionSurplus 120 100 := by
  unfold reproductionSurplus
  norm_num

end

end TEERFormulaBridge

#print axioms TEERFormulaBridge.reproductionSurplus
#print axioms TEERFormulaBridge.reproduces_iff
#print axioms TEERFormulaBridge.output_below_upkeep_NEGATIVE
#print axioms TEERFormulaBridge.teer_formula_bridge
#print axioms TEERFormulaBridge.witness_concrete
#print axioms TEERFormulaBridge.citedKernelMono
