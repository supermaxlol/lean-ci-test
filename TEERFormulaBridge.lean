/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonEndogenousExistence

/-!
# TEER regime bridge (Stage 1499)

Roadmap 1467--1516 (Full Formula), Stage 1499: `TEERFormulaBridge`. This is a
Integrated stage for that roadmap; it is integrated into the formal
library and it does not claim the neighbouring stages, which are
mentioned in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and wires `bridge_headline` to a landed result; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The landed leg is used in the bridge headline, not re-derived.

**Supplied:** stated output, stated upkeep, and the regime kernel inclusion.
**Derived:** the reproduction surplus threshold, regime membership transport, and the NEGATIVE.

**Built on.** `FiniteHorizonEndogenousExistence`, wired into the headline; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that TEER regimes nest in any measured economy; nesting is the supplied inclusion transported here. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `surplus_nonneg` is the scalar headline. `output_below_upkeep_NEGATIVE` drops `h : upkeep ≤ output` only. `witness_concrete` applies the headline. `bridge_witness` instantiates the kernel inclusion at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
-/


namespace TEERFormulaBridge

noncomputable section

/-- Reproduction surplus: output minus upkeep. -/
def reproductionSurplus (output upkeep : ℝ) : ℝ := output - upkeep

/-- Scalar headline: output at upkeep reproduces with non-negative surplus. -/
theorem surplus_nonneg {output upkeep : ℝ} (_hout : 0 ≤ output)
    (_hup : 0 ≤ upkeep) (h : upkeep ≤ output) :
    0 ≤ reproductionSurplus output upkeep := by
  unfold reproductionSurplus
  linarith [h]

/-- NEGATIVE: `h : upkeep ≤ output` is dropped from `surplus_nonneg`.
The sign hypotheses hold; reproduction fails. -/
theorem output_below_upkeep_NEGATIVE :
    (0:ℝ) ≤ 80 ∧ (0:ℝ) ≤ 100 ∧ ¬ (100:ℝ) ≤ 80 ∧
    ¬ (0:ℝ) ≤ reproductionSurplus 80 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    by norm_num [reproductionSurplus]⟩

/-- Witness: `surplus_nonneg` at stated numbers. -/
theorem witness_concrete :
    (0:ℝ) ≤ reproductionSurplus 120 100 ∧
    reproductionSurplus 120 100 = 20 :=
  ⟨surplus_nonneg (by norm_num) (by norm_num) (by norm_num),
    by norm_num [reproductionSurplus]⟩

/-- Bridge headline: corollary/instantiation of the existing theorem named in the audit; duplicate scalar content removed. PARTIAL interface only. -/
theorem bridge_headline {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) {m n : ℕ} (hmono : m ≤ n) :
    FiniteHorizonEndogenousExistence.KernelAt (P := P) par menu b n ⊆ FiniteHorizonEndogenousExistence.KernelAt (P := P) par menu b m :=
  FiniteHorizonEndogenousExistence.kernelAt_mono par menu b hmono

/-- Bridge witness: `bridge_headline` at the landed stationary witness economy.
This instantiates the inclusion; kernel membership is OPEN. -/
theorem bridge_witness :
    FiniteHorizonEndogenousExistence.KernelAt (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds 1 ⊆
      FiniteHorizonEndogenousExistence.KernelAt (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds 0 :=
  bridge_headline (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds (by norm_num)

#print axioms TEERFormulaBridge.reproductionSurplus
#print axioms TEERFormulaBridge.output_below_upkeep_NEGATIVE
#print axioms TEERFormulaBridge.witness_concrete
#print axioms TEERFormulaBridge.bridge_headline

#print axioms TEERFormulaBridge.surplus_nonneg
#print axioms TEERFormulaBridge.bridge_witness

end

end TEERFormulaBridge
