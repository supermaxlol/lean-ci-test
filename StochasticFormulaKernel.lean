/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Stochastic viability kernel (Stage 1500)

Roadmap 1467--1516 (Full Formula), Stage 1500: `StochasticFormulaKernel`. This is a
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

**Supplied:** the survival probability, the horizon, and the two stated buffer outcomes.
**Derived:** the survival product bound, the expected buffer bound, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim a stochastic kernel construction; this is the stated-probability layer over the landed kernel approximations. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `survivalProb` and `expectedBuffer` are the scalar definitions and `stochastic_scalar` is the headline. `stochastic_scalar_phalf_necessary_NEGATIVE` replaces the off-model NEGATIVE and drops `hphalf : p ≤ 1 / 2` only. `witness_concrete` applies the headline. `bridge_witness` instantiates the approximation inclusion at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
-/


namespace StochasticFormulaKernel

noncomputable section

/-- Stated two-step survival probability. -/
def survivalProb (p : ℝ) : ℝ := p ^ 2

/-- Stated expected buffer over good and bad outcomes. -/
def expectedBuffer (p good bad : ℝ) : ℝ := p * good + (1 - p) * bad

/-- Scalar headline: survival at most one half bounds two-step survival,
and a worse bad outcome bounds the expected buffer by the good outcome. -/
theorem stochastic_scalar {p good bad : ℝ} (hp0 : 0 ≤ p)
    (hphalf : p ≤ 1 / 2) (hbad : bad ≤ good) :
    survivalProb p ≤ 1 / 4 ∧ expectedBuffer p good bad ≤ good := by
  constructor
  · unfold survivalProb
    nlinarith [hp0, hphalf]
  · unfold expectedBuffer
    nlinarith [hp0, hphalf, hbad]

/-- NEGATIVE: `hphalf : p ≤ 1 / 2` is dropped from `stochastic_scalar`.
The other hypotheses hold; the headline conjunction fails. -/
theorem stochastic_scalar_phalf_necessary_NEGATIVE :
    (0:ℝ) ≤ 3 / 4 ∧ (4:ℝ) ≤ 10 ∧ ¬ (3:ℝ) / 4 ≤ 1 / 2 ∧
    ¬ (survivalProb (3 / 4) ≤ 1 / 4 ∧
      expectedBuffer (3 / 4) 10 4 ≤ 10) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro h
  norm_num [survivalProb] at h

/-- Witness: `stochastic_scalar` at stated numbers. -/
theorem witness_concrete :
    survivalProb (1 / 2) ≤ 1 / 4 ∧ expectedBuffer (1 / 2) 10 4 ≤ 10 :=
  stochastic_scalar (by norm_num) (by norm_num) (by norm_num)

/-- Bridge headline: corollary/instantiation of the existing theorem named in the audit; duplicate scalar content removed. PARTIAL interface only. -/
theorem bridge_headline {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) {m n : ℕ} (hmn : m ≤ n) :
    WholeDomainSuccessorClosure.KernelApprox (P := P) par menu b n ⊆ WholeDomainSuccessorClosure.KernelApprox (P := P) par menu b m :=
  WholeDomainSuccessorClosure.approx_antitone par menu b hmn

/-- Bridge witness: `bridge_headline` at the landed stationary witness economy.
This instantiates the inclusion; kernel membership is OPEN. -/
theorem bridge_witness :
    WholeDomainSuccessorClosure.KernelApprox (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds 1 ⊆
      WholeDomainSuccessorClosure.KernelApprox (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds 0 :=
  bridge_headline (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds (by norm_num)

#print axioms StochasticFormulaKernel.stochastic_scalar_phalf_necessary_NEGATIVE
#print axioms StochasticFormulaKernel.witness_concrete
#print axioms StochasticFormulaKernel.bridge_headline

#print axioms StochasticFormulaKernel.survivalProb
#print axioms StochasticFormulaKernel.expectedBuffer
#print axioms StochasticFormulaKernel.stochastic_scalar
#print axioms StochasticFormulaKernel.bridge_witness

end

end StochasticFormulaKernel
