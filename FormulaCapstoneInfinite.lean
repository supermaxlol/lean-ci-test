/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Infinite formula capstone (Stage 1512)

Roadmap 1467--1516 (Full Formula), Stage 1512: `FormulaCapstoneInfinite`. This is a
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

**Supplied:** a stated buffer sequence non-negative at every horizon and the landed approximation antitonicity, bridge_headline.
**Derived:** the all-horizons assembly and the NEGATIVE separating finite checks from all horizons.

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that a real buffer sequence stays non-negative; that is the supplied all-horizons hypothesis. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `allHorizons` and `all_horizons_of_nonneg` are the scalar definition and headline. `finite_checks_not_infinite_NEGATIVE` drops the all-horizons hypothesis `h` only; finite checks hold and horizon eight fails. `witness_concrete` applies the headline. `bridge_witness` instantiates the approximation inclusion at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
-/


namespace FormulaCapstoneInfinite

noncomputable section

/-- Stated all-horizons buffer condition. -/
def allHorizons (buffer : ℕ → ℝ) : Prop := ∀ n : ℕ, 0 ≤ buffer n

/-- Scalar headline: non-negativity at every horizon is the
all-horizons condition. -/
theorem all_horizons_of_nonneg {buffer : ℕ → ℝ}
    (h : ∀ n : ℕ, 0 ≤ buffer n) : allHorizons buffer :=
  h

/-- NEGATIVE: the all-horizons hypothesis `h` is dropped from
`all_horizons_of_nonneg`. Finite checks to horizon seven hold;
the all-horizons conclusion fails at horizon eight. -/
theorem finite_checks_not_infinite_NEGATIVE :
    (∀ n : ℕ, n ≤ 7 → (0:ℝ) ≤ 7 - n) ∧
    ¬ (∀ n : ℕ, (0:ℝ) ≤ 7 - n) ∧
    ¬ allHorizons (fun n : ℕ => 7 - n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have h : (n : ℝ) ≤ 7 := by exact_mod_cast hn
    linarith
  · intro h
    have h8 := h 8
    norm_num at h8
  · intro h
    have h8 := h 8
    norm_num [allHorizons] at h8

/-- Witness: `all_horizons_of_nonneg` at the halving buffer. -/
theorem witness_concrete : allHorizons (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
  all_horizons_of_nonneg (fun n => by positivity)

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

#print axioms FormulaCapstoneInfinite.finite_checks_not_infinite_NEGATIVE
#print axioms FormulaCapstoneInfinite.witness_concrete
#print axioms FormulaCapstoneInfinite.bridge_headline

#print axioms FormulaCapstoneInfinite.allHorizons
#print axioms FormulaCapstoneInfinite.all_horizons_of_nonneg
#print axioms FormulaCapstoneInfinite.bridge_witness

end

end FormulaCapstoneInfinite
