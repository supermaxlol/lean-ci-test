/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Buffer to persistence prediction (Stage 1493)

Roadmap 1467--1516 (Full Formula), Stage 1493: `PersistencePrediction`. This is a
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

**Supplied:** the initial buffer, the per-step drift bound and the horizon.
**Derived:** the surviving buffer after the horizon, the exact persistence threshold, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that any measured buffer or drift takes these values; the prediction is the conditional implication. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `remaining_nonneg` is the scalar headline. `positive_buffer_exhausted_NEGATIVE` drops `h : n * d ≤ b` only. `witness_concrete` applies the headline. `bridge_witness` instantiates the kernel inclusion at the landed stationary witness economy; kernel membership is OPEN. Status remains PARTIAL.
-/


namespace PersistencePrediction

noncomputable section

/-- Buffer remaining after `n` steps of drift `d` from buffer `b`. -/
def remainingBuffer (b d n : ℝ) : ℝ := b - n * d

/-- Scalar headline: drift within the buffer leaves a non-negative buffer. -/
theorem remaining_nonneg {b d n : ℝ} (_hb : 0 < b) (_hd : 0 ≤ d)
    (_hn : 0 ≤ n) (h : n * d ≤ b) : 0 ≤ remainingBuffer b d n := by
  unfold remainingBuffer
  linarith [h]

/-- NEGATIVE: `h : n * d ≤ b` is dropped from `remaining_nonneg`.
The sign hypotheses hold; the persistence conclusion fails. -/
theorem positive_buffer_exhausted_NEGATIVE :
    (0:ℝ) < 1 ∧ (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 2 ∧ ¬ (2:ℝ) * 1 ≤ 1 ∧
    ¬ (0:ℝ) ≤ remainingBuffer 1 1 2 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [remainingBuffer]⟩

/-- Witness: `remaining_nonneg` at stated numbers. -/
theorem witness_concrete :
    (0:ℝ) ≤ remainingBuffer 10 2 3 ∧ remainingBuffer 10 2 3 = 4 :=
  ⟨remaining_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    by norm_num [remainingBuffer]⟩

/-- Bridge headline: corollary/instantiation of the existing theorem named in the audit; duplicate scalar content removed. PARTIAL interface only. -/
theorem bridge_headline {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) :
    WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b ⊆ InvariantDomainAndTruncation.InvariantStates (P := P) par menu b :=
  WholeDomainSuccessorClosure.kernel_subset_domain par menu b

/-- Bridge witness: `bridge_headline` at the landed stationary witness economy.
This instantiates the inclusion; kernel membership is OPEN. -/
theorem bridge_witness :
    WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds ⊆
      InvariantDomainAndTruncation.InvariantStates (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams
        EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds :=
  bridge_headline (P := Unit) EndogenousFiniteHorizonExistence.stationaryParams EndogenousDateConsistency.witnessMenu EndogenousDateConsistency.witnessBounds

#print axioms PersistencePrediction.remainingBuffer
#print axioms PersistencePrediction.positive_buffer_exhausted_NEGATIVE
#print axioms PersistencePrediction.witness_concrete
#print axioms PersistencePrediction.bridge_headline

#print axioms PersistencePrediction.remaining_nonneg
#print axioms PersistencePrediction.bridge_witness

end

end PersistencePrediction
