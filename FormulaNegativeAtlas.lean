/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonEndogenousExistence
import PersistencePrediction
import DetachmentPrediction
import ComputeFormulaState
import AgencyUpstream
import LedgerContestability

/-!
# Atlas of formula negatives (Stage 1513)

Roadmap 1467--1516 (Full Formula), Stage 1513: `FormulaNegativeAtlas`. This is a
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

**Supplied:** the stated concrete counterexamples assembled from the formula stages.
**Derived:** their joint statement as one atlas theorem and a positive witness.

**Built on.** `FiniteHorizonEndogenousExistence`, wired into the headline, and Stages 1493, 1494, 1502, 1509 and 1510, imported for the atlas NEGATIVE and witness. No import cycle: none of those stages imports this stage.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that these are the only negatives; the atlas assembles stated ones, it does not claim completeness. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `negative_atlas_NEGATIVE` now imports and applies the same-model NEGATIVE theorems of Stages 1493, 1494, 1502, 1509 and 1510; no bare arithmetic leg remains. `witness_concrete` imports and applies their concrete witnesses. `bridge_witness` instantiates the kernel inclusion at the landed stationary witness economy; kernel membership is OPEN. No import cycle: none of the imported stages imports this stage. Status remains PARTIAL.
-/


namespace FormulaNegativeAtlas

noncomputable section

/-- NEGATIVE atlas: the imported same-model NEGATIVE theorems of
Stages 1493, 1494, 1502, 1509 and 1510, assembled by application.
Each leg drops one named hypothesis of its own scalar headline. -/
theorem negative_atlas_NEGATIVE :
    ((0:ℝ) < 1 ∧ (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 2 ∧ ¬ (2:ℝ) * 1 ≤ 1 ∧
      ¬ (0:ℝ) ≤ PersistencePrediction.remainingBuffer 1 1 2) ∧
    ((0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 3 ∧ ¬ (105:ℝ) ≤ 100 + 1 * 3 ∧
      ¬ DetachmentPrediction.detachment 105 100 ≤ 1 * 3) ∧
    ((0:ℝ) ≤ 90 ∧ (0:ℝ) ≤ 10 ∧ (0:ℝ) < 90 + 10 ∧ ¬ (90:ℝ) ≤ 10 ∧
      ¬ (1:ℝ) / 2 ≤ ComputeFormulaState.computeShare 90 10) ∧
    ((0:ℝ) ≤ 100 ∧ (0:ℝ) ≤ 10 ∧ (0:ℝ) ≤ 1 ∧ ¬ (100:ℝ) < 1 * 10 ∧
      ¬ (0:ℝ) < AgencyUpstream.upstreamSaving 100 10 1) ∧
    ((0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1 ∧
      ¬ (0:ℝ) ≤ -10 ∧
      ¬ (6:ℝ) ≤ LedgerContestability.doorTotal (-10) 1 1 1 1 6) :=
  ⟨PersistencePrediction.positive_buffer_exhausted_NEGATIVE,
    DetachmentPrediction.stale_valuation_detached_NEGATIVE,
    ComputeFormulaState.compute_minority_NEGATIVE,
    AgencyUpstream.short_horizon_upstream_fails_NEGATIVE,
    LedgerContestability.contest_le_total_recognise_necessary_NEGATIVE⟩

/-- Witness: the imported concrete witnesses of Stages 1493, 1494,
1502, 1509 and 1510, assembled by application. Each applies its own
scalar headline. -/
theorem witness_concrete :
    ((0:ℝ) ≤ PersistencePrediction.remainingBuffer 10 2 3 ∧
      PersistencePrediction.remainingBuffer 10 2 3 = 4) ∧
    (DetachmentPrediction.detachment 102 100 ≤ 1 * 3 ∧
      DetachmentPrediction.detachment 102 100 = 2) ∧
    ((1:ℝ) / 2 ≤ ComputeFormulaState.computeShare 50 50 ∧
      ComputeFormulaState.computeShare 50 50 = 1 / 2) ∧
    ((0:ℝ) < AgencyUpstream.upstreamSaving 100 10 20 ∧
      AgencyUpstream.upstreamSaving 100 10 20 = 100) ∧
    ((6:ℝ) ≤ LedgerContestability.doorTotal 1 2 3 4 5 6 ∧
      LedgerContestability.doorTotal 1 2 3 4 5 6 = 21) :=
  ⟨PersistencePrediction.witness_concrete,
    DetachmentPrediction.witness_concrete,
    ComputeFormulaState.witness_concrete,
    AgencyUpstream.witness_concrete,
    LedgerContestability.witness_concrete⟩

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

#print axioms FormulaNegativeAtlas.negative_atlas_NEGATIVE
#print axioms FormulaNegativeAtlas.witness_concrete
#print axioms FormulaNegativeAtlas.bridge_headline

#print axioms FormulaNegativeAtlas.bridge_witness

end

end FormulaNegativeAtlas
