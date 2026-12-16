/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Upstream agency (Stage 1509)

Roadmap 1467--1516 (Full Formula), Stage 1509: `AgencyUpstream`. This is a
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

**Supplied:** the stated redesign cost now, the stated downstream loss per period, and the horizon.
**Derived:** the net saving threshold for upstream redesign and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that upstream redesign pays in any particular life or institution; the threshold is derived, the inputs are supplied. The witness numbers are
illustrative stated numbers, not measurements.

**Priority 3 fix.** `upstreamSaving_pos` is the scalar headline. `short_horizon_upstream_fails_NEGATIVE` drops `h : cost < n * loss` only. `witness_concrete` applies the headline. Bridge-leg witness is OPEN: `bridge_headline` needs a `GoodStates` hypothesis that no landed source witness supplies for a non-vacuous good set. Status remains PARTIAL.
-/


namespace AgencyUpstream

noncomputable section

/-- Net saving of upstream redesign over `n` periods. -/
def upstreamSaving (cost loss n : ℝ) : ℝ := n * loss - cost

/-- Scalar headline: downstream loss over the horizon above the
redesign cost gives positive net saving. -/
theorem upstreamSaving_pos {cost loss n : ℝ} (_hcost : 0 ≤ cost)
    (_hloss : 0 ≤ loss) (_hn : 0 ≤ n) (h : cost < n * loss) :
    0 < upstreamSaving cost loss n := by
  unfold upstreamSaving
  linarith [h]

/-- NEGATIVE: `h : cost < n * loss` is dropped from
`upstreamSaving_pos`. The sign hypotheses hold; saving fails. -/
theorem short_horizon_upstream_fails_NEGATIVE :
    (0:ℝ) ≤ 100 ∧ (0:ℝ) ≤ 10 ∧ (0:ℝ) ≤ 1 ∧ ¬ (100:ℝ) < 1 * 10 ∧
    ¬ (0:ℝ) < upstreamSaving 100 10 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [upstreamSaving]⟩

/-- Witness: `upstreamSaving_pos` at stated numbers. -/
theorem witness_concrete :
    (0:ℝ) < upstreamSaving 100 10 20 ∧ upstreamSaving 100 10 20 = 100 :=
  ⟨upstreamSaving_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    by norm_num [upstreamSaving]⟩

/-- Bridge headline: corollary/instantiation of the existing theorem named in the audit; duplicate scalar content removed. PARTIAL interface only. -/
theorem bridge_headline {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) (Sgood : Set (ESCBookBudgetDynamics.EndogenousState I P J)) (hSgood : EndogenousFiniteHorizonExistence.GoodStates par menu b Sgood) :
    Sgood ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b :=
  WholeDomainSuccessorClosure.kernel_maximal par menu b Sgood hSgood

#print axioms AgencyUpstream.upstreamSaving
#print axioms AgencyUpstream.short_horizon_upstream_fails_NEGATIVE
#print axioms AgencyUpstream.witness_concrete
#print axioms AgencyUpstream.bridge_headline

#print axioms AgencyUpstream.upstreamSaving_pos

end

end AgencyUpstream
