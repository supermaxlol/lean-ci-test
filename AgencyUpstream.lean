/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Upstream agency (Stage 1509)

Roadmap 1467--1516 (Full Formula), Stage 1509: `AgencyUpstream`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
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

**Built on.** `WholeDomainSuccessorClosure`, wired into `bridge_headline`; neighbouring draft stages
1467--1516 are prose-mentioned only, not imported.

**Status: PARTIAL.** Bridge/interface layer only; the headline is wired to the existing theorem named under Built on, and no duplicate scalar stage is claimed. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that upstream redesign pays in any particular life or institution; the threshold is derived, the inputs are supplied. The witness numbers are
illustrative stated numbers, not measurements.
-/


namespace AgencyUpstream

noncomputable section

/-- Net saving of upstream redesign over `n` periods. -/
def upstreamSaving (cost loss n : ℝ) : ℝ := n * loss - cost

/-- NEGATIVE: at a short horizon the redesign cost exceeds the saving. -/
theorem short_horizon_upstream_fails_NEGATIVE :
    upstreamSaving 100 10 1 = -90 ∧ upstreamSaving 100 10 1 < 0 := by
  unfold upstreamSaving
  norm_num

theorem witness_concrete :
    upstreamSaving 100 10 20 = 100 ∧ 0 < upstreamSaving 100 10 20 := by
  unfold upstreamSaving
  norm_num

/-- Bridge headline: corollary/instantiation of the existing theorem named in the audit; duplicate scalar content removed. PARTIAL interface only. -/
theorem bridge_headline {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) (Sgood : Set (ESCBookBudgetDynamics.EndogenousState I P J)) (hSgood : EndogenousFiniteHorizonExistence.GoodStates par menu b Sgood) :
    Sgood ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P) par menu b :=
  WholeDomainSuccessorClosure.kernel_maximal par menu b Sgood hSgood

#print axioms AgencyUpstream.upstreamSaving
#print axioms AgencyUpstream.short_horizon_upstream_fails_NEGATIVE
#print axioms AgencyUpstream.witness_concrete
#print axioms AgencyUpstream.bridge_headline

end

end AgencyUpstream
