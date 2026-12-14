/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeOwnershipDistribution
import ControlRights
import UnilateralControl
import GovernedEconomy

/-!
# Governing the compute firm (Stage 1145)

Stage 1144 left open who chooses the issue rule, the grant and the fee. Here owners vote with their
shares (Stage 1081), a controller may hold a private benefit (Stage 1080), and votes may be capped
(Stage 1084).

* `cashflow_aligned`: an owner with stake `s > 0` and no private benefit gains from a change exactly
  when it raises the firm's value (Stage 1080).
* `fee_capture` (NEGATIVE): a controller who receives a fee `b` outside its stake approves a change
  that lowers the firm's value by `dV` whenever `s (-dV) < b`. The other owners lose
  `(1 - s)(-dV)`. A platform fee paid to the controller is such a benefit (Stage 1144 `fee_wedge`).
* `one_decision`: with quota at least one half, two disjoint coalitions cannot both carry a vote
  (Stage 1081).
* `cap_no_dictator`, `uncapped_dictator` (NEGATIVE): a cap `κ` with `κ ≤ q · (capped total)` leaves
  no single owner decisive; without it, an owner above the quota decides alone (Stage 1084).
* `grant_vote_transfers` (NEGATIVE): a coalition that votes a grant (`λ < 1`, `γ > 0`) moves
  `V₀ - p* = (1 - λ) γ p* > 0` from existing owners to the grant's recipients (Stages 887, 1144).
* `governed_rule_stable`: with equal patience the share-weighted vote on the issue rule never
  changes along the equilibrium (Stage 1127 `governed_vote_constant`, used as stated there).

**Built on.** Stage 1080 (`gain`, `aligned_iff`, `wedge_destroys`, `outside_loss`), Stage 1081
(`Decisive`, `quota_proper`), Stage 1084 (`cap_blocks`, `cap_dictator_contrast`), Stage 1144
(`grant_dilutes`, `fee_wedge`), Stage 1127.

**Status: PARTIAL.** Votes are taken on one change at a time; amendment procedures over many
dates and a vote retaken each date with unequal patience are OPEN (as in Stage 1127).

**Not claimed.** Any real voting rule or platform.
-/

namespace ComputeGovernance

open VotingPower

/-- **Aligned cash-flow rights.** -/
theorem cashflow_aligned {s dV : ℝ} (hs : 0 < s) : 0 < ControlRights.gain s dV 0 ↔ 0 < dV :=
  ControlRights.aligned_iff hs

/-- **NEGATIVE: a controller with a fee approves a value-destroying change.** -/
theorem fee_capture {s dV b V : ℝ} (h : s * (-dV) < b) :
    0 < ControlRights.gain s dV b ∧
      (1 - s) * (V + dV) - (1 - s) * V = -((1 - s) * (-dV)) :=
  ⟨ControlRights.wedge_destroys h, ControlRights.outside_loss⟩

/-- **One decision at a time.** -/
theorem one_decision {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {q : ℝ} (hq : 1 / 2 ≤ q) {S T : Finset ι} (hST : Disjoint S T) :
    ¬ (Decisive w q S ∧ Decisive w q T) :=
  quota_proper hw hq hST

/-- **A cap leaves no dictator.** -/
theorem cap_no_dictator {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {q κ : ℝ}
    (hκ : κ ≤ q * weight (UnilateralControl.capped w κ) Finset.univ) (i : ι) :
    ¬ Decisive (UnilateralControl.capped w κ) q {i} :=
  UnilateralControl.cap_blocks hκ i

/-- **NEGATIVE: without a cap, a large owner decides alone.** -/
theorem uncapped_dictator {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ} {q : ℝ} {i : ι}
    (h : q * weight w Finset.univ < w i) : Decisive w q {i} :=
  UnilateralControl.cap_dictator_contrast h

/-- **NEGATIVE: voting a grant transfers value away from existing owners.** -/
theorem grant_vote_transfers {V0 γ lam : ℝ} (hV : 0 < V0) (hγ : 0 < γ) (hl : lam < 1) :
    0 < V0 - NoArbitrageIssue.pstar V0 γ lam ∧
      V0 - NoArbitrageIssue.pstar V0 γ lam = (1 - lam) * γ * NoArbitrageIssue.pstar V0 γ lam := by
  obtain ⟨h1, h2⟩ := ComputeOwnershipDistribution.grant_dilutes hV hγ hl
  exact ⟨by linarith, h2⟩

/-- **With equal patience the voted rule is stable.** Stage 1127's result, restated. -/
alias governed_rule_stable := GovernedEconomy.governed_vote_constant

end ComputeGovernance

#print axioms ComputeGovernance.cashflow_aligned
#print axioms ComputeGovernance.fee_capture
#print axioms ComputeGovernance.one_decision
#print axioms ComputeGovernance.cap_no_dictator
#print axioms ComputeGovernance.uncapped_dictator
#print axioms ComputeGovernance.grant_vote_transfers
#print axioms ComputeGovernance.governed_rule_stable
