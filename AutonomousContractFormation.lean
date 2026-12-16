/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import AutomationOwnership

/-!
# Autonomous contract formation (Stage 1454)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 28 (1452--1456), ESC infrastructure for autonomous production, Stage 1454: `AutonomousContractFormation`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

Machine-mediated production generates contractual claims: a stated
quantity at a stated price, less any stated penalty for shortfall,
funded from escrow before settlement. Formation and funding are
different events in this layer. A formed contract states an exact
claim; settlement in full is possible exactly when escrow covers
that claim; and two formed contracts against the same output can
together claim more than the output is worth, however correctly each
was formed. The stage derives the claim, the funding condition and
the double-claim failure, leaving legal enforceability where it
belongs -- outside the arithmetic.

**Results.**

* `contract_claim_exact`: the claim is price times quantity minus penalty, in the stated form.
* `funding_condition`: escrow covers the claim exactly when the shortfall is non-positive, in the stated form.
* `penalty_reduces_claim`: a larger penalty weakly reduces the claim.
* `formed_but_underfunded_NEGATIVE (NEGATIVE)`: a formed claim of `90` against escrow of `50` leaves shortfall `40`; two claims of `70` against output value `100` over-claim by `40`.
* `autonomous_contract_formation (headline)`: claim, funding condition and penalty monotonicity joined.
* `cited_distribution_leg`: the landed Stage 250 distribution identity,
  cited whole, not re-derived.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** contract quantity, price, penalty, escrow balance and the value of the output claimed against. No offer, acceptance, identity, jurisdiction or enforcement process is supplied; formation is represented by the stated terms existing, not by a legal conclusion.
**Derived:** the contract claim, escrow shortfall and its sign condition, penalty monotonicity, the double-claim excess, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251) for landed distribution identities; landed ESC contract and settlement modules are the ancestors of this layer and neighbouring draft stages 1452, 1453, 1455 and 1456 are prose-cited only.

**Status: PARTIAL.** The stated-terms claim and funding layer is complete as stated. Not yet joined: contract formation as a legal or protocol process, default and renegotiation, priority among competing contracts, state-contingent terms, and settlement equilibrium (Stage 1456).

**Not claimed.** No claim that a formed machine contract is legally enforceable anywhere, that escrow funding will be provided, or any number about a real contract, platform or escrow.
-/

namespace AutonomousContractFormation

noncomputable section

/-- Contract claim: price times quantity minus penalty. -/
def contractClaim (price qty penalty : ℝ) : ℝ := price * qty - penalty

/-- Escrow shortfall against a claim. -/
def escrowShortfall (claim escrow : ℝ) : ℝ := claim - escrow

theorem contract_claim_exact (price qty penalty : ℝ) :
    contractClaim price qty penalty = price * qty - penalty := rfl

theorem funding_condition (claim escrow : ℝ) :
    claim ≤ escrow ↔ escrowShortfall claim escrow ≤ 0 := by
  unfold escrowShortfall
  constructor <;> intro h <;> linarith

theorem penalty_reduces_claim {price qty pen₁ pen₂ : ℝ}
    (h : pen₁ ≤ pen₂) :
    contractClaim price qty pen₂ ≤ contractClaim price qty pen₁ := by
  unfold contractClaim
  linarith

/-- NEGATIVE: correct formation does not fund a claim, and two
formed claims can over-claim one output. -/
theorem formed_but_underfunded_NEGATIVE :
    contractClaim 9 10 0 = 90 ∧ escrowShortfall 90 50 = 40 ∧
    (0 : ℝ) < escrowShortfall 90 50 ∧ (70 : ℝ) + 70 - 100 = 40 := by
  unfold contractClaim escrowShortfall
  norm_num

theorem autonomous_contract_formation (price qty penalty escrow : ℝ)
    (hpen : 0 ≤ penalty) :
    contractClaim price qty penalty = price * qty - penalty ∧
    (contractClaim price qty penalty ≤ escrow ↔
      escrowShortfall (contractClaim price qty penalty) escrow ≤ 0) ∧
    contractClaim price qty penalty ≤ contractClaim price qty 0 := by
  exact ⟨rfl, funding_condition _ _, penalty_reduces_claim hpen⟩

theorem witness_concrete :
    contractClaim 9 10 5 = 85 ∧ escrowShortfall 85 100 = -15 ∧
    escrowShortfall 85 100 ≤ 0 := by
  unfold contractClaim escrowShortfall
  norm_num

#print axioms AutonomousContractFormation.contractClaim
#print axioms AutonomousContractFormation.escrowShortfall
#print axioms AutonomousContractFormation.contract_claim_exact
#print axioms AutonomousContractFormation.funding_condition
#print axioms AutonomousContractFormation.penalty_reduces_claim
#print axioms AutonomousContractFormation.formed_but_underfunded_NEGATIVE
#print axioms AutonomousContractFormation.autonomous_contract_formation
#print axioms AutonomousContractFormation.witness_concrete

/-- Cited landed leg: with zero labour income, total household wealth is
exactly the distributed profit when ownership shares sum to one
(`OwnershipDistribution.total_wealth`, Stage 250). Cited, not re-derived. -/
theorem cited_distribution_leg {H : Type*} [Fintype H] (θ : H → ℝ) (Y : ℝ)
    (hθ : ∑ h, θ h = 1) :
    ∑ h, OwnershipDistribution.wealth (fun _ => 0) θ Y h = Y := by
  have h := OwnershipDistribution.total_wealth (fun _ => (0 : ℝ)) θ Y hθ
  simpa using h

#print axioms AutonomousContractFormation.cited_distribution_leg

end

end AutonomousContractFormation
