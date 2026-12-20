/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ConstitutionalChoiceAggregation1874

/-!
# Public governance capacity (Stage 1875)

Plan objective (Phase J): introduce the resources required
to implement, monitor and revise policy. A chosen policy
(Stages 1873-1874) is not self-executing: implementation
costs the proposal's cost, monitoring costs a named amount
per period, and revision -- the capacity to change the policy
when it fails, the Stage 1849/1872 amendment leg in fiscal
form -- costs a named amount that must be reserved, not
spent. Governance capacity is a budget plus staff, and
feasibility is the conjunction of the three resource legs,
in the same shape as the Stage 1861 institutional budget
inequality B^I >= C_verification + C_audit + C_appeal +
C_maintenance, whose canonical instance is composed here.
The Stage 1812 public balance of the derived policy is zero,
so this capacity cannot be funded from a current surplus in
the witness: it is a pre-funded stock, and the NEGATIVE
shows a vote-winning, constitutional policy becoming
infeasible when the stock is cut, and revision becoming
impossible when the revision reserve is spent on
implementation.

Overlap audit (exact): Stage 1873 `proposalA` cost and
choice, Stage 1861 `canonicalInstitutionalState` budget
inequality via `witness_1861`, Stage 1812 `headline_witness`
zero public balance composed. Capacity units here are Nat
administrative units, bridged to -- not identified with --
the Stage 1812 real-valued reserves; no exchange rate
between them is claimed. Superseded index draft for 1875:
0 keep as-is.

**Status: PARTIAL.** Costs and capacity stipulated; where
capacity comes from (taxation effort, staffing markets,
state-building) and its material adequacy OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged.
-/

namespace InstitutionalAccessControl

/-- Public governance capacity: a budget stock and staff,
against the three named uses. Data only. -/
structure GovernanceCapacity where
  budget : Nat
  staff : Nat
  deriving DecidableEq, Repr

/-- The three resource requirements of governing with a
policy: implement it, monitor it, retain the ability to
revise it. -/
structure GovernanceRequirements where
  implementCost : Nat
  monitorCost : Nat
  reviseCost : Nat
  staffNeeded : Nat
  deriving DecidableEq, Repr

/-- Feasibility: every leg funded, revision reserve intact,
staff sufficient. A conjunction, so each leg can fail
separately. -/
def GovernanceFeasible (c : GovernanceCapacity)
    (r : GovernanceRequirements) : Prop :=
  r.implementCost + r.monitorCost + r.reviseCost ≤ c.budget ∧
    r.staffNeeded ≤ c.staff ∧
    0 < r.reviseCost

/-- Requirements of the derived canonical policy: proposal
A's implementation cost from Stage 1873, monitoring 15,
revision reserve 10, staff 6. -/
def canonicalRequirements : GovernanceRequirements where
  implementCost := proposalA.cost
  monitorCost := 15
  reviseCost := 10
  staffNeeded := 6

/-- Canonical capacity: budget 80 (the Stage 1873 capacity
ceiling), staff 8. -/
def canonicalCapacity : GovernanceCapacity := ⟨80, 8⟩

/-- Feasibility is monotone in capacity: more budget and
staff never make a feasible policy infeasible. -/
theorem governanceFeasible_mono (c d : GovernanceCapacity)
    (r : GovernanceRequirements)
    (hb : c.budget ≤ d.budget) (hs : c.staff ≤ d.staff)
    (h : GovernanceFeasible c r) : GovernanceFeasible d r :=
  ⟨Nat.le_trans h.1 hb, Nat.le_trans h.2.1 hs, h.2.2⟩

/-- Each leg is bounded by the budget: feasibility implies
implementation, monitoring and revision are each affordable
on their own. -/
theorem governanceFeasible_legs (c : GovernanceCapacity)
    (r : GovernanceRequirements)
    (h : GovernanceFeasible c r) :
    r.implementCost ≤ c.budget ∧ r.monitorCost ≤ c.budget ∧
      r.reviseCost ≤ c.budget :=
  ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans
      (Nat.le_add_right _ _) h.1),
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans
      (Nat.le_add_right _ _) h.1),
    Nat.le_trans (Nat.le_add_left _ _) h.1⟩

/-- Headline (PARTIAL as a stage, proved in-model): the
derived policy A is governable at canonical capacity --
implement 40 + monitor 15 + revise 10 = 65 ≤ 80, staff
6 ≤ 8 -- alongside the Stage 1861 institutional budget
inequality on the same path and the Stage 1812 zero public
balance of the derived policy, so capacity is a stock
requirement, not a surplus claim. -/
theorem publicGovernanceCapacity1875_PARTIAL :
    GovernanceFeasible canonicalCapacity
        canonicalRequirements ∧
      canonicalRequirements.implementCost +
          canonicalRequirements.monitorCost +
          canonicalRequirements.reviseCost = 65 ∧
      canonicalInstitutionalState.costVerification +
          canonicalInstitutionalState.costAudit +
          canonicalInstitutionalState.costAppeal +
          canonicalInstitutionalState.costMaintenance ≤
        canonicalInstitutionalState.budget ∧
      GovernmentPolicyConditioned1812.publicBalance
          JointMarketOwnershipBalance1810.witnessPar1810 0
          JointMarketOwnershipBalance1810.witnessState1810
          (decodeProposal proposalA) = 0 ∧
      chooseProposal canonicalMechanism canonicalProposals =
        some proposalA := by
  refine ⟨⟨by decide, by decide, by decide⟩, by decide,
    witness_1861.2.1,
    governmentPolicyChoice1873_PARTIAL.2.2.2.2.1, by decide⟩

/-- Witness (Test A): monotonicity applied -- doubling the
budget and staff preserves feasibility of the derived
policy, by the general theorem. -/
theorem witness_1875 :
    GovernanceFeasible ⟨160, 16⟩ canonicalRequirements ∧
      canonicalRequirements.implementCost ≤
        canonicalCapacity.budget :=
  ⟨governanceFeasible_mono canonicalCapacity ⟨160, 16⟩
      canonicalRequirements (by decide) (by decide)
      publicGovernanceCapacity1875_PARTIAL.1,
    (governanceFeasible_legs canonicalCapacity
      canonicalRequirements
      publicGovernanceCapacity1875_PARTIAL.1).1⟩

/-- NEGATIVE (Test B, dropped capacity legs). Cut the budget
to 60 and the same chosen, constitutional, vote-winning
policy A is infeasible although implementation alone (40)
is affordable; spend the revision reserve (reviseCost 0
reserved) and feasibility fails on the revision leg even at
full budget; cut staff below need and it fails on staff.
Choice does not imply governability. -/
theorem capacity_leg_drop_NEGATIVE :
    ¬ GovernanceFeasible ⟨60, 8⟩ canonicalRequirements ∧
      canonicalRequirements.implementCost ≤ 60 ∧
      ¬ GovernanceFeasible canonicalCapacity
          { canonicalRequirements with reviseCost := 0 } ∧
      ¬ GovernanceFeasible ⟨80, 5⟩ canonicalRequirements ∧
      chooseProposal canonicalMechanism canonicalProposals =
        some proposalA := by
  refine ⟨by
      intro h
      have h1 := h.1
      simp [canonicalRequirements, proposalA] at h1, by decide, by
      intro h
      have h2 := h.2.2
      simp at h2, by
      intro h
      have h2 := h.2.1
      simp [canonicalRequirements] at h2, by decide⟩

-- Hollow audit (Test D): feasibility is not the budget field
-- renamed. The same budget 80 is feasible or not depending
-- on staff and on the revision reserve, and a larger budget
-- with no staff is infeasible while a smaller fully-staffed
-- budget is feasible.
theorem capacity_not_budget_field_hollow :
    GovernanceFeasible ⟨80, 8⟩ canonicalRequirements ∧
      ¬ GovernanceFeasible ⟨80, 0⟩ canonicalRequirements ∧
      ¬ GovernanceFeasible ⟨1000, 0⟩ canonicalRequirements ∧
      GovernanceFeasible ⟨65, 6⟩ canonicalRequirements := by
  refine ⟨⟨by decide, by decide, by decide⟩, by
      intro h
      have h2 := h.2.1
      simp [canonicalRequirements] at h2, by
      intro h
      have h2 := h.2.1
      simp [canonicalRequirements] at h2,
    ⟨by decide, by decide, by decide⟩⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.governanceFeasible_mono
#print axioms InstitutionalAccessControl.governanceFeasible_legs
#print axioms InstitutionalAccessControl.publicGovernanceCapacity1875_PARTIAL
#print axioms InstitutionalAccessControl.witness_1875
#print axioms InstitutionalAccessControl.capacity_leg_drop_NEGATIVE
#print axioms InstitutionalAccessControl.capacity_not_budget_field_hollow
