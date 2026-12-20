/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PublicGovernanceCapacity1875
import EndogenousRuleTransition1872

/-!
# Government-private institution interaction (Stage 1876)

Plan objective (Phase J): connect government, private
gatekeepers, households and firms on one transition system.
One step of the coupled system takes: the institutional
state (Phases A-G, viability preserved by the Stage 1863
maintenance trajectory), the government mechanism's derived
policy applied through Stage 1812 public accounting on the
Stage 1803/1810 dated path (households), the private
financing gatekeeper's rent and wealth successor (Stages
1866-1868, firms/bank), the registry's information
accumulation (Stage 1868), the endogenous rule transition
(Stage 1872, Phase I), and governance capacity feasibility
(Stage 1875). No leg is a fresh copy: each successor
component is the earlier stage's own function applied to the
same canonical objects, so the transition is one system, not
five parallel ones.

Honest boundary: the legs are coupled by composition on one
state, not yet by feedback -- this step's rent does not
change this step's ballots, and the derived policy does not
change this step's production or prices (the Stage 1812
boundary). Feedback over steps is Stages 1877-1879;
within-step general equilibrium is OPEN.

Overlap audit (exact): Stage 1863 `trajectory` /
`maintenance_trajectory_viable`, Stage 1812 `publicSuccessor`
/ `headline_witness` / `unfunded_policy_NEGATIVE`, Stage 1867
`wealthAfterRent`, Stage 1868 `accumulateSteps`, Stage 1872
`gammaRuleTransition` / `endogenousRuleTransition1872_PARTIAL`,
Stage 1836 `facility_drop_blocks_network_NEGATIVE`, Stage
1875 feasibility composed. This is the first Phase J module
importing Phase I (1872), completing exact A-I composition
on the common path. Superseded index draft for 1876:
0 keep as-is.

**Status: PARTIAL.** One composed step proved in-model;
feedback, firm response and price formation OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged.
-/

namespace InstitutionalAccessControl

/-- One coupled political-economic state: institutional
state, derived policy proposal, private gatekeeper and
registry resource profiles, public state, governance
capacity. Data only; every successor component below is an
earlier stage's function. -/
structure PoliticalEconomyState where
  inst : InstitutionalState
  proposal : PolicyProposal
  gatekeeper : ControlResources
  registryRes : ControlResources
  pub : GovernmentPolicyConditioned1812.PublicState
  capacity : GovernanceCapacity

/-- Canonical coupled state on the common path. -/
def canonicalPEState : PoliticalEconomyState where
  inst := canonicalInstitutionalState
  proposal := proposalA
  gatekeeper := convertWealthToInfra bankResources 4
  registryRes := registryResources
  pub := GovernmentPolicyConditioned1812.witnessPublic
  capacity := canonicalCapacity

/-- One coupled transition step: institutional successor by
the Stage 1863 maintenance trajectory under a named
disturbance, policy re-derived by the Stage 1873 mechanism,
gatekeeper wealth after Stage 1867 rent, registry
information after Stage 1868 accumulation, public successor
by Stage 1812 accounting at depreciation 1/2, capacity
unchanged. -/
noncomputable def peStep (m : GovernmentMechanism)
    (ξ : Disturbance) (s : PoliticalEconomyState) :
    PoliticalEconomyState where
  inst := trajectory maintenancePolicy (fun _ => ξ) s.inst 1
  proposal :=
    match chooseProposal m canonicalProposals with
    | some p => p
    | none => s.proposal
  gatekeeper :=
    wealthAfterRent s.gatekeeper canonicalFinancingGateEconomics
  registryRes := accumulateSteps s.registryRes 3 1 1
  pub := GovernmentPolicyConditioned1812.publicSuccessor
    JointMarketOwnershipBalance1810.witnessPar1810 0
    JointMarketOwnershipBalance1810.witnessState1810
    (decodeProposal s.proposal) s.pub (1 / 2)
  capacity := s.capacity

/-- Headline (PARTIAL as a stage, proved in-model): one
coupled step from the canonical state. Institutional
viability is preserved under any named disturbance (1863);
the mechanism re-derives proposal A (1873) and it is
governable at canonical capacity (1875); the gatekeeper's
wealth rises to 18 through rent on the critical gate
(1866-1868) while the farmer remains herd claimant; registry
information accumulates 8 to 10 (1868); the public successor
is Kg 5/4, Rg 1 under the derived policy (1812); and the
rule transition adopts rulebook version 2 with political
influence bounded by countervailing capacity (1872). -/
theorem governmentPrivateInteraction1876_PARTIAL :
    (∀ ξ : Disturbance,
      InstitutionalViability
        (peStep canonicalMechanism ξ canonicalPEState).inst) ∧
      (peStep canonicalMechanism Disturbance.none
        canonicalPEState).proposal = proposalA ∧
      GovernanceFeasible canonicalPEState.capacity
        canonicalRequirements ∧
      (peStep canonicalMechanism Disturbance.none
        canonicalPEState).gatekeeper.wealth = 18 ∧
      herdClaim.claimant = farmer ∧
      CriticalGate canonicalNetwork 7 0 8 ∧
      (peStep canonicalMechanism Disturbance.none
        canonicalPEState).registryRes.infoStock = 10 ∧
      (peStep canonicalMechanism Disturbance.none
        canonicalPEState).pub.Kg = 5 / 4 ∧
      (peStep canonicalMechanism Disturbance.none
        canonicalPEState).pub.Rg = 1 ∧
      gammaRuleTransition canonicalTransitionState =
        rulebookV2 ∧
      politicalInfluence canonicalTransitionState ≤
        oversightCapacity canonicalTransitionState.gov +
          canonicalTransitionState.stateCapacity := by
  refine ⟨fun ξ => maintenance_trajectory_viable
        canonicalInstitutionalState
        canonical_institutional_viability (fun _ => ξ) 1, ?_,
    publicGovernanceCapacity1875_PARTIAL.1, ?_, rfl,
    criticalGateIdentification1834_PARTIAL.1, ?_, ?_, ?_,
    endogenousRuleTransition1872_PARTIAL.1,
    endogenousRuleTransition1872_PARTIAL.2.2.2.2.1⟩
  · have h : chooseProposal canonicalMechanism
        canonicalProposals = some proposalA := by decide
    simp [peStep, canonicalPEState, h]
  · simp [peStep, canonicalPEState, wealthAfterRent,
      canonicalFinancingGateEconomics, accessRent, rentPerUser,
      convertWealthToInfra, bankResources]
  · simp [peStep, canonicalPEState, accumulateSteps,
      accumulateInfo, registryResources]
  · show (GovernmentPolicyConditioned1812.publicSuccessor
        JointMarketOwnershipBalance1810.witnessPar1810 0
        JointMarketOwnershipBalance1810.witnessState1810
        (decodeProposal proposalA)
        GovernmentPolicyConditioned1812.witnessPublic
        (1 / 2)).Kg = 5 / 4
    rw [decode_proposalA]
    exact GovernmentPolicyConditioned1812.headline_witness.2.2.2.1
  · show (GovernmentPolicyConditioned1812.publicSuccessor
        JointMarketOwnershipBalance1810.witnessPar1810 0
        JointMarketOwnershipBalance1810.witnessState1810
        (decodeProposal proposalA)
        GovernmentPolicyConditioned1812.witnessPublic
        (1 / 2)).Rg = 1
    rw [decode_proposalA]
    exact GovernmentPolicyConditioned1812.headline_witness.2.2.2.2

/-- Witness (Test A): the coupled step under a budget-cut
disturbance still preserves viability and re-derives A --
the disturbance leg and the policy leg move together. -/
theorem witness_1876 :
    InstitutionalViability
        (peStep canonicalMechanism Disturbance.budgetCut
          canonicalPEState).inst ∧
      (peStep canonicalMechanism Disturbance.budgetCut
        canonicalPEState).proposal = proposalA :=
  ⟨governmentPrivateInteraction1876_PARTIAL.1
      Disturbance.budgetCut, by
    have h : chooseProposal canonicalMechanism
        canonicalProposals = some proposalA := by decide
    simp [peStep, canonicalPEState, h]⟩

/-- NEGATIVE (Test B, dropped legs in the coupled system).
Government choice does not guarantee private access: without
the facility the network gives no eligible access although
the mechanism still derives A (1836). An unfunded variant of
the derived policy (tax zeroed) draws reserves down (1812).
And under captured governance the rule transition is blocked
although the same proposal is on the table (1872). Each
sector can fail while the others succeed. -/
theorem coupled_leg_drop_NEGATIVE :
    ¬ PathEligible canonicalNetwork (canonicalOutcome []) 0 8 ∧
      chooseProposal canonicalMechanism canonicalProposals =
        some proposalA ∧
      (GovernmentPolicyConditioned1812.publicSuccessor
          JointMarketOwnershipBalance1810.witnessPar1810 0
          JointMarketOwnershipBalance1810.witnessState1810
          { GovernmentPolicyConditioned1812.witnessPolicy with
            taxRate := 0 }
          GovernmentPolicyConditioned1812.witnessPublic
          (1 / 2)).Rg <
        GovernmentPolicyConditioned1812.witnessPublic.Rg ∧
      gammaRuleTransition
          { canonicalTransitionState with
            gov := capturedGovernance } = rulebookV1 := by
  refine ⟨facility_drop_blocks_network_NEGATIVE.2.2.2.2,
    by decide,
    GovernmentPolicyConditioned1812.unfunded_policy_NEGATIVE.2.2,
    wealth_cannot_force_transition_NEGATIVE.2.2.1⟩

-- Hollow audit (Test D): the coupled successor is not the
-- government policy field projected. The same derived policy
-- A accompanies gatekeeper wealth 18 with the essential gate
-- and wealth unchanged when rent conditions fail (alternative
-- route, Stage 1867), and viability with canonical governance
-- but not with captured governance.
theorem coupled_not_policy_field_hollow :
    (peStep canonicalMechanism Disturbance.none
        canonicalPEState).proposal = proposalA ∧
      (wealthAfterRent canonicalPEState.gatekeeper
        canonicalFinancingGateEconomics).wealth = 18 ∧
      (wealthAfterRent canonicalPEState.gatekeeper
        { canonicalFinancingGateEconomics with
          hasAlternative := true }).wealth =
        canonicalPEState.gatekeeper.wealth ∧
      InstitutionalViability canonicalInstitutionalState ∧
      ¬ InstitutionalViability
          { canonicalInstitutionalState with
            gov := capturedGovernance } := by
  refine ⟨governmentPrivateInteraction1876_PARTIAL.2.1,
    by decide, by decide, canonical_institutional_viability,
    viability_leg_drop_NEGATIVE.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.governmentPrivateInteraction1876_PARTIAL
#print axioms InstitutionalAccessControl.witness_1876
#print axioms InstitutionalAccessControl.coupled_leg_drop_NEGATIVE
#print axioms InstitutionalAccessControl.coupled_not_policy_field_hollow
