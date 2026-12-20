/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ContestabilityAccessPreservation1863
import ModulationFeedbackProperties1860

/-!
# Institutional access capstone: complete witness (Stage 1864)

Plan objective (Phase G): apply the main theorem to a complete
institutional-economic witness -- the fourth milestone, the first
complete Institutional Contestability and Access Preservation
result. One system throughout (plan Part VI.3): the same farmer,
herd, event, claim family, registry, bank, verifier, employer,
auditor and rule authority, the same evidence family and rulebooks,
from recognition through modular gates, the gate network, appeal,
authority separation and viability over time.

The capstone assembles, by applying their theorems and never by
restating proofs: Phase A recognition approved with financing a
separate decision (1817/1818); Phase B mandate-relative
classification and the data boundary (1823/1827/1828); Phase C
eligible resilient access with the critical gate named (1836);
Phase D incorrect denial reversed, justified denial upheld,
procedural appeal remanded (1844); Phase E checks and balances
with Gamma = 1/3 (1852); Phase G X₀ ∈ K_I and a policy preserving
K_I at every date under every named disturbance sequence, with
legitimate denials possible throughout (1861-1863).

Phase F (1853-1860, feedback and modulation, compile-clean) is
composed as a witness leg: the self-confirming classification
loop persists on the dynamic state while the safeguard bundle --
independent review, alternative classification, meaningful appeal
with reversal -- stands. K_I does not yet internalise an
anti-self-confirming-classification leg in its state or
transition, so this capstone does not claim viability breaks the
feedback loop, only that contestability, correction, independent
review, alternative pathways and valid revision are preserved
while it operates; internalising feedback into the viability
state is the named OPEN integration residual.

**Status: PARTIAL.** Complete in-model witness for Phases A-G on
the canonical path. Not established: internalisation of Phase F
feedback into the viability state/transition, fiscal revenue
behind administrative funding, amendment adoption
dynamics and endogenous rule formation (Phase I), wealth-to-power
conversion (Phases H-J), and material, epistemic or normative
validity of the supplied rules, topology, costs and capacities.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged.
-/

namespace InstitutionalAccessControl

/-- A rotating disturbance sequence exercising every named
disturbance in turn, for the capstone trajectory. -/
def rotatingDisturbances : Nat → Disturbance
  | t =>
      match t % 8 with
      | 0 => Disturbance.evidenceCompromised
      | 1 => Disturbance.budgetCut
      | 2 => Disturbance.costSurge
      | 3 => Disturbance.facilityWithdrawn
      | 4 => Disturbance.reviewerCaptured
      | 5 => Disturbance.archiveRewrite
      | 6 => Disturbance.standardDrift
      | _ => Disturbance.none

/-- Headline (PARTIAL as a stage, proved in-model): the complete
institutional-economic witness. Recognition is approved and
financing is conditional without a facility and approved with one
-- recognition is not financing. The bank and employer classify
the same farmer differently and the bank cannot import the health
classification. The network gives eligible, resilient access with
financing registration critical. The incorrect denial is reversed
on meaningful appeal, the justified denial upheld, the procedural
appeal remanded. Authority is distributed with checks and
balances and Gamma = 1/3. And X₀ ∈ K_I with a policy preserving
K_I at every date under the rotating disturbance sequence, while
legitimate denials remain possible. -/
theorem institutional_access_capstone_PARTIAL :
    (evaluate recognitionGateSpec herdClaim canonicalEvidence []
        10).outcome = GateOutcome.approved ∧
      (evaluate financingGateSpec herdClaim canonicalEvidence []
        10).outcome = GateOutcome.conditional ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      ¬ FinancingAuthorized [] herdClaim ∧
      bankClassifier.classify farmerData =
        Classification.ineligible ∧
      employerClassifier.classify farmerData =
        Classification.eligible ∧
      ¬ CanAccess bank DataField.health Purpose.lending ∧
      PathEligible canonicalNetwork
          (canonicalOutcome [canonicalFacility]) 0 8 ∧
        ResilientParticipation canonicalNetwork
          (canonicalOutcomeVerifiedA [canonicalFacility]) 3 0 8 ∧
        CriticalGate canonicalNetwork 7 0 8 ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
          correctedRedecision).outcome = GateOutcome.approved ∧
        (applyOutcome justifiedDenialAppeal AppealOutcome.upheld
            (resubmit recognitionGateSpec overstatedClaim
              canonicalEvidence [] 20)).outcome =
          GateOutcome.denied ∧
      ChecksAndBalances canonicalGovernance canonicalMatrix
          archiveV1 archiveV2 ∧
        gamma canonicalMatrix canonicalHolders = 1 / 3 ∧
      SelfConfirming canonicalDynamicState financedDynamicState ∧
        IndependentOf canonicalGovernance verifierInst bank ∧
        (iterateState 2 canonicalDynamicState).classification =
          Classification.ineligible ∧
      InstitutionalViability canonicalInstitutionalState ∧
        (∀ t : Nat,
          InstitutionalViability
            (trajectory maintenancePolicy rotatingDisturbances
              canonicalInstitutionalState t)) ∧
        (evaluate recognitionGateSpec overstatedClaim
            canonicalEvidence [] 10).outcome = GateOutcome.denied ∧
        ¬ ClaimTrue canonicalWorld overstatedClaim := by
  refine ⟨modular_classification_differs.2.2.2.2.2.2.1,
    modular_composition_canonical.2.1, recognition_not_financing.1,
    recognition_not_financing.2, modular_classification_differs.1,
    modular_classification_differs.2.1,
    data_boundary_no_cross_purpose.1, witness_1836.1,
    alternativePathResilience1835_PARTIAL.1, witness_1836.2.1,
    end_to_end_justified_upheld.2.2.2,
    end_to_end_justified_upheld.2.1,
    canonical_checks_and_balances.1, canonical_concentration.1,
    safeguard_bundle.2.2.2.2, safeguard_bundle.1, witness_1860.1,
    canonical_institutional_viability,
    maintenance_trajectory_viable _
      canonical_institutional_viability _,
    valid_rejection_case.1, valid_rejection_case.2.1⟩

/-- Witness (Test A): the capstone's viability core in one tuple --
X₀ ∈ K_I, preservation at every date under arbitrary named
disturbances via the main theorem's exhibited policy, and the
legitimate denial that keeps viability from meaning universal
service. -/
theorem witness_1864 :
    InstitutionalViability canonicalInstitutionalState ∧
      (∀ ξ : Nat → Disturbance, ∃ π : GovernancePolicy,
        ∀ t : Nat,
          InstitutionalViability
            (trajectory π ξ canonicalInstitutionalState t)) ∧
      (evaluate recognitionGateSpec overstatedClaim canonicalEvidence
          [] 10).outcome = GateOutcome.denied ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
          correctedRedecision).outcome = GateOutcome.approved := by
  refine ⟨canonical_institutional_viability, fun ξ => ?_,
    valid_rejection_case.1, end_to_end_justified_upheld.2.2.2⟩
  obtain ⟨π, hviable, -⟩ :=
    contestability_access_preservation canonicalInstitutionalState
      canonical_institutional_viability ξ
  exact ⟨π, hviable⟩

/-- NEGATIVE (Test B, dropped hypotheses: distinct ultimate
control, maintenance, the facility). The complete system with
captured governance is outside K_I although every nominal
component is unchanged; under the idle policy the trajectory
leaves K_I at t = 1; and without the facility the complete
network gives no eligible access. The capstone's legs are
load-bearing jointly, not decorative individually. -/
theorem capstone_leg_drop_NEGATIVE :
    ¬ InstitutionalViability
        { canonicalInstitutionalState with
          gov := capturedGovernance } ∧
      ¬ InstitutionalViability
        (trajectory idlePolicy (fun _ => Disturbance.budgetCut)
          canonicalInstitutionalState 1) ∧
      ¬ PathEligible canonicalNetwork (canonicalOutcome []) 0 8 ∧
      NetReach canonicalNetwork 0 8 :=
  ⟨viability_leg_drop_NEGATIVE.2.1,
    preservation_hypothesis_drop_NEGATIVE.2.1,
    facility_drop_blocks_network_NEGATIVE.2.2.2.2,
    canonical_reach_entry_market⟩

/-- Hollow audit (Test D): the capstone conclusion is not a field
of the assembled components. Identical components with only the
budget cut move the state out of K_I, and the same trajectory
under the idle policy leaves K_I while the maintenance policy
preserves it at every date: every leg tracks its named condition. -/
theorem capstone_not_component_field_hollow :
    InstitutionalViability canonicalInstitutionalState ∧
      ¬ InstitutionalViability
        { canonicalInstitutionalState with budget := 0 } ∧
      (∀ t : Nat,
        InstitutionalViability
          (trajectory maintenancePolicy rotatingDisturbances
            canonicalInstitutionalState t)) ∧
      ¬ InstitutionalViability
        (trajectory idlePolicy rotatingDisturbances
          canonicalInstitutionalState 2) := by
  refine ⟨canonical_institutional_viability,
    viability_leg_drop_NEGATIVE.1,
    maintenance_trajectory_viable _
      canonical_institutional_viability _, ?_⟩
  intro h
  exact absurd h.2.1.2.2.2.2.2.2 (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.institutional_access_capstone_PARTIAL
#print axioms InstitutionalAccessControl.witness_1864
#print axioms InstitutionalAccessControl.capstone_leg_drop_NEGATIVE
#print axioms InstitutionalAccessControl.capstone_not_component_field_hollow
