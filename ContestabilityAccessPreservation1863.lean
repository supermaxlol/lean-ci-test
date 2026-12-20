/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InstitutionalViabilityPreservation1862

/-!
# Contestability and access preservation: the main theorem
(Stage 1863)

Plan objective (Phase G): prove the Institutional Contestability
and Access Preservation Theorem. Given a finite institutional gate
network, compatible common standards, valid rule-version
transitions, adequate verification and appeal capacity,
appropriate separation of authority, and a specified set of
admissible disturbances: if X₀ ∈ K_I then there exists an
admissible governance and review policy π with X_t^π ∈ K_I for all
t, decisions traceable, denials meaningfully challengeable,
demonstrably incorrect records correctable, review independent,
required alternative pathways available, rules revisable through
a valid procedure, and legitimate denials still possible. This is
a viability result, not a guarantee that everyone receives every
requested service.

Where each plan assumption lives, exactly:

- finite network: the canonical network's edges lie in the finite
  node list `canonicalNodes` (`canonical_network_finite`); the
  access leg of K_I is stated on this network.
- compatible common standards: the `InteroperableUnder` leg of
  K_authority at X₀, maintained by standard realignment (1862).
- valid rule-version transitions: the K_revision leg at X₀,
  maintained by append-only archive restoration (1862).
- adequate verification and appeal capacity: the budget inequality
  B^I ≥ C^verification + C^audit + C^appeal + C^maintenance in
  K_authority at X₀, maintained by funding net of spending (1862).
- separation of authority: the `EffectivelySeparated` and
  independent-verification legs of K_authority at X₀, maintained
  by separation restoration (1862).
- admissible disturbances: an arbitrary sequence over the eight
  named `Disturbance` values of Stage 1862. Disturbances outside
  that set are outside the claim.
- X₀ ∈ K_I: the hypothesis `hx0`.

The policy is not supplied as a field and not chosen by an opaque
existence principle: π is the explicit standing maintenance policy
of Stage 1862, and preservation is proved by induction from the
one-step theorem. The idle-policy NEGATIVE shows the same initial
state and disturbance sequence leave K_I without the capacities,
so policy existence is derived from the named legs.

**Status: PARTIAL.** The theorem is proved in-model under the
named assumptions. Residuals, stated not hidden: Phase F feedback
dynamics (1853-1860, composed at the 1864 capstone) are not yet
internalised in the viability state or transition, so
classification feedback and anti-self-confirming safeguards are
not legs of K_I;
funding has no fiscal-revenue constraint behind it (Stage 1812
connection OPEN); amendment adoption into the archive and
endogenous rule formation are Phase I; amendment legitimacy,
material and epistemic validity remain OPEN. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.

-/

namespace InstitutionalAccessControl

/-- A governance and review policy: action chosen from the current
state, before the period's disturbance is known. -/
def GovernancePolicy := InstitutionalState → GovernanceAction

/-- The standing maintenance policy of Stage 1862. -/
def maintenancePolicy : GovernancePolicy := maintenanceAction

/-- The idle policy: no maintenance capacity exercised. -/
def idlePolicy : GovernancePolicy := fun _ => idleAction

/-- Trajectory X_t^π under policy `π` and disturbance sequence
`ξ`: each step applies the policy's action at the current state
against that period's disturbance. -/
def trajectory (π : GovernancePolicy) (ξ : Nat → Disturbance)
    (x0 : InstitutionalState) : Nat → InstitutionalState
  | 0 => x0
  | t + 1 =>
      successorState (trajectory π ξ x0 t)
        (π (trajectory π ξ x0 t)) (ξ t)

/-- The canonical network is finite: every typed edge lies between
nodes of the explicit ten-node list (entry, registration, three
verifiers, recognition, insurance, financing registration, market
access, referral/appeal body). -/
def canonicalNodes : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

theorem canonical_network_finite :
    canonicalNodes.length = 10 ∧
      ∀ e ∈ canonicalEdges,
        e.1 ∈ canonicalNodes ∧ e.2.1 ∈ canonicalNodes := by
  refine ⟨rfl, ?_⟩
  decide

/-- Preservation along the whole trajectory under the explicit
maintenance policy, by induction from Stage 1862. -/
theorem maintenance_trajectory_viable (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (ξ : Nat → Disturbance) :
    ∀ t : Nat,
      InstitutionalViability (trajectory maintenancePolicy ξ x0 t) := by
  intro t
  induction t with
  | zero => exact hx0
  | succ t ih =>
      exact successor_preserves_viability _ ih (ξ t)

/-- Headline (PARTIAL as a stage, proved in-model): the
Institutional Contestability and Access Preservation Theorem.
From X₀ ∈ K_I, under any sequence of named admissible
disturbances, there exists a governance and review policy π --
exhibited explicitly as the maintenance policy -- such that for
all t: X_t^π ∈ K_I; consequential decisions are traceable;
denials can be meaningfully challenged; incorrect records can be
corrected and resubmitted with a complete trace, with reversal or
remand available; review is independent of the deciding gate;
required alternative pathways remain available and participation
is resilient to verifier removal; rules can be revised through a
valid procedure; and legitimate denials remain possible -- the
overstated claim is denied, factually correctly, its meaningful
appeal is upheld, while the incorrect denial is reversed.
Viability protects the integrity, contestability and revisability
of the system governing decisions, not universal service. -/
theorem contestability_access_preservation (x0 : InstitutionalState)
    (hx0 : InstitutionalViability x0) (ξ : Nat → Disturbance) :
    ∃ π : GovernancePolicy,
      (∀ t : Nat, InstitutionalViability (trajectory π ξ x0 t)) ∧
      (∀ t : Nat,
        TraceComplete (trajectory π ξ x0 t).spec
          (evaluate (trajectory π ξ x0 t).spec
            (trajectory π ξ x0 t).claim
            (trajectory π ξ x0 t).evidence
            (trajectory π ξ x0 t).facilities
            (trajectory π ξ x0 t).time)) ∧
      (∀ t : Nat,
        MeaningfulAppeal (trajectory π ξ x0 t).spec
          (trajectory π ξ x0 t).gov (trajectory π ξ x0 t).appeal
          (trajectory π ξ x0 t).examined
          (trajectory π ξ x0 t).corrected
          (trajectory π ξ x0 t).reviewer
          (trajectory π ξ x0 t).reviewDecidedAt
          (trajectory π ξ x0 t).reviewBound) ∧
      (∀ t : Nat,
        (trajectory π ξ x0 t).corrected.event =
            (trajectory π ξ x0 t).appeal.challenged.claim.event ∧
          TraceComplete (trajectory π ξ x0 t).spec
            (resubmit (trajectory π ξ x0 t).spec
              (trajectory π ξ x0 t).appeal.challenged.claim
              (trajectory π ξ x0 t).corrected []
              (trajectory π ξ x0 t).reviewDecidedAt) ∧
          ∃ o : AppealOutcome,
            o = AppealOutcome.reversed ∨
              o = AppealOutcome.remanded) ∧
      (∀ t : Nat,
        IndependentOf (trajectory π ξ x0 t).gov
          (trajectory π ξ x0 t).reviewer
          (trajectory π ξ x0 t).spec.institution) ∧
      (∀ t : Nat,
        AlternativeAccess
            (canonicalOutcomeVerifiedA
              (trajectory π ξ x0 t).facilities) [2, 3, 4] ∧
          ResilientParticipation canonicalNetwork
            (canonicalOutcomeVerifiedA
              (trajectory π ξ x0 t).facilities) 3 0 8) ∧
      (∀ t : Nat,
        ValidAmendmentProcedure (trajectory π ξ x0 t).gov
          (trajectory π ξ x0 t).matrix (trajectory π ξ x0 t).archive
          (trajectory π ξ x0 t).successorArchive
          (trajectory π ξ x0 t).amendment) ∧
      (evaluate recognitionGateSpec overstatedClaim canonicalEvidence
          [] 10).outcome = GateOutcome.denied ∧
        ¬ ClaimTrue canonicalWorld overstatedClaim ∧
        MeaningfulAppeal recognitionGateSpec canonicalGovernance
            justifiedDenialAppeal canonicalEvidence canonicalEvidence
            verifierInst 20 30 ∧
        (applyOutcome justifiedDenialAppeal AppealOutcome.upheld
            (resubmit recognitionGateSpec overstatedClaim
              canonicalEvidence [] 20)).outcome =
          GateOutcome.denied ∧
        (applyOutcome canonicalAppeal AppealOutcome.reversed
            correctedRedecision).outcome = GateOutcome.approved := by
  have hviable := maintenance_trajectory_viable x0 hx0 ξ
  refine ⟨maintenancePolicy, hviable, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_,
    valid_rejection_case.1, valid_rejection_case.2.1,
    end_to_end_justified_upheld.1, end_to_end_justified_upheld.2.1,
    end_to_end_justified_upheld.2.2.2⟩
  · exact (evaluate_trace_complete _ _ _ _ _).1
  · exact (hviable t).2.2.1
  · have happ := (hviable t).2.2.1
    exact ⟨happ.2.2.1, happ.2.2.2.1, happ.2.2.2.2.2.1⟩
  · exact (hviable t).2.2.1.2.2.2.2.1.2.1
  · exact ⟨(hviable t).2.2.2.2.2.2.1, (hviable t).2.2.2.2.2.1⟩
  · exact (hviable t).2.2.2.1.2.1

/-- Witness (Test A): the theorem applied on the canonical path
against a facility withdrawal every period -- the policy re-grants
each period, K_I holds at every date, and the legitimate denial
stands alongside. -/
theorem witness_1863 :
    ∃ π : GovernancePolicy,
      (∀ t : Nat,
        InstitutionalViability
          (trajectory π (fun _ => Disturbance.facilityWithdrawn)
            canonicalInstitutionalState t)) ∧
      (evaluate recognitionGateSpec overstatedClaim canonicalEvidence
          [] 10).outcome = GateOutcome.denied := by
  obtain ⟨π, hviable, -, -, -, -, -, -, hdenied, -⟩ :=
    contestability_access_preservation canonicalInstitutionalState
      canonical_institutional_viability
      (fun _ => Disturbance.facilityWithdrawn)
  exact ⟨π, hviable, hdenied⟩

/-- NEGATIVE (Test B, dropped hypotheses: maintenance capacity,
then initial viability). Under the idle policy the canonical
trajectory leaves K_I at t = 1 against a constant budget cut,
although X₀ ∈ K_I; and from an initial state outside K_I no
policy satisfies the ∀t conclusion, already at t = 0. Both
hypotheses of the theorem are load-bearing. -/
theorem preservation_hypothesis_drop_NEGATIVE :
    InstitutionalViability canonicalInstitutionalState ∧
      ¬ InstitutionalViability
        (trajectory idlePolicy (fun _ => Disturbance.budgetCut)
          canonicalInstitutionalState 1) ∧
      ∀ π : GovernancePolicy,
        ¬ ∀ t : Nat,
          InstitutionalViability
            (trajectory π (fun _ => Disturbance.none)
              { canonicalInstitutionalState with budget := 0 } t) := by
  refine ⟨canonical_institutional_viability, ?_, fun π hall => ?_⟩
  · exact idle_action_breaks_viability_NEGATIVE.1
  · exact viability_leg_drop_NEGATIVE.1 (hall 0)

/-- Hollow audit (Test D): policy existence is not a field of the
state or the trajectory definition. The exhibited policy is the
explicit maintenance policy, and the same initial state under the
same disturbance sequence leaves K_I under the idle policy:
existence is derived from the named maintenance legs of
Stage 1862. -/
theorem policy_existence_not_field_hollow :
    (∀ t : Nat,
      InstitutionalViability
        (trajectory maintenancePolicy
          (fun _ => Disturbance.budgetCut)
          canonicalInstitutionalState t)) ∧
      ¬ InstitutionalViability
        (trajectory idlePolicy (fun _ => Disturbance.budgetCut)
          canonicalInstitutionalState 1) :=
  ⟨maintenance_trajectory_viable _ canonical_institutional_viability _,
    preservation_hypothesis_drop_NEGATIVE.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonical_network_finite
#print axioms InstitutionalAccessControl.maintenance_trajectory_viable
#print axioms InstitutionalAccessControl.contestability_access_preservation
#print axioms InstitutionalAccessControl.witness_1863
#print axioms InstitutionalAccessControl.preservation_hypothesis_drop_NEGATIVE
#print axioms InstitutionalAccessControl.policy_existence_not_field_hollow
