/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AlternativeGatePaths1831

/-!
# Conditional gate paths: branch-dependent requirements (Stage 1832)

Plan objective (Phase C): model conditional decisions and
branch-dependent requirements. A conditional outcome is not access
and not denial: it imposes a stated requirement (here, a financing
facility), and satisfying the requirement makes the application
eligible for re-evaluation, at which the gate itself approves or not.
A referred outcome likewise imposes its branch requirement (apply to
the referred authority). Denied and pending outcomes open no such
branch: satisfying a condition does not override a denial (that is
appeal, Phase D), and pending means await verification, not satisfy
a condition.

Composition (exact): Stage 1818 `witness_1818` conditional financing
outcome and `non_denial_outcomes_distinct`; Stage 1817
`recognition_not_financing` / `financing_authorized_by_facility`
(the branch requirement is exactly a granted facility, a separate
bank decision); Stage 1829 `canonicalOutcome` financing profile and
the typed conditional-branch edge 7 → 6. Salvage: none from the
superseded batch at this number (its gatekeeper file is Stage 1834
criticality per remap); the stage was MISSING there because no
conditional outcome existed -- it now comes from Phase A.

**Status: PARTIAL.** Branch semantics are proved in-model for stated
branch requirements; who may impose conditions, their proportionality
and their legitimacy are not established (Phases D-E). Counts 0/2/10
unchanged.
-/

namespace InstitutionalAccessControl

/-- Access now: the gate has approved. Conditional, pending, referred
and denied are all not access now, for four different reasons. -/
def AccessNow (outcome : GateOutcome) : Prop :=
  outcome = GateOutcome.approved

/-- Branch requirement met: the outcome opened a branch and that
branch's requirement is satisfied. Conditional opens the condition
branch; referred opens the referral branch; approved needs no branch;
denied and pending open none. Meeting a branch requirement makes the
application eligible for re-evaluation -- it is not itself approval,
which only the gate's re-evaluation can give. -/
def BranchRequirementMet (outcome : GateOutcome)
    (conditionReq referralReq : Prop) : Prop :=
  (outcome = GateOutcome.conditional ∧ conditionReq) ∨
    (outcome = GateOutcome.referred ∧ referralReq)

/-- Headline leg 1: a conditional outcome with its requirement met
opens exactly the condition branch, and a referred outcome with its
requirement met opens exactly the referral branch. -/
theorem branch_requirement_cases (conditionReq referralReq : Prop)
    (hc : conditionReq) (hr : referralReq) :
    BranchRequirementMet GateOutcome.conditional conditionReq
        referralReq ∧
      BranchRequirementMet GateOutcome.referred conditionReq
        referralReq :=
  ⟨Or.inl ⟨rfl, hc⟩, Or.inr ⟨rfl, hr⟩⟩

/-- Headline leg 2: denied and pending open no branch. No condition
or referral requirement, however fully satisfied, converts a denial
or a pending verification into branch eligibility. -/
theorem denied_pending_no_branch (conditionReq referralReq : Prop) :
    ¬ BranchRequirementMet GateOutcome.denied conditionReq
        referralReq ∧
      ¬ BranchRequirementMet GateOutcome.pending conditionReq
        referralReq := by
  constructor <;> rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)

/-- A conditional outcome without its requirement met is stuck: not
access now, and no branch eligibility. -/
theorem conditional_unmet_stuck {conditionReq referralReq : Prop}
    (h : ¬ conditionReq) :
    ¬ AccessNow GateOutcome.conditional ∧
      ¬ BranchRequirementMet GateOutcome.conditional conditionReq
        referralReq := by
  refine ⟨fun h => absurd h (by decide :
      ¬ GateOutcome.conditional = GateOutcome.approved), ?_⟩
  rintro (⟨-, hc⟩ | ⟨hcon, -⟩)
  · exact h hc
  · exact absurd hcon (by decide)

/-- Headline (PARTIAL as a stage, proved in-model), canonical path:
with no facility the financing gate is conditional -- not access,
branch requirement (a granted facility) unmet, recognition still not
financing (Stage 1817). Once the bank grants the facility the branch
requirement is met and re-evaluation by the gate itself approves:
the two-step conditional path, with approval earned at re-evaluation,
not read off the satisfied condition. The typed conditional-branch
edge 7 → 6 records the requirement route in the network. -/
theorem conditionalGatePaths1832_PARTIAL :
    canonicalOutcome [] 7 = GateOutcome.conditional ∧
      ¬ AccessNow (canonicalOutcome [] 7) ∧
      ¬ BranchRequirementMet (canonicalOutcome [] 7)
        (FinancingAuthorized [] herdClaim) True ∧
      ¬ FinancingAuthorized [] herdClaim ∧
      FinancingAuthorized [canonicalFacility] herdClaim ∧
      BranchRequirementMet GateOutcome.conditional
        (FinancingAuthorized [canonicalFacility] herdClaim) True ∧
      canonicalOutcome [canonicalFacility] 7 = GateOutcome.approved ∧
      canonicalNetwork.edge 7 6 EdgeKind.conditionalBranch := by
  have hcond : canonicalOutcome [] 7 = GateOutcome.conditional :=
    canonical_outcome_profile.2.2.2.2.2.2.1
  have hfac : FinancingAuthorized [canonicalFacility] herdClaim :=
    financing_authorized_by_facility.1
  refine ⟨hcond, ?_, ?_, recognition_not_financing.2, hfac,
    Or.inl ⟨rfl, hfac⟩,
    canonical_outcome_profile.2.2.2.2.2.2.2.1,
    canonical_edge (by decide)⟩
  · rw [hcond]; exact (conditional_unmet_stuck
      (conditionReq := FinancingAuthorized [] herdClaim)
      (referralReq := True) recognition_not_financing.2).1
  · rw [hcond]; exact (conditional_unmet_stuck
      (conditionReq := FinancingAuthorized [] herdClaim)
      (referralReq := True) recognition_not_financing.2).2

/-- Witness (Test A): headline applied, composing Stage 1818
`witness_1818`'s conditional financing outcome. -/
theorem witness_1832 :
    (evaluate financingGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.conditional ∧
      BranchRequirementMet GateOutcome.conditional
        (FinancingAuthorized [canonicalFacility] herdClaim) True ∧
      canonicalOutcome [canonicalFacility] 7 = GateOutcome.approved :=
  ⟨witness_1818.2.2.1, conditionalGatePaths1832_PARTIAL.2.2.2.2.2.1,
    conditionalGatePaths1832_PARTIAL.2.2.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: the branch structure).
Treat conditional as denial and the branch disappears: conditional
and denied are distinct outcomes with distinct next steps, and the
conditional financing case has a satisfiable branch requirement that
the denied verifier-C case does not -- satisfying a facility
requirement does nothing for a denial. Same model, one distinction
dropped. -/
theorem conditional_as_denial_NEGATIVE :
    GateOutcome.conditional ≠ GateOutcome.denied ∧
      nextStep GateOutcome.conditional ≠ nextStep GateOutcome.denied ∧
      BranchRequirementMet GateOutcome.conditional
        (FinancingAuthorized [canonicalFacility] herdClaim) True ∧
      ¬ BranchRequirementMet GateOutcome.denied
        (FinancingAuthorized [canonicalFacility] herdClaim) True :=
  ⟨non_denial_outcomes_distinct.1, non_denial_outcomes_distinct.2.2.2.1,
    conditionalGatePaths1832_PARTIAL.2.2.2.2.2.1,
    (denied_pending_no_branch _ _).1⟩

/-- Hollow audit (Test D): branch eligibility is not a field of the
outcome alone. The identical conditional outcome is branch-eligible
under the facility requirement once granted and stuck under the
unmet no-facility requirement. -/
theorem branch_not_outcome_field_hollow :
    BranchRequirementMet GateOutcome.conditional
        (FinancingAuthorized [canonicalFacility] herdClaim) True ∧
      ¬ BranchRequirementMet GateOutcome.conditional
        (FinancingAuthorized [] herdClaim) True :=
  ⟨conditionalGatePaths1832_PARTIAL.2.2.2.2.2.1,
    (conditional_unmet_stuck recognition_not_financing.2).2⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.branch_requirement_cases
#print axioms InstitutionalAccessControl.denied_pending_no_branch
#print axioms InstitutionalAccessControl.conditional_unmet_stuck
#print axioms InstitutionalAccessControl.conditionalGatePaths1832_PARTIAL
#print axioms InstitutionalAccessControl.witness_1832
#print axioms InstitutionalAccessControl.conditional_as_denial_NEGATIVE
#print axioms InstitutionalAccessControl.branch_not_outcome_field_hollow
