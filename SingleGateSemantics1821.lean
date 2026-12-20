/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import RecognitionGateFoundation1820

/-!
# Single gate semantics: evaluation over actors, evidence and rules (Stage 1821)

Plan objective (Phase B): define gate evaluation over actors, evidence and
rules. Stage 1818 evaluated a claim and evidence; here the applicant actor
and requested action are explicit inputs, and authorization is a relation
between the actor, the claim, the action and the decision -- an approved
decision over someone else's claim authorizes nobody, and approval for
ownership recognition does not authorize financing. Pipeline position:
authorization, downstream of recognition and rights (1816-1817), upstream
of action and settlement, which are not modelled here.

Headline: for a valid application (applicant is the claimant, claim
grounded in its event), approval implies admissible evidence, sufficient
stated quantity and a complete trace; actor authorization additionally
requires the gate's action to be the requested action.

Composition (exact): Stage 1818 `evaluate_trace_complete`,
`evaluate_approved_requires`; Stage 1820 `valid_recognition_case`;
Stage 1817 `recognition_not_financing` (via 1820). Salvage from the
superseded batch1821-1828 drafts: none kept as-is (remap KEEP 0/8); the
`statusOf` version/authority discipline survives inside the Stage 1818
trace this stage reuses.

**Status: PARTIAL.** One evidence item per application, one gate, supplied
facilities; multi-evidence aggregation and gate networks are Phase C.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.

-/

namespace InstitutionalAccessControl

/-- An application to a gate: who applies, over which claim, with which
evidence, for which action, at what time. The actor is an explicit input,
not read off the claim -- that separation is what makes impersonation
statable. -/
structure Application where
  actor : Actor
  claim : Claim
  evidence : EvidenceRecord
  action : Action
  requestedAt : Time
  deriving DecidableEq, Repr

/-- A valid application: the applicant is the claimant and the claim is
grounded in its event (claimant and asset match the event's). -/
def ValidApplication (app : Application) : Prop :=
  app.actor = app.claim.claimant ∧
    app.claim.claimant = app.claim.event.actor ∧
    app.claim.asset = app.claim.event.asset

/-- Evaluate one gate on one application. The decision trace is Stage
1818's; this stage adds the actor/action semantics around it. -/
def evaluateApplication (spec : GateSpec) (app : Application)
    (facilities : List Facility) : GateDecision :=
  evaluate spec app.claim app.evidence facilities app.requestedAt

/-- The actor is authorized for the requested action: valid application,
gate action equals requested action, outcome approved. Approval alone,
without the actor and action legs, authorizes nothing. -/
def ActorAuthorized (spec : GateSpec) (app : Application)
    (facilities : List Facility) : Prop :=
  ValidApplication app ∧ spec.action = app.action ∧
    (evaluateApplication spec app facilities).outcome = GateOutcome.approved

/-- Headline (PARTIAL as a stage, proved in-model): approval of a valid
application rests on admissible evidence with sufficient stated quantity
and carries a complete trace naming the evidence used. Composes Stage
1818 `evaluate_approved_requires` and `evaluate_trace_complete`. -/
theorem approved_application_requires (spec : GateSpec) (app : Application)
    (facilities : List Facility)
    (h : (evaluateApplication spec app facilities).outcome =
      GateOutcome.approved) :
    Admissible app.evidence spec.rulebook app.requestedAt ∧
      app.claim.quantity ≤ app.evidence.statedQuantity ∧
      TraceComplete spec (evaluateApplication spec app facilities) ∧
      (evaluateApplication spec app facilities).evidenceUsed =
        [app.evidence.source] :=
  ⟨(evaluate_approved_requires spec app.claim app.evidence facilities
      app.requestedAt h).1,
    (evaluate_approved_requires spec app.claim app.evidence facilities
      app.requestedAt h).2,
    (evaluate_trace_complete spec app.claim app.evidence facilities
      app.requestedAt).1,
    (evaluate_trace_complete spec app.claim app.evidence facilities
      app.requestedAt).2⟩

/-- Canonical application on the common path: the farmer applies for
ownership recognition of the herd claim with the canonical evidence. -/
def canonicalApplication : Application :=
  ⟨farmer, herdClaim, canonicalEvidence, Action.ownershipRecognition, 10⟩

/-- Witness: the headline applied. The farmer is authorized for ownership
recognition, the claim is recognized with rights attached and financing
still unauthorized (Stage 1820 `valid_recognition_case`), and the same
application at the financing gate does not authorize financing -- a
different action and a conditional outcome, not a denial. -/
theorem witness_1821 :
    ActorAuthorized recognitionGateSpec canonicalApplication [] ∧
      RecognizedClaim herdClaim rulebookV1 10 ∧
      ¬ FinancingAuthorized [] herdClaim ∧
      ¬ ActorAuthorized financingGateSpec canonicalApplication [] ∧
      (evaluateApplication financingGateSpec canonicalApplication
        []).outcome = GateOutcome.conditional := by
  refine ⟨⟨⟨rfl, rfl, rfl⟩, rfl, witness_1818.1⟩,
    valid_recognition_case.1, valid_recognition_case.2.2.2.2.2.2.2,
    ?_, witness_1818.2.2.1⟩
  intro h
  have hcond : (evaluateApplication financingGateSpec canonicalApplication
      []).outcome = GateOutcome.conditional := witness_1818.2.2.1
  exact absurd h.2.2 (by rw [hcond]; decide)

/-- Lax authorization with the actor-match leg dropped: approval of the
claim, whoever applied. -/
def LaxAuthorized (spec : GateSpec) (app : Application)
    (facilities : List Facility) : Prop :=
  spec.action = app.action ∧
    (evaluateApplication spec app facilities).outcome = GateOutcome.approved

/-- NEGATIVE (dropped hypothesis: applicant is the claimant). An impostor
applying over the farmer's claim with the farmer's evidence is approved by
the lax rule on the same model, but is not actor-authorized: the gate
evaluates claim and evidence, and only the actor leg ties the decision to
the person it authorizes. -/
theorem actor_match_drop_NEGATIVE :
    ∃ app : Application,
      app.actor ≠ app.claim.claimant ∧
        LaxAuthorized recognitionGateSpec app [] ∧
        ¬ ActorAuthorized recognitionGateSpec app [] := by
  refine ⟨{ canonicalApplication with actor := ⟨99⟩ }, by decide,
    ⟨rfl, witness_1818.1⟩, ?_⟩
  intro h
  exact absurd h.1.1 (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.approved_application_requires
#print axioms InstitutionalAccessControl.witness_1821
#print axioms InstitutionalAccessControl.actor_match_drop_NEGATIVE
