/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RecognizedClaimsRights1817

/-!
# Institutional gate core: specification and full decision trace (Stage 1818)

Plan objective (Phase A): introduce the gate specification and full
decision trace. A gate decision is not a Boolean:
`GateDecision = (outcome, reasons, evidence used, rule version,
procedure, appeal route)`, with five outcomes
`Approved | Denied | Conditional | Pending | Referred`. Conditional,
pending and referred are distinct institutional states with distinct
next steps, and must not be treated as denial. Classifications are not
forced into a single numerical score: evaluation branches on named
categorical legs (scope, verification, integrity, admissibility,
quantity, facility).

Headline: every decision `evaluate` produces carries a complete trace,
approval requires admissible evidence and sufficient stated quantity,
and all five outcomes are exhibited on variants of the common path.

Composition (exact): Stage 1815 `Admissible` / `admissibleBool_iff`,
Stage 1817 `FinancingAuthorized` / `recognition_not_financing`.
Salvage: the `traceOf` idea from the superseded 1813 draft, rebuilt as
the plan's six-component trace; separation material of the superseded
1818 draft is Phase E and is not imported.

**Status: PARTIAL.** Gate semantics and trace completeness are proved
in-model for this evaluation function. Other gates, gate networks
(Phase C) and appeal handling (Phase D) are not established.
Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Five gate outcomes. Not a Boolean, and not a score. -/
inductive GateOutcome where
  | approved
  | denied
  | conditional
  | pending
  | referred
  deriving DecidableEq, Repr

/-- Named decision reasons, one per evaluation branch. -/
inductive Reason where
  | criteriaMet
  | scopeMismatch
  | verificationPending
  | integrityFailure
  | inadmissibleEvidence
  | quantityShortfall
  | facilityRequired
  deriving DecidableEq, Repr

/-- Procedural steps a decision can record having followed. -/
inductive ProcedureStep where
  | evidenceExamined
  | ruleVersionApplied
  | reasonsRecorded
  | appealRouteIssued
  deriving DecidableEq, Repr

/-- Appeal or review route carried by a decision: who reviews, by when.
Whether review is independent and effective is Phase D; the route
existing in the trace is established here. -/
structure AppealRoute where
  appealId : AppealId
  reviewer : Institution
  deadline : Time
  deriving DecidableEq, Repr

/-- Gate specification: which gate, operated by whom, under which
rulebook, for which action. -/
structure GateSpec where
  gate : GateId
  institution : Institution
  rulebook : Rulebook
  action : Action
  deriving DecidableEq, Repr

/-- Full decision trace: outcome, reasons, evidence used, governing rule
version, procedure followed, appeal route. -/
structure GateDecision where
  gate : GateId
  claim : Claim
  outcome : GateOutcome
  reasons : List Reason
  evidenceUsed : List EvidenceId
  ruleVersion : RuleVersion
  procedure : List ProcedureStep
  appealRoute : Option AppealRoute
  decidedAt : Time
  deriving DecidableEq, Repr

/-- Canonical recognition gate specification. -/
def recognitionGateSpec : GateSpec :=
  ⟨recognitionGate, registry, rulebookV1, Action.ownershipRecognition⟩

/-- Canonical financing gate specification: same rulebook, bank-operated,
financing action -- a different decision from recognition (Stage 1817). -/
def financingGateSpec : GateSpec :=
  ⟨⟨2⟩, bank, rulebookV1, Action.financing⟩

/-- Gate evaluation over a claim, evidence, facilities and decision time.
Branches, in order: scope mismatch refers; unverified evidence pends;
integrity failure denies; inadmissible evidence denies; stated quantity
below the claimed quantity denies; a financing action without an
authorizing facility is conditional; otherwise approved. -/
def evaluate (spec : GateSpec) (c : Claim) (ev : EvidenceRecord)
    (facilities : List Facility) (t : Time) : GateDecision :=
  let outcome : GateOutcome :=
    if ev.scope ≠ spec.rulebook.requiredScope then GateOutcome.referred
    else if ev.verification ≠ VerificationStatus.verified then
      GateOutcome.pending
    else if ev.integrity ≠ IntegrityStatus.intact then GateOutcome.denied
    else if admissibleBool ev spec.rulebook t = false then
      GateOutcome.denied
    else if ev.statedQuantity < c.quantity then GateOutcome.denied
    else if spec.action = Action.financing ∧
        ¬ FinancingAuthorized facilities c then GateOutcome.conditional
    else GateOutcome.approved
  let reason : Reason :=
    if ev.scope ≠ spec.rulebook.requiredScope then Reason.scopeMismatch
    else if ev.verification ≠ VerificationStatus.verified then
      Reason.verificationPending
    else if ev.integrity ≠ IntegrityStatus.intact then
      Reason.integrityFailure
    else if admissibleBool ev spec.rulebook t = false then
      Reason.inadmissibleEvidence
    else if ev.statedQuantity < c.quantity then Reason.quantityShortfall
    else if spec.action = Action.financing ∧
        ¬ FinancingAuthorized facilities c then Reason.facilityRequired
    else Reason.criteriaMet
  ⟨spec.gate, c, outcome, [reason], [ev.source], spec.rulebook.version,
    [ProcedureStep.evidenceExamined, ProcedureStep.ruleVersionApplied,
      ProcedureStep.reasonsRecorded, ProcedureStep.appealRouteIssued],
    some ⟨⟨1⟩, verifierInst, t + 30⟩, t⟩

/-- A trace is complete when reasons and evidence are recorded, the rule
version is the gate's, the full procedure is recorded, and an appeal
route is present. -/
def TraceComplete (spec : GateSpec) (d : GateDecision) : Prop :=
  d.gate = spec.gate ∧ d.reasons ≠ [] ∧ d.evidenceUsed ≠ [] ∧
    d.ruleVersion = spec.rulebook.version ∧
    ProcedureStep.evidenceExamined ∈ d.procedure ∧
    ProcedureStep.ruleVersionApplied ∈ d.procedure ∧
    ProcedureStep.reasonsRecorded ∈ d.procedure ∧
    ProcedureStep.appealRouteIssued ∈ d.procedure ∧
    d.appealRoute ≠ none

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): every decision
`evaluate` produces, on any inputs, carries a complete trace naming the
evidence used and the governing rule version. -/
theorem evaluate_trace_complete (spec : GateSpec) (c : Claim)
    (ev : EvidenceRecord) (facilities : List Facility) (t : Time) :
    TraceComplete spec (evaluate spec c ev facilities t) ∧
      (evaluate spec c ev facilities t).evidenceUsed = [ev.source] := by
  refine ⟨⟨rfl, by simp [evaluate], by simp [evaluate], rfl,
    by simp [evaluate], by simp [evaluate], by simp [evaluate],
    by simp [evaluate], by simp [evaluate]⟩, rfl⟩

/-- Headline leg 2: approval is earned, not supplied. An approved
decision implies the evidence was admissible under the gate's rulebook
(composing Stage 1815 `admissibleBool_iff`), in scope, verified, intact,
and stated at least the claimed quantity. -/
theorem evaluate_approved_requires (spec : GateSpec) (c : Claim)
    (ev : EvidenceRecord) (facilities : List Facility) (t : Time)
    (h : (evaluate spec c ev facilities t).outcome = GateOutcome.approved) :
    Admissible ev spec.rulebook t ∧ c.quantity ≤ ev.statedQuantity := by
  unfold evaluate at h
  simp only [] at h
  split at h
  · exact absurd h (by decide)
  split at h
  · exact absurd h (by decide)
  split at h
  · exact absurd h (by decide)
  split at h
  · exact absurd h (by decide)
  rename_i _ _ _ hadmBool
  split at h
  · exact absurd h (by decide)
  rename_i hq
  split at h
  · exact absurd h (by decide)
  refine ⟨?_, Nat.le_of_not_lt hq⟩
  rw [← admissibleBool_iff]
  cases hb : admissibleBool ev spec.rulebook t with
  | false => exact absurd hb hadmBool
  | true => rfl

/-- Witness: all five outcomes exhibited on variants of the common path,
each with its named reason. Approved: canonical. Denied: compromised
integrity. Conditional: financing action with no facility (composing
Stage 1817 recognition-is-not-financing). Pending: unverified evidence.
Referred: health-scope evidence at an ownership gate. -/
theorem witness_1818 :
    (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.approved ∧
      (evaluate recognitionGateSpec herdClaim
        { canonicalEvidence with integrity := IntegrityStatus.compromised }
        [] 10).outcome = GateOutcome.denied ∧
      (evaluate financingGateSpec herdClaim canonicalEvidence [] 10).outcome
        = GateOutcome.conditional ∧
      (evaluate recognitionGateSpec herdClaim
        { canonicalEvidence with
          verification := VerificationStatus.unverified }
        [] 10).outcome = GateOutcome.pending ∧
      (evaluate recognitionGateSpec herdClaim
        { canonicalEvidence with scope := EvidenceScope.health }
        [] 10).outcome = GateOutcome.referred := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Conditional, pending and referred are not denial: distinct outcomes
with distinct required next steps. -/
def nextStep : GateOutcome → String
  | GateOutcome.approved => "proceed"
  | GateOutcome.denied => "appeal or reapply with new evidence"
  | GateOutcome.conditional => "satisfy the stated condition"
  | GateOutcome.pending => "await verification"
  | GateOutcome.referred => "apply to the referred authority"

theorem non_denial_outcomes_distinct :
    GateOutcome.conditional ≠ GateOutcome.denied ∧
      GateOutcome.pending ≠ GateOutcome.denied ∧
      GateOutcome.referred ≠ GateOutcome.denied ∧
      nextStep GateOutcome.conditional ≠ nextStep GateOutcome.denied ∧
      nextStep GateOutcome.pending ≠ nextStep GateOutcome.denied := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Boolean collapse of outcomes: approved versus everything else. -/
def collapseOutcome : GateOutcome → Bool
  | GateOutcome.approved => true
  | _ => false

/-- NEGATIVE (dropped hypothesis: the five-outcome distinction). Collapse
outcomes to a Boolean and conditional, pending and denied become
indistinguishable, while their required next steps differ: the collapse
destroys exactly the information the applicant needs. Same model, one
distinction dropped. -/
theorem boolean_collapse_NEGATIVE :
    collapseOutcome GateOutcome.conditional =
        collapseOutcome GateOutcome.denied ∧
      collapseOutcome GateOutcome.pending =
        collapseOutcome GateOutcome.denied ∧
      nextStep GateOutcome.conditional ≠ nextStep GateOutcome.denied ∧
      nextStep GateOutcome.pending ≠ nextStep GateOutcome.denied := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> decide

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.evaluate_trace_complete
#print axioms InstitutionalAccessControl.evaluate_approved_requires
#print axioms InstitutionalAccessControl.witness_1818
#print axioms InstitutionalAccessControl.non_denial_outcomes_distinct
#print axioms InstitutionalAccessControl.boolean_collapse_NEGATIVE
