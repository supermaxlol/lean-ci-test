/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import DynamicAccessState1853

/-!
# Classification feedback: decisions shape subsequent observations
(Stage 1854)

Plan objective (Phase F): model the feedback from access decisions
to subsequent observations, the `A_t -> Y_t -> D_{t+1}` leg of the
loop `D_t -> C_t -> A_t -> Y_t -> D_{t+1}`. Approved financing
raises next-period revenue (the `income` field of the dated actor
data) and measured repayment capacity; any non-approved outcome --
denied, conditional, pending or referred, kept distinct and not
collapsed to a Boolean -- leaves both unchanged: limited investment,
limited revenue. The next dated state is then rebuilt coherently
(Stage 1853), so the next classification is computed from data the
previous decision helped produce. That is the mechanism by which a
system can produce the evidence later used to justify its own
earlier decision.

Composition (exact): Stage 1853 `mkDynamicState_coherent` /
`canonical_dynamic_state`; Stage 1828 `witness_1828` (granting a
facility approves the financing leg); Stage 1823
`modular_classification_differs`. Salvage: none kept as-is from the
superseded batch1853-1860; accumulation/persistence ideas rebuilt
as an explicit outcome-dependent transition.

**Status: PARTIAL.** The feedback increments (+5 revenue, +2
repayment capacity under approval, 0 otherwise) are supplied
modelling parameters, not derived from a production function;
deriving them from the dated economic path is open. Counts
0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Next-period revenue as a function of the access outcome `A_t`
and current revenue: approval finances investment and revenue
rises; every non-approved outcome leaves revenue where it was. -/
def revenueAfter : GateOutcome → Nat → Nat
  | GateOutcome.approved, income => income + 5
  | _, income => income

/-- Next-period measured repayment capacity: approval lets the
actor build a repayment record; restricted access does not. -/
def repaymentAfter : GateOutcome → Nat → Nat
  | GateOutcome.approved, repayment => repayment + 2
  | _, repayment => repayment

/-- The subsequent observation `D_{t+1}` produced by a dated state:
same actor, qualification, health and herd; income and repayment
moved by the decision the state recorded. -/
def nextData (s : DynamicAccessState) : ActorData :=
  { s.data with
    income := revenueAfter s.decision.outcome s.data.income
    repayment := repaymentAfter s.decision.outcome s.data.repayment }

/-- One feedback step: advance the date, replace the data by the
observation the decision produced, re-observe the evidence at the
new date, and recompute classification and decision coherently. -/
def stepState (s : DynamicAccessState) : DynamicAccessState :=
  mkDynamicState (s.time + 1) (nextData s) s.classifier s.gate s.claim
    (evidenceAt (s.time + 1)) s.facilities

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): the
feedback step preserves coherence and trace completeness whenever
the starting state is coherent (Stage 1853 composed). The loop
stays on computed classifications and traced decisions at every
date; it never drifts into supplied labels. -/
theorem stepState_coherent (s : DynamicAccessState)
    (h : CoherentState s) :
    CoherentState (stepState s) ∧
      TraceComplete s.gate (stepState s).decision ∧
      (stepState s).time = s.time + 1 :=
  ⟨(mkDynamicState_coherent (s.time + 1) (nextData s) s.classifier
      s.gate s.claim (evidenceAt (s.time + 1)) s.facilities h.2.2.2.1).1,
    (mkDynamicState_coherent (s.time + 1) (nextData s) s.classifier
      s.gate s.claim (evidenceAt (s.time + 1)) s.facilities h.2.2.2.1).2,
    rfl⟩

/-- Headline leg 2: approval grows the next observation, for any
state; restricted access stagnates it, for any state and any
non-approved outcome. The decision is causally upstream of the
data the next classification will read. -/
theorem feedback_outcome_dependence (s : DynamicAccessState) :
    (s.decision.outcome = GateOutcome.approved →
      (nextData s).income = s.data.income + 5 ∧
        (nextData s).repayment = s.data.repayment + 2) ∧
    (s.decision.outcome ≠ GateOutcome.approved →
      (nextData s).income = s.data.income ∧
        (nextData s).repayment = s.data.repayment) := by
  refine ⟨?_, ?_⟩
  · intro h
    unfold nextData
    rw [h]
    exact ⟨rfl, rfl⟩
  · intro h
    unfold nextData
    cases ho : s.decision.outcome with
    | approved => exact absurd ho h
    | denied => exact ⟨rfl, rfl⟩
    | conditional => exact ⟨rfl, rfl⟩
    | pending => exact ⟨rfl, rfl⟩
    | referred => exact ⟨rfl, rfl⟩

/-- The financed counterfactual state: same farmer, same date, same
gate, with a financing facility granted. Stage 1828's witness is
that this approves the financing leg. -/
def financedDynamicState : DynamicAccessState :=
  mkDynamicState 10 farmerData bankClassifier financingGateSpec herdClaim
    (evidenceAt 10) [⟨bank, herdClaim, 6⟩]

/-- Headline leg 3, the plan's example in one step: the canonical
restricted state (bank-ineligible, financing conditional, no
facility) produces exactly the same data next period -- low
revenue observed again -- while the financed state produces
revenue 11 and repayment capacity 5, which the bank classifier
then reads as eligible. Same initial data; the access decision
alone separates the two futures. -/
theorem classification_feedback_canonical :
    nextData canonicalDynamicState = farmerData ∧
      (stepState canonicalDynamicState).classification =
        Classification.ineligible ∧
      financedDynamicState.decision.outcome = GateOutcome.approved ∧
      (nextData financedDynamicState).income = 11 ∧
      (nextData financedDynamicState).repayment = 5 ∧
      bankClassifier.classify (nextData financedDynamicState) =
        Classification.eligible ∧
      canonicalDynamicState.classification = Classification.ineligible :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    canonical_dynamic_state.2.2.1⟩

/-- Witness: feedback applied -- restricted access reproduces the
low observation, financed access escapes it, on one common path. -/
theorem witness_1854 :
    CoherentState (stepState canonicalDynamicState) ∧
      (stepState canonicalDynamicState).data = farmerData ∧
      (stepState financedDynamicState).classification =
        Classification.eligible ∧
      (stepState financedDynamicState).data.income = 11 :=
  ⟨(stepState_coherent canonicalDynamicState
      canonical_dynamic_state.1).1,
    classification_feedback_canonical.1, by decide, by decide⟩

/-- Access-blind transition: next data is current data whatever the
decision was. -/
def blindNextData (s : DynamicAccessState) : ActorData := s.data

/-- NEGATIVE (dropped hypothesis: decision-dependence of the next
observation). Under the access-blind transition the financed
future is indistinguishable from the restricted future -- same
data, still bank-ineligible -- so the escape the feedback model
proves is destroyed. Feedback is load-bearing: without it, access
decisions cannot change future measured outcomes and the plan's
loop does not exist. Same model, one leg dropped. -/
theorem access_blind_NEGATIVE :
    blindNextData financedDynamicState = farmerData ∧
      bankClassifier.classify (blindNextData financedDynamicState) =
        Classification.ineligible ∧
      bankClassifier.classify (nextData financedDynamicState) =
        Classification.eligible :=
  ⟨rfl, modular_classification_differs.1,
    classification_feedback_canonical.2.2.2.2.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.stepState_coherent
#print axioms InstitutionalAccessControl.feedback_outcome_dependence
#print axioms InstitutionalAccessControl.classification_feedback_canonical
#print axioms InstitutionalAccessControl.witness_1854
#print axioms InstitutionalAccessControl.access_blind_NEGATIVE
