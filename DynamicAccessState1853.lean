/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import ModularGateComposition1828
import EndToEndAppealWitness1844

/-!
# Dynamic access state: dated actor, classification, gate, rule (Stage 1853)

Plan objective (Phase F): introduce dated actor, classification, gate
and rule states. This is the state object for the feedback loop
`D_t -> C_t -> A_t -> Y_t -> D_{t+1}`: at each date the actor data
`D_t`, the mandate-relative classification `C_t`, the gate decision
`A_t` with its full trace, and the governing rule version are carried
together, and coherence ties each component to the others -- the
classification must be the classifier's classification of the dated
data, the decision must be the gate's evaluation at that date, and
the rule version must be the gate rulebook's version. A supplied
state violating coherence is exhibited, so the dating and coherence
legs are load-bearing, not decoration.

Composition (exact): Stage 1818 `evaluate` / `evaluate_trace_complete`
/ `witness_1818`; Stage 1823 `bankClassifier` / `farmerData` /
`modular_classification_differs`; Stage 1828
`modular_composition_canonical`; Phase D enters the chain through
`EndToEndAppealWitness1844` for Stages 1859-1860. Salvage: none
kept as-is from the superseded index-based batch1853-1860
(0 keep); its trajectory idea is rebuilt here as a dated coherent
state over the Phase A/B/D objects.

**Status: PARTIAL.** One actor, one classifier and one gate per
state; the feedback transition is Stage 1854, persistence Stage
1855, and no material or normative validity is claimed for the
canonical data. Counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- A dated dynamic access state: actor data, classifier and its
classification, gate, claim, evidence, facilities, the gate decision
and the governing rule version, all at one date. -/
structure DynamicAccessState where
  time : Time
  data : ActorData
  classifier : Classifier
  classification : Classification
  gate : GateSpec
  claim : Claim
  evidence : EvidenceRecord
  facilities : List Facility
  decision : GateDecision
  ruleVersion : RuleVersion

/-- Coherence: the classification is the classifier's classification
of the dated data, the decision is the gate's evaluation of the
claim on the evidence at that date, the rule version is the gate
rulebook's version, the data is the claimant's data, and the
decision is dated at the state date. -/
def CoherentState (s : DynamicAccessState) : Prop :=
  s.classification = s.classifier.classify s.data ∧
    s.decision = evaluate s.gate s.claim s.evidence s.facilities s.time ∧
    s.ruleVersion = s.gate.rulebook.version ∧
    s.data.actor = s.claim.claimant ∧
    s.decision.decidedAt = s.time

/-- Build a coherent state from its dated inputs: classification and
decision are computed, never supplied. -/
def mkDynamicState (t : Time) (data : ActorData) (classifier : Classifier)
    (gate : GateSpec) (claim : Claim) (evidence : EvidenceRecord)
    (facilities : List Facility) : DynamicAccessState :=
  ⟨t, data, classifier, classifier.classify data, gate, claim, evidence,
    facilities, evaluate gate claim evidence facilities t,
    gate.rulebook.version⟩

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): every
constructed state is coherent whenever the data is the claimant's,
and its decision trace is complete (Stage 1818
`evaluate_trace_complete` composed, not restated). -/
theorem mkDynamicState_coherent (t : Time) (data : ActorData)
    (classifier : Classifier) (gate : GateSpec) (claim : Claim)
    (evidence : EvidenceRecord) (facilities : List Facility)
    (hactor : data.actor = claim.claimant) :
    CoherentState (mkDynamicState t data classifier gate claim evidence
        facilities) ∧
      TraceComplete gate
        (mkDynamicState t data classifier gate claim evidence
          facilities).decision :=
  ⟨⟨rfl, rfl, rfl, hactor, rfl⟩,
    (evaluate_trace_complete gate claim evidence facilities t).1⟩

/-- Fresh observation evidence at date `t` on the common path: the
canonical ownership evidence re-observed at `t`, so each dated state
rests on a current observation rather than an expired record. The
refresh is a supplied modelling assumption, named here and in the
stage note; provenance soundness of a real re-observation is not
established. -/
def evidenceAt (t : Time) : EvidenceRecord :=
  { canonicalEvidence with observedAt := t }

/-- Canonical dynamic state at time 10: the farmer, bank-classified
on repayment history, at the bank financing gate with no facility.
Ownership recognition of the same claim is already approved
(Stages 1818/1828); financing access is a different decision. -/
def canonicalDynamicState : DynamicAccessState :=
  mkDynamicState 10 farmerData bankClassifier financingGateSpec herdClaim
    (evidenceAt 10) []

/-- Headline leg 2: the canonical state is coherent with a complete
trace, bank-ineligible, financing-conditional (not denied), under
rule version 1, while the employer classifies the same dated data
eligible and recognition of the same claim is approved. One actor,
one date, mandate-relative classifications, distinct gate outcomes. -/
theorem canonical_dynamic_state :
    CoherentState canonicalDynamicState ∧
      TraceComplete financingGateSpec canonicalDynamicState.decision ∧
      canonicalDynamicState.classification = Classification.ineligible ∧
      canonicalDynamicState.decision.outcome = GateOutcome.conditional ∧
      canonicalDynamicState.ruleVersion = ruleV1 ∧
      employerClassifier.classify farmerData = Classification.eligible ∧
      (evaluate recognitionGateSpec herdClaim canonicalEvidence []
          10).outcome = GateOutcome.approved ∧
      ¬ FinancingAuthorized [] herdClaim :=
  ⟨(mkDynamicState_coherent 10 farmerData bankClassifier
      financingGateSpec herdClaim (evidenceAt 10) [] rfl).1,
    (mkDynamicState_coherent 10 farmerData bankClassifier
      financingGateSpec herdClaim (evidenceAt 10) [] rfl).2,
    modular_classification_differs.1, by decide, rfl,
    modular_classification_differs.2.1, witness_1818.1,
    modular_composition_canonical.2.2.2.1⟩

/-- Witness: a coherent dated state exists on the common path with
the plan's four components -- dated actor data, classification, gate
decision and rule version -- exhibited together. -/
theorem witness_1853 :
    ∃ s : DynamicAccessState,
      CoherentState s ∧ s.time = 10 ∧ s.data = farmerData ∧
        s.classification = Classification.ineligible ∧
        s.decision.outcome = GateOutcome.conditional ∧
        s.ruleVersion = ruleV1 :=
  ⟨canonicalDynamicState, canonical_dynamic_state.1, rfl, rfl,
    canonical_dynamic_state.2.2.1, canonical_dynamic_state.2.2.2.1,
    canonical_dynamic_state.2.2.2.2.1⟩

/-- NEGATIVE (dropped hypothesis: coherence). A supplied state
asserting an eligible classification over the same dated data, gate
and rule is not coherent: the bank classifier computes ineligible.
Without the coherence leg a dated state could assert any
classification and the feedback loop of Stages 1854-1855 would be
about supplied labels, not computed ones. Same model, one leg
dropped. -/
theorem coherence_drop_NEGATIVE :
    ¬ CoherentState
        { canonicalDynamicState with
          classification := Classification.eligible } := by
  intro h
  exact absurd h.1 (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.mkDynamicState_coherent
#print axioms InstitutionalAccessControl.canonical_dynamic_state
#print axioms InstitutionalAccessControl.witness_1853
#print axioms InstitutionalAccessControl.coherence_drop_NEGATIVE
