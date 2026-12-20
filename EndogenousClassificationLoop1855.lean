/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import ClassificationFeedback1854

/-!
# Endogenous classification loop: restricted access reproduces the
low classification (Stage 1855)

Plan objective (Phase F): construct a witness in which restricted
access changes future measured outcomes. The witness is the plan's
own chain, iterated: low classification -> no financing -> limited
investment -> low revenue -> low classification again. On the
common path the farmer is bank-ineligible (repayment 3 against the
bank criterion 5, Stage 1823), the financing gate is conditional
with no facility (Stages 1818/1853), so the feedback step
(Stage 1854) reproduces exactly the same data, and by induction
every iterate is bank-ineligible, financing-conditional, at revenue
6, for all dates. The classification at each date is computed from
data the previous restriction produced: the loop is endogenous, not
a supplied sequence of labels. The financed counterfactual escapes
in one step, which is what makes the persistence attributable to
restricted access rather than to the actor.

Composition (exact): Stage 1854 `classification_feedback_canonical`
/ `stepState_coherent`; Stage 1853 `canonical_dynamic_state`;
Stage 1823 `modular_classification_differs` (employer-eligible on
the same data: the actor's qualification did not deteriorate).
Salvage: none kept as-is from the superseded batch1853-1860;
exclusion-persistence idea rebuilt as an induction over the
feedback step.

**Status: PARTIAL.** Persistence is proved for the canonical
restricted regime under the Stage 1854 supplied feedback parameters
and fresh evidence each period; it is not a claim that every
adverse classification is self-confirming (Stage 1859 separates
that), nor that real revenue dynamics take this form. Counts
0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Iterate the feedback step `n` times. -/
def iterateState : Nat → DynamicAccessState → DynamicAccessState
  | 0, s => s
  | n + 1, s => stepState (iterateState n s)

/-- The canonical state at an arbitrary date in the restricted
regime: same data, classifier, gate, claim and empty facilities,
evidence re-observed at that date. -/
def restrictedStateAt (t : Time) : DynamicAccessState :=
  mkDynamicState t farmerData bankClassifier financingGateSpec herdClaim
    (evidenceAt t) []

/-- At every date the restricted financing decision is conditional:
fresh evidence is admissible, quantity suffices, and with no
facility the financing leg is exactly the conditional branch of
Stage 1818 `evaluate`. -/
theorem restricted_outcome (t : Time) :
    (restrictedStateAt t).decision.outcome = GateOutcome.conditional := by
  simp [restrictedStateAt, mkDynamicState, evaluate, financingGateSpec,
    rulebookV1, evidenceAt, canonicalEvidence, evidenceFromRecord,
    canonicalRecord, admissibleBool, Admissible, FinancingAuthorized,
    herdClaim]

/-- The restricted observation reproduces itself at every date:
non-approved outcome, stagnant feedback (Stage 1854
`feedback_outcome_dependence` composed). -/
theorem nextData_restricted (t : Time) :
    nextData (restrictedStateAt t) = farmerData := by
  have h := (feedback_outcome_dependence (restrictedStateAt t)).2
    (by rw [restricted_outcome t]; decide)
  simp [nextData, revenueAfter, repaymentAfter,
    restrictedStateAt, mkDynamicState, farmerData] at h ⊢
  exact ⟨h.2, h.1⟩

/-- One restricted step moves the restricted state to the next
date unchanged in data: conditional outcome, stagnant observation
(Stage 1854), recomputed ineligible classification. -/
theorem restricted_step (t : Time) :
    stepState (restrictedStateAt t) = restrictedStateAt (t + 1) := by
  unfold stepState
  rw [nextData_restricted t]
  rfl

/-- Headline (PARTIAL as a stage, proved in-model): the endogenous
loop persists for all iterates. Every iterate of the canonical
state is the restricted state at date `10 + n`: data exactly
`farmerData`, bank-ineligible, financing-conditional, revenue 6,
repayment 3, no financing authorized, coherent with a complete
trace -- while the employer classification of the same data stays
eligible, so what persists is the bank-mandate outcome of
restricted access, not a general deterioration of the actor. -/
theorem endogenous_loop_persists (n : Nat) :
    iterateState n canonicalDynamicState = restrictedStateAt (10 + n) ∧
      (iterateState n canonicalDynamicState).data = farmerData ∧
      (iterateState n canonicalDynamicState).classification =
        Classification.ineligible ∧
      (iterateState n canonicalDynamicState).decision.outcome =
        GateOutcome.conditional ∧
      (iterateState n canonicalDynamicState).data.income = 6 ∧
      (iterateState n canonicalDynamicState).data.repayment = 3 ∧
      CoherentState (iterateState n canonicalDynamicState) ∧
      employerClassifier.classify
          (iterateState n canonicalDynamicState).data =
        Classification.eligible := by
  have hstate : iterateState n canonicalDynamicState =
      restrictedStateAt (10 + n) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      show stepState (iterateState k canonicalDynamicState) =
        restrictedStateAt (10 + (k + 1))
      rw [ih]
      have h := restricted_step (10 + k)
      rwa [show 10 + k + 1 = 10 + (k + 1) from by omega] at h
  refine ⟨hstate, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hstate]
  · rfl
  · exact modular_classification_differs.1
  · exact restricted_outcome (10 + n)
  · rfl
  · rfl
  · exact (mkDynamicState_coherent (10 + n) farmerData bankClassifier
      financingGateSpec herdClaim (evidenceAt (10 + n)) [] rfl).1
  · exact modular_classification_differs.2.1

/-- Witness: the loop exhibited at dates 10, 11 and 12 -- low
classification, no financing, low revenue, low classification
again, each date's classification computed from the previous
date's restricted outcome. -/
theorem witness_1855 :
    (iterateState 0 canonicalDynamicState).classification =
        Classification.ineligible ∧
      (iterateState 1 canonicalDynamicState).decision.outcome =
        GateOutcome.conditional ∧
      (iterateState 1 canonicalDynamicState).data.income = 6 ∧
      (iterateState 2 canonicalDynamicState).classification =
        Classification.ineligible ∧
      ¬ FinancingAuthorized [] herdClaim :=
  ⟨(endogenous_loop_persists 0).2.2.1,
    (endogenous_loop_persists 1).2.2.2.1,
    (endogenous_loop_persists 1).2.2.2.2.1,
    (endogenous_loop_persists 2).2.2.1,
    canonical_dynamic_state.2.2.2.2.2.2.2⟩

/-- NEGATIVE (dropped hypothesis: restricted access). Grant the
facility -- drop exactly the restriction -- and the loop breaks in
one step: the next classification is eligible at revenue 11, on
identical initial data. Persistence is therefore attributable to
the access restriction inside this model, not to the actor's
qualification, which the employer reads as eligible throughout.
Same model, one hypothesis dropped. -/
theorem restriction_drop_NEGATIVE :
    (stepState financedDynamicState).classification =
        Classification.eligible ∧
      (stepState financedDynamicState).data.income = 11 ∧
      (stepState canonicalDynamicState).classification =
        Classification.ineligible ∧
      financedDynamicState.data = canonicalDynamicState.data :=
  ⟨witness_1854.2.2.1, witness_1854.2.2.2,
    classification_feedback_canonical.2.1, rfl⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.restricted_step
#print axioms InstitutionalAccessControl.endogenous_loop_persists
#print axioms InstitutionalAccessControl.witness_1855
#print axioms InstitutionalAccessControl.restriction_drop_NEGATIVE
