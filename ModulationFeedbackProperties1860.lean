/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import AntiSelfConfirmingControl1859

/-!
# Modulation feedback properties: dynamic properties under named
assumptions (Stage 1860)

Plan objective (Phase F): prove dynamic properties of the
resulting control system under named assumptions. The assumptions
are named, not hidden: (A1) feedback parameters -- approved access
adds 5 revenue and 2 repayment capacity, restricted access adds 0
(Stage 1854, supplied); (A2) fresh observation evidence each period
(Stage 1853 `evidenceAt`, supplied); (A3) the bank criterion is
repayment at least 5 and the farmer starts at repayment 3, revenue
6 (Stage 1823); (A4) the restricted regime grants no facility, the
financed counterfactual grants one (Stages 1828/1854); (A5)
canonical governance keeps the verifier independent (Stage 1839).
Under A1-A5 the composed system has six proved properties:
persistence of the restricted loop at every date, one-step escape
under financed access, feedback monotonicity in the outcome,
sensitivity to classifier drift and threshold revision with the
actor fixed, preserved contestability with justified denials still
upheld, and non-identifiability of the change source from the
classification alone. Dropping A4 breaks persistence; dropping A5
breaks meaningful appeal. This is the Phase F milestone: a dynamic
control system accounting for feedback, classification change and
self-reinforcing exclusion, with safeguards.

Composition (exact): Stage 1855 `endogenous_loop_persists`;
Stage 1854 `feedback_outcome_dependence` / `witness_1854`;
Stage 1857 `classifier_drift_canonical`; Stage 1858 `witness_1858`;
Stage 1859 `safeguard_bundle` / `not_all_adverse_self_confirming`;
Stage 1856 `classification_only_attribution_NEGATIVE`; Stage 1843
`captured_review_not_meaningful_NEGATIVE`. Salvage: none kept
as-is from the superseded batch1853-1860; capstone idea rebuilt
over the plan's Phase F objects.

**Status: PARTIAL.** Properties proved in-model under A1-A5;
institutional viability (Phase G, Stages 1861-1864) is not claimed
and no residual count changes. Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged.
-/

namespace InstitutionalAccessControl

/-- Feedback monotonicity: approved access produces at least as
much next-period revenue and repayment capacity as any other
outcome, for any starting values (assumption A1). -/
theorem feedback_monotone (outcome : GateOutcome) (income repayment : Nat) :
    revenueAfter outcome income ≤ revenueAfter GateOutcome.approved income ∧
      repaymentAfter outcome repayment ≤
        repaymentAfter GateOutcome.approved repayment := by
  cases outcome <;> simp [revenueAfter, repaymentAfter]

/-- Headline (PARTIAL as a stage, proved in-model under A1-A5):
the six dynamic properties of the Phase F system on one common
path. (1) Persistence: every restricted iterate is ineligible,
conditional, revenue 6. (2) Escape: financed access reaches
eligible at revenue 11 in one step. (3) Monotonicity: approval
dominates every other outcome in next-period observation.
(4) Modulation sensitivity: drift and revision reclassify fixed
data. (5) Contestability preserved: safeguard bundle holds and
the justified denial is upheld, so control is neither
unchallengeable nor universally approving. (6) Attribution limit:
the classification alone cannot identify the change source. -/
theorem modulation_feedback_properties :
    (∀ n : Nat,
      (iterateState n canonicalDynamicState).classification =
        Classification.ineligible ∧
      (iterateState n canonicalDynamicState).decision.outcome =
        GateOutcome.conditional ∧
      (iterateState n canonicalDynamicState).data.income = 6) ∧
    ((stepState financedDynamicState).classification =
        Classification.eligible ∧
      (stepState financedDynamicState).data.income = 11) ∧
    (∀ outcome : GateOutcome, ∀ income repayment : Nat,
      revenueAfter outcome income ≤
          revenueAfter GateOutcome.approved income ∧
        repaymentAfter outcome repayment ≤
          repaymentAfter GateOutcome.approved repayment) ∧
    (driftClassify bankClassifierAt10 capableData =
        Classification.eligible ∧
      driftClassify bankClassifierAt20 capableData =
        Classification.ineligible ∧
      revisedClassify canonicalRevision TransitionPolicy.immediate
          farmerData.qualification 20 = Classification.ineligible ∧
      revisedClassify canonicalRevision TransitionPolicy.grandfathered
          farmerData.qualification 20 = Classification.eligible) ∧
    (IndependentOf canonicalGovernance verifierInst bank ∧
      MeaningfulAppeal recognitionGateSpec canonicalGovernance
        canonicalAppeal erroneousEvidence
        (correctEvidence erroneousEvidence 12) verifierInst 20 30 ∧
      (applyOutcome justifiedDenialAppeal AppealOutcome.upheld
          (resubmit recognitionGateSpec overstatedClaim
            canonicalEvidence [] 20)).outcome = GateOutcome.denied) ∧
    ¬ ∃ attributeSource : Classification → ChangeSource,
        attributeSource Classification.ineligible = ChangeSource.genuine ∧
          attributeSource Classification.ineligible =
            ChangeSource.measurement := by
  refine ⟨?_, ⟨witness_1854.2.2.1, witness_1854.2.2.2⟩,
    feedback_monotone,
    ⟨classifier_drift_canonical.2.1, classifier_drift_canonical.2.2.1,
      witness_1858.2.2.1, witness_1858.2.2.2⟩,
    ⟨safeguard_bundle.1, safeguard_bundle.2.2.1,
      not_all_adverse_self_confirming.2.1⟩,
    classification_only_attribution_NEGATIVE.2.2⟩
  intro n
  exact ⟨(endogenous_loop_persists n).2.2.1,
    (endogenous_loop_persists n).2.2.2.1,
    (endogenous_loop_persists n).2.2.2.2.1⟩

/-- Witness: the dynamic system exhibited at three dates --
restricted persistence at date 12, financed escape at date 11,
drift reclassification at date 20, contestability intact. -/
theorem witness_1860 :
    (iterateState 2 canonicalDynamicState).classification =
        Classification.ineligible ∧
      (iterateState 2 canonicalDynamicState).time = 12 ∧
      (stepState financedDynamicState).classification =
        Classification.eligible ∧
      driftClassify bankClassifierAt20 capableData =
        Classification.ineligible ∧
      MeaningfulAppeal recognitionGateSpec canonicalGovernance
        canonicalAppeal erroneousEvidence
        (correctEvidence erroneousEvidence 12) verifierInst 20 30 :=
  ⟨(endogenous_loop_persists 2).2.2.1, rfl, witness_1854.2.2.1,
    classifier_drift_canonical.2.2.1, canonical_meaningful_appeal⟩

/-- NEGATIVE (dropped named assumptions). Drop A4 (grant the
facility) and persistence fails at the first step. Drop A5
(captured governance) and the appeal that safeguards the loop is
no longer meaningful, though disclosure and timeliness stand
(Stage 1843). The properties hold under their named assumptions
and not without them. Same model, assumptions dropped one at a
time. -/
theorem assumption_drop_NEGATIVE :
    (stepState financedDynamicState).classification =
        Classification.eligible ∧
      (stepState canonicalDynamicState).classification =
        Classification.ineligible ∧
      ¬ MeaningfulAppeal recognitionGateSpec capturedGovernance
          canonicalAppeal erroneousEvidence
          (correctEvidence erroneousEvidence 12) verifierInst 20 30 :=
  ⟨witness_1854.2.2.1, classification_feedback_canonical.2.1,
    captured_review_not_meaningful_NEGATIVE.2.2⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.feedback_monotone
#print axioms InstitutionalAccessControl.modulation_feedback_properties
#print axioms InstitutionalAccessControl.witness_1860
#print axioms InstitutionalAccessControl.assumption_drop_NEGATIVE
