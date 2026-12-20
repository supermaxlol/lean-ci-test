/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import ThresholdRevision1858

/-!
# Anti-self-confirming control: safeguards against treating own
exclusions as independent evidence (Stage 1859)

Plan objective (Phase F): establish safeguards against systems
treating their own previous exclusions as independent evidence of
ineligibility, through independent re-evaluation, alternative
evidence, correction of historical classifications and
counterfactual tests -- without assuming every adverse
classification is self-confirming. Evidence provenance is tagged:
a prior exclusion by the same system is inadmissible as
classification evidence, while independent and alternative-source
evidence is admissible. The canonical loop (Stage 1855) is proved
self-confirming by the counterfactual test: restricted access
reproduces ineligibility forever, financed access escapes in one
step on identical initial data. The safeguard bundle composes
Phase D: independent reviewer (Stage 1839), meaningful appeal with
correction and reversal of the incorrect denial (Stage 1843), and
alternative-mandate evidence (employer-eligible, Stage 1823). And
not every adverse outcome is self-confirming: the justified denial
is upheld under the same meaningful appeal (Stage 1843), and a
genuinely low repayment record stays ineligible even with financed
access, so adverse persistence alone does not prove the loop.

Composition (exact): Stage 1855 `endogenous_loop_persists` /
`restriction_drop_NEGATIVE`; Stage 1839 `IndependentOf` /
`canonical_reviewer_independent` / `nominal_not_independent_NEGATIVE`;
Stage 1843 `canonical_meaningful_appeal` / `justified_denial_upheld`;
Stage 1823 `modular_classification_differs`. Salvage: none kept
as-is from the superseded batch1853-1860; audit idea rebuilt as
provenance-tagged admissibility plus the counterfactual test.

**Status: PARTIAL.** Safeguards proved in-model on the common
path; whether a real institution's evidence is in fact independent
of its own exclusions is an empirical/governance question not
established here. Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Provenance of evidence offered for a classification. A prior
exclusion by the same system is a distinct origin from independent
or alternative-source evidence. -/
inductive EvidenceOrigin where
  | independent
  | alternativeSource
  | ownPriorExclusion
  deriving DecidableEq, Repr

/-- Safeguard admissibility: evidence whose origin is the system's
own prior exclusion is inadmissible as evidence of ineligibility;
independent and alternative-source evidence is admissible. -/
def SafeguardAdmissible (origin : EvidenceOrigin) : Prop :=
  origin ≠ EvidenceOrigin.ownPriorExclusion

/-- A state is self-confirming under the counterfactual test: it
is ineligible, its restricted successor is ineligible, and the
financed counterfactual on the same initial data escapes to
eligible. Persistence plus counterfactual escape, not persistence
alone. -/
def SelfConfirming (restricted financed : DynamicAccessState) : Prop :=
  restricted.classification = Classification.ineligible ∧
    (stepState restricted).classification = Classification.ineligible ∧
    (stepState financed).classification = Classification.eligible ∧
    financed.data = restricted.data

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): the
safeguard separates origins, and the canonical loop is
self-confirming by the counterfactual test -- ineligible now,
ineligible at every restricted iterate (Stage 1855), eligible in
one financed step on identical data. -/
theorem canonical_self_confirming :
    ¬ SafeguardAdmissible EvidenceOrigin.ownPriorExclusion ∧
      SafeguardAdmissible EvidenceOrigin.independent ∧
      SafeguardAdmissible EvidenceOrigin.alternativeSource ∧
      SelfConfirming canonicalDynamicState financedDynamicState ∧
      ∀ n : Nat, (iterateState n canonicalDynamicState).classification =
        Classification.ineligible := by
  refine ⟨?_, by intro h; exact absurd h (by decide),
    by intro h; exact absurd h (by decide),
    ⟨canonical_dynamic_state.2.2.1,
      classification_feedback_canonical.2.1,
      witness_1854.2.2.1, rfl⟩, ?_⟩
  · intro h
    exact h rfl
  · intro n
    exact (endogenous_loop_persists n).2.2.1

/-- Headline leg 2, the safeguard bundle on one common path:
independent re-evaluation (verifier independent of the bank under
canonical governance, Stage 1839), alternative evidence
(employer-eligible on the same data, Stage 1823), correction of
the historical record through meaningful appeal reversing the
incorrect denial (Stage 1843), and the counterfactual test above.
Each safeguard is a composed earlier theorem, not a fresh
predicate. -/
theorem safeguard_bundle :
    IndependentOf canonicalGovernance verifierInst bank ∧
      employerClassifier.classify farmerData = Classification.eligible ∧
      MeaningfulAppeal recognitionGateSpec canonicalGovernance
        canonicalAppeal erroneousEvidence
        (correctEvidence erroneousEvidence 12) verifierInst 20 30 ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
          correctedRedecision).outcome = GateOutcome.approved ∧
      SelfConfirming canonicalDynamicState financedDynamicState :=
  ⟨witness_1839.2.2.2, modular_classification_differs.2.1,
    canonical_meaningful_appeal, witness_1843.2.1,
    canonical_self_confirming.2.2.2.1⟩

/-- Genuinely low data: repayment capacity 0. Even financed access
raises it only to 2, still below the bank criterion 5. -/
def genuinelyLowData : ActorData := { farmerData with repayment := 0 }

/-- Headline leg 3, not every adverse classification is
self-confirming: the justified denial is upheld under the same
meaningful appeal that reverses the incorrect one (Stage 1843),
the overstated claim is not true in the modelled world, and
genuinely low data stays bank-ineligible even after the financed
feedback step. Adverse persistence has non-self-confirming
instances in the same model. -/
theorem not_all_adverse_self_confirming :
    MeaningfulAppeal recognitionGateSpec canonicalGovernance
        justifiedDenialAppeal canonicalEvidence canonicalEvidence
        verifierInst 20 30 ∧
      (applyOutcome justifiedDenialAppeal AppealOutcome.upheld
          (resubmit recognitionGateSpec overstatedClaim
            canonicalEvidence [] 20)).outcome = GateOutcome.denied ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim ∧
      bankClassify genuinelyLowData = Classification.ineligible ∧
      bankClassify { genuinelyLowData with
          repayment := repaymentAfter GateOutcome.approved
            genuinelyLowData.repayment } = Classification.ineligible :=
  ⟨justified_denial_upheld.1, justified_denial_upheld.2.1,
    justified_denial_upheld.2.2.1, by decide, by decide⟩

/-- Witness: safeguards applied -- own-exclusion evidence refused,
independent re-evaluation and correction available, counterfactual
escape exhibited, justified denial still upheld. -/
theorem witness_1859 :
    ¬ SafeguardAdmissible EvidenceOrigin.ownPriorExclusion ∧
      IndependentOf canonicalGovernance verifierInst bank ∧
      SelfConfirming canonicalDynamicState financedDynamicState ∧
      (applyOutcome justifiedDenialAppeal AppealOutcome.upheld
          (resubmit recognitionGateSpec overstatedClaim
            canonicalEvidence [] 20)).outcome = GateOutcome.denied :=
  ⟨canonical_self_confirming.1, safeguard_bundle.1,
    canonical_self_confirming.2.2.2.1,
    not_all_adverse_self_confirming.2.1⟩

/-- Classification by prior classification alone: the system reads
its own previous exclusion as the evidence. -/
def selfConfirmingClassify (prior : Classification) : Classification :=
  prior

/-- NEGATIVE (dropped hypothesis: the safeguard). Classify from
the prior exclusion and ineligibility reproduces itself even
though independent/alternative evidence and the counterfactual
both read eligible on the same actor; and under captured
governance the independent-re-evaluation leg itself fails
(Stage 1839), so nominal separation cannot substitute for it.
The safeguard is load-bearing. Same model, legs dropped. -/
theorem safeguard_drop_NEGATIVE :
    selfConfirmingClassify canonicalDynamicState.classification =
        Classification.ineligible ∧
      employerClassifier.classify farmerData = Classification.eligible ∧
      (stepState financedDynamicState).classification =
        Classification.eligible ∧
      ¬ IndependentOf capturedGovernance verifierInst registry :=
  ⟨canonical_dynamic_state.2.2.1, modular_classification_differs.2.1,
    witness_1854.2.2.1, nominal_not_independent_NEGATIVE.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.canonical_self_confirming
#print axioms InstitutionalAccessControl.safeguard_bundle
#print axioms InstitutionalAccessControl.not_all_adverse_self_confirming
#print axioms InstitutionalAccessControl.witness_1859
#print axioms InstitutionalAccessControl.safeguard_drop_NEGATIVE
