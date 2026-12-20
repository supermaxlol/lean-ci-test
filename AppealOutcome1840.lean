/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IndependentReview1839

/-!
# Appeal outcome: upheld, reversed, remanded (Stage 1840)

Plan objective (Phase D): model upheld, reversed and remanded
decisions. (The plan table prints this module `AppealOutcome1830`;
1830 is SequentialGateComposition, so the module number is 1840.)
Salvage (audited): the superseded remedy draft's three-way outcome and
affirm-only NEGATIVE shape, rebuilt over the Phase A decision trace
and the Stage 1838 correction/resubmission path instead of a local
trace type. `DisputeFinality` (Stage 1068) reversal of disputed-fund
events is a different semantics -- payment finality, not gate-decision
review -- and is named in the overlap audit, not identified.

Semantics: upheld leaves the challenged decision standing; reversed
substitutes the re-decision on corrected/resubmitted evidence;
remanded returns the same claim to the original gate in a pending
state for re-decision. The three outcomes are distinct in what they
do to the challenged decision, and reversal of the Stage 1820
incorrect denial is exhibited, not assumed.

Composition (exact): Stage 1838 `correction_resubmission_approves` /
`resubmit`, Stage 1837 `canonicalAppeal`, Stage 1820
`incorrect_rejection_record_error_case`.

**Status: PARTIAL.** Outcome semantics proved in-model; which outcome
a reviewer must reach on given grounds is Stage 1843's question, and
enforcement of a reversal is not modelled. Counts 0/2/10 unchanged.

-/

namespace InstitutionalAccessControl

/-- The three appeal outcomes. Upheld: the challenged decision stands.
Reversed: a re-decision substitutes for it. Remanded: the claim
returns to the original gate for re-decision. -/
inductive AppealOutcome where
  | upheld
  | reversed
  | remanded
  deriving DecidableEq, Repr

/-- Apply an appeal outcome. `redecision` is the decision on
corrected or resubmitted evidence (Stage 1838); it is used only on
reversal. Remand reopens the challenged decision as pending at the
same gate on the same claim, recording that verification is awaited
anew; it neither upholds the denial nor substitutes an approval. -/
def applyOutcome (a : Appeal) (o : AppealOutcome)
    (redecision : GateDecision) : GateDecision :=
  match o with
  | AppealOutcome.upheld => a.challenged
  | AppealOutcome.reversed => redecision
  | AppealOutcome.remanded =>
      { a.challenged with
        outcome := GateOutcome.pending,
        reasons := [Reason.verificationPending] }

/-- The corrected re-decision on the common path: resubmission of the
corrected evidence through the recognition gate (Stage 1838). -/
def correctedRedecision : GateDecision :=
  resubmit recognitionGateSpec herdClaim
    (correctEvidence erroneousEvidence 12) [] 10

/-- Upheld preserves the challenged decision exactly, for any appeal. -/
theorem upheld_preserves (a : Appeal) (redecision : GateDecision) :
    applyOutcome a AppealOutcome.upheld redecision = a.challenged :=
  rfl

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): reversal
actually changes the Stage 1820 incorrect denial into an approval of
the same claim, composing Stage 1838 correction and resubmission. An
appeal mechanism incapable of this would not be contestability. -/
theorem reversal_changes_incorrect_denial :
    canonicalAppeal.challenged.outcome = GateOutcome.denied ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).claim = herdClaim ∧
      ClaimTrue canonicalWorld herdClaim :=
  ⟨incorrect_rejection_record_error_case.2.2.2.2.2.1,
    correction_resubmission_approves.2.2.1, rfl,
    incorrect_rejection_record_error_case.1⟩

/-- Headline leg 2: remand is a third state, distinct from both
upholding the denial and reversing to approval: same gate, same
claim, outcome pending. -/
theorem remand_reopens :
    (applyOutcome canonicalAppeal AppealOutcome.remanded
        correctedRedecision).outcome = GateOutcome.pending ∧
      (applyOutcome canonicalAppeal AppealOutcome.remanded
        correctedRedecision).gate = recognitionGate ∧
      (applyOutcome canonicalAppeal AppealOutcome.remanded
        correctedRedecision).claim = herdClaim ∧
      GateOutcome.pending ≠ GateOutcome.denied ∧
      GateOutcome.pending ≠ GateOutcome.approved :=
  ⟨rfl, rfl, rfl, by decide, by decide⟩

/-- The three outcomes are pairwise distinct as outcomes, and on the
canonical appeal they produce three distinct decision outcomes:
denied, approved, pending. -/
theorem outcomes_distinct :
    AppealOutcome.upheld ≠ AppealOutcome.reversed ∧
      AppealOutcome.upheld ≠ AppealOutcome.remanded ∧
      AppealOutcome.reversed ≠ AppealOutcome.remanded ∧
      (applyOutcome canonicalAppeal AppealOutcome.upheld
          correctedRedecision).outcome = GateOutcome.denied ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
          correctedRedecision).outcome = GateOutcome.approved ∧
      (applyOutcome canonicalAppeal AppealOutcome.remanded
          correctedRedecision).outcome = GateOutcome.pending :=
  ⟨by decide, by decide, by decide,
    incorrect_rejection_record_error_case.2.2.2.2.2.1,
    correction_resubmission_approves.2.2.1, rfl⟩

/-- Witness: all three outcomes available on the canonical appeal with
independent review assigned (Stage 1839) -- the outcome set is not
affirm-only. -/
theorem witness_1840 :
    ValidReview recognitionGateSpec canonicalGovernance canonicalAppeal
        verifierInst ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved :=
  ⟨canonical_valid_review, reversal_changes_incorrect_denial.2.1⟩

/-- NEGATIVE (dropped hypothesis: reversibility). An affirm-only
appeal system -- upheld the only available outcome -- leaves the
factually incorrect denial standing however strong the correction:
the corrected re-decision exists and approves, and affirm-only review
cannot reach it. A form without reversal or remand is not a remedy. -/
theorem affirm_only_NEGATIVE :
    (∀ o : AppealOutcome, o = AppealOutcome.upheld →
      (applyOutcome canonicalAppeal o correctedRedecision).outcome
        = GateOutcome.denied) ∧
      correctedRedecision.outcome = GateOutcome.approved ∧
      ¬ FactualCorrect canonicalWorld canonicalAppeal.challenged := by
  refine ⟨?_, correction_resubmission_approves.2.2.1,
    incorrect_rejection_record_error_case.2.2.2.2.2.2.2⟩
  intro o ho
  rw [ho]
  exact incorrect_rejection_record_error_case.2.2.2.2.2.1

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.upheld_preserves
#print axioms InstitutionalAccessControl.reversal_changes_incorrect_denial
#print axioms InstitutionalAccessControl.remand_reopens
#print axioms InstitutionalAccessControl.outcomes_distinct
#print axioms InstitutionalAccessControl.witness_1840
#print axioms InstitutionalAccessControl.affirm_only_NEGATIVE
