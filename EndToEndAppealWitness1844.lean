/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MeaningfulAppeal1843

/-!
# End-to-end appeal witness: positive and negative (Stage 1844)

Plan objective (Phase D capstone): apply the complete appeal
mechanism to positive and negative witnesses. Positive: the Stage
1820 incorrect rejection is appealed on factual grounds, the trace is
disclosed, the record is corrected, an independent reviewer decides
within the bound, and the denial is reversed to an approval that is
factually correct. Negative witnesses: the justified denial is
upheld under the same mechanism, and the mechanism fails to be
meaningful when independence or timeliness is dropped. One common
path throughout: same farmer, herd, event, claim family, registry,
verifier and rulebook as Phase A.

Composition (exact): Stages 1837-1843 headline theorems
(`canonicalAppeal_challenges_incorrect_denial`,
`correction_resubmission_approves`, `canonical_valid_review`,
`reversal_changes_incorrect_denial`, `canonicalAppeal_timely`,
`canonical_disclosure`, `canonical_meaningful_appeal`,
`justified_denial_upheld`) over Stage 1820's foundation cases.

**Status: PARTIAL.** The complete Phase D mechanism is exhibited
end-to-end in-model. Authority separation (Phase E), feedback
(Phase F) and institutional viability (Phase G) remain open; no
claim that any real institution operates this mechanism.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged.
-/

namespace InstitutionalAccessControl

/-- Positive end-to-end witness: incorrect denial, factual appeal,
disclosure of reasons and evidence, correction to the faithful
record, independent and timely review, reversal to a factually
correct approval. Every leg is a previous stage's theorem. -/
theorem end_to_end_positive :
    ClaimTrue canonicalWorld herdClaim ∧
      canonicalAppeal.challenged.outcome = GateOutcome.denied ∧
      FactualAppeal canonicalAppeal ∧
      DisclosureSufficient recognitionGateSpec canonicalAppeal.challenged
        erroneousEvidence ∧
      FaithfulRecord canonicalWorld canonicalObservation
        (correctRecord erroneousRecord 12) ∧
      ValidReview recognitionGateSpec canonicalGovernance
        canonicalAppeal verifierInst ∧
      TimelyAppeal canonicalAppeal 20 30 ∧
      MeaningfulAppeal recognitionGateSpec canonicalGovernance
        canonicalAppeal erroneousEvidence
        (correctEvidence erroneousEvidence 12) verifierInst 20 30 ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved ∧
      FactualCorrect canonicalWorld correctedRedecision :=
  ⟨incorrect_rejection_record_error_case.1,
    canonicalAppeal_challenges_incorrect_denial.2.1,
    canonicalAppeal_challenges_incorrect_denial.1,
    canonical_disclosure.1,
    correction_recovers_faithful_record.2.1,
    canonical_valid_review,
    canonicalAppeal_timely,
    canonical_meaningful_appeal,
    reversal_changes_incorrect_denial.2.1,
    factualCorrect_canonical_evaluate⟩

/-- Negative witness 1: the justified denial under the same complete
mechanism is upheld. The mechanism distinguishes the incorrect
denial it reverses from the justified denial it leaves standing;
meaningful appeal is not universal approval. -/
theorem end_to_end_justified_upheld :
    MeaningfulAppeal recognitionGateSpec canonicalGovernance
        justifiedDenialAppeal canonicalEvidence canonicalEvidence
        verifierInst 20 30 ∧
      (applyOutcome justifiedDenialAppeal AppealOutcome.upheld
          (resubmit recognitionGateSpec overstatedClaim
            canonicalEvidence [] 20)).outcome = GateOutcome.denied ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved :=
  ⟨justified_denial_upheld.1, justified_denial_upheld.2.1,
    justified_denial_upheld.2.2.1,
    reversal_changes_incorrect_denial.2.1⟩

/-- Negative witness 2: procedural grounds route to remand. The same
challenged decision appealed on procedural grounds is well-formed
and meaningful-reviewable, and remand reopens it as pending at the
original gate rather than approving it: factual correction and
procedural remand are different remedies for different grounds. -/
theorem end_to_end_procedural_remand :
    ProceduralAppeal
        { canonicalAppeal with grounds := [AppealGround.procedural] } ∧
      AppealWellFormed recognitionGateSpec
        { canonicalAppeal with grounds := [AppealGround.procedural] } ∧
      (applyOutcome
          { canonicalAppeal with grounds := [AppealGround.procedural] }
          AppealOutcome.remanded correctedRedecision).outcome
        = GateOutcome.pending :=
  ⟨grounds_distinct.2.2.1, grounds_distinct.2.2.2.2, rfl⟩

/-- Headline (PARTIAL as a stage, proved in-model): Phase D complete
on the common path -- incorrect denial reversed, justified denial
upheld, procedural appeal remanded, all under meaningful-appeal
conditions. -/
theorem appeal_mechanism_PARTIAL :
    (canonicalAppeal.challenged.outcome = GateOutcome.denied ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved) ∧
    ((applyOutcome justifiedDenialAppeal AppealOutcome.upheld
          (resubmit recognitionGateSpec overstatedClaim
            canonicalEvidence [] 20)).outcome = GateOutcome.denied ∧
      ¬ ClaimTrue canonicalWorld overstatedClaim) ∧
    (applyOutcome
        { canonicalAppeal with grounds := [AppealGround.procedural] }
        AppealOutcome.remanded correctedRedecision).outcome
      = GateOutcome.pending :=
  ⟨⟨end_to_end_positive.2.1, end_to_end_positive.2.2.2.2.2.2.2.2.1⟩,
    ⟨end_to_end_justified_upheld.2.1, end_to_end_justified_upheld.2.2.1⟩,
    end_to_end_procedural_remand.2.2⟩

/-- Witness: the headline with independence and timeliness legs
explicit, so the capstone cannot be read as reversal alone. -/
theorem witness_1844 :
    MeaningfulAppeal recognitionGateSpec canonicalGovernance
        canonicalAppeal erroneousEvidence
        (correctEvidence erroneousEvidence 12) verifierInst 20 30 ∧
      IndependentOf canonicalGovernance verifierInst registry ∧
      TimelyAppeal canonicalAppeal 20 30 ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved :=
  ⟨canonical_meaningful_appeal, canonical_reviewer_independent,
    canonicalAppeal_timely, reversal_changes_incorrect_denial.2.1⟩

/-- NEGATIVE (dropped hypotheses: independence, then timeliness).
The complete mechanism with either leg dropped is not meaningful:
captured review and unbounded delay each break contestability while
the reversal arithmetic still computes. Capability to reverse on
paper is not effective contestability. -/
theorem mechanism_leg_drop_NEGATIVE :
    ¬ MeaningfulAppeal recognitionGateSpec capturedGovernance
        canonicalAppeal erroneousEvidence
        (correctEvidence erroneousEvidence 12) verifierInst 20 30 ∧
      ¬ MeaningfulAppeal recognitionGateSpec canonicalGovernance
          canonicalAppeal erroneousEvidence
          (correctEvidence erroneousEvidence 12) verifierInst 1012 30 ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved :=
  ⟨captured_review_not_meaningful_NEGATIVE.2.2,
    late_review_not_meaningful_NEGATIVE,
    reversal_changes_incorrect_denial.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.end_to_end_positive
#print axioms InstitutionalAccessControl.end_to_end_justified_upheld
#print axioms InstitutionalAccessControl.end_to_end_procedural_remand
#print axioms InstitutionalAccessControl.appeal_mechanism_PARTIAL
#print axioms InstitutionalAccessControl.witness_1844
#print axioms InstitutionalAccessControl.mechanism_leg_drop_NEGATIVE
