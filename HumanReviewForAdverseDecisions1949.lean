/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AntiCoerciveDisclosure1948

/-!
# Human review for adverse decisions (Stage 1949, Wave IX)

Plan: provide review mechanisms for high-impact or contested
decisions. Denied and referred outcomes are adverse or
contested and require a human review route; approval does
not. The review route is the Stage 1911 proof appeal under
an independent reviewer (Stage 1839), and correction through
it reverses an erroneous denial. A valid proof of a bad rule
(plan failure mode 4) is exactly why this route must exist
independently of proof validity.

Overlap audit (exact): composes Stage 1911
`ProofAppealValid` / `canonicalProofAppeal` /
`correction_reverses_proof_decision` /
`appeal_independence_drop_NEGATIVE`, Stage 1818
`GateOutcome`, Stage 1948 coercive-demand referral. 1911
defines the appeal; which outcomes trigger mandatory review
is new.

**Status: PARTIAL (conditional).** Review trigger and route
are proved in-model; reviewer competence, timelines in
practice and rule-legitimacy judgment are OPEN. Counts
0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyConstitution

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- Human review is required for adverse or contested
outcomes: denial and referral. Approval, conditional and
pending outcomes carry their own stated next step. -/
def humanReviewRequired (outcome : GateOutcome) : Bool :=
  decide (outcome = GateOutcome.denied ∨
    outcome = GateOutcome.referred)

/-- Witness (Test A): denial and referral require review,
approval does not, and the canonical appeal route is valid
under canonical governance with an independent reviewer. -/
theorem witness_1949 :
    humanReviewRequired GateOutcome.denied = true ∧
      humanReviewRequired GateOutcome.referred = true ∧
      humanReviewRequired GateOutcome.approved = false ∧
      ProofAppealValid canonicalGovernance recognitionGateSpec
        canonicalProofAppeal :=
  ⟨by decide, by decide, by decide, witness_1911.1⟩

/-- NEGATIVE (Test B, dropped hypotheses: independence,
grounds). Self-review by the deciding registry is not a
valid review route, captured governance defeats the nominally
separate reviewer, and an appeal with no grounds fails:
the review mechanism cannot be satisfied nominally. -/
theorem nominal_review_NEGATIVE :
    ¬ ProofAppealValid canonicalGovernance recognitionGateSpec
        { canonicalProofAppeal with reviewer := registry } ∧
      ¬ ProofAppealValid capturedGovernance recognitionGateSpec
        canonicalProofAppeal ∧
      ¬ ProofAppealValid canonicalGovernance recognitionGateSpec
        { canonicalProofAppeal with grounds := [] } :=
  ⟨appeal_independence_drop_NEGATIVE.1,
    appeal_independence_drop_NEGATIVE.2.1,
    appeal_independence_drop_NEGATIVE.2.2.2.1⟩

/-- Correction through review reverses the adverse outcome:
the erroneous age-17 record denies and requires review; the
corrected credential approves on the same gate (Stage 1911). -/
theorem review_correction_reverses :
    gateDecisionFromProof true true
        (proofValidFor { witnessCred with attrs := [(Attr.age, 17)] })
        canonicalPolicy = GateOutcome.denied ∧
      humanReviewRequired GateOutcome.denied = true ∧
      canonicalGateOutcome = GateOutcome.approved :=
  ⟨correction_reverses_proof_decision.2.1, by decide,
    correction_reverses_proof_decision.2.2.2.1⟩

/-- Privacy test: the challenged receipt discloses nothing,
so review does not become a disclosure channel. -/
theorem human_review_privacy :
    canonicalProofAppeal.receipt.disclosed = [] ∧
      coerciveDemand canonicalProofRequest = false := by
  refine ⟨by decide, witness_1948.1⟩

/-- Hollow audit (Test D): the review trigger is computed
from the outcome; flipping only the outcome flips the
requirement. -/
theorem human_review_not_supplied_hollow :
    humanReviewRequired GateOutcome.denied = true ∧
      humanReviewRequired GateOutcome.conditional = false ∧
      humanReviewRequired GateOutcome.pending = false := by
  decide

/-- Headline, PARTIAL conditional: adverse and contested
outcomes require human review, the independent appeal route
satisfies it on the canonical path, nominal review fails,
and correction through review reverses an erroneous denial. -/
theorem humanReviewForAdverseDecisions1949_canonical_check_PARTIAL :
    humanReviewRequired GateOutcome.denied = true ∧
      humanReviewRequired GateOutcome.referred = true ∧
      ProofAppealValid canonicalGovernance recognitionGateSpec
        canonicalProofAppeal ∧
      ¬ ProofAppealValid capturedGovernance recognitionGateSpec
        canonicalProofAppeal ∧
      canonicalGateOutcome = GateOutcome.approved :=
  ⟨witness_1949.1, witness_1949.2.1, witness_1949.2.2.2,
    nominal_review_NEGATIVE.2.1, review_correction_reverses.2.2⟩

#print axioms PrivacyConstitution.humanReviewForAdverseDecisions1949_canonical_check_PARTIAL
#print axioms PrivacyConstitution.nominal_review_NEGATIVE
#print axioms PrivacyConstitution.witness_1949

end PrivacyConstitution
