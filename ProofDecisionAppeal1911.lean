/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ReasonedDecisionReceipt1910
import EndToEndAppealWitness1844

/-!
# Proof decision appeal (Stage 1911, Wave IV)

Plan: enable correction, challenge and independent review of a
proof-gate decision. An appeal names the Stage 1910 receipt it
challenges, its grounds (Stage 1837 `AppealGround`: factual,
procedural, rule-application), a reviewer institution and a
filing time. It is valid only with grounds stated, filing not
before the decision, and a reviewer independent of the deciding
institution under the governance structure (Stage 1839
`IndependentOf`): nominal separation under captured governance
is not independence, and self-review is never valid.
Correction is a real remedy: a denial caused by an erroneous
recorded attribute reverses to approval on the corrected
credential through the same Stage 1909 decision, as the Stage
1838/1840 correction-and-reversal path does for evidence.

Overlap audit (exact): composes Stage 1910
`canonicalReceipt`, Stage 1909 `gateDecisionFromProof` /
`proofValidFor`, Stage 1839 `canonical_valid_review` /
`nominal_not_independent_NEGATIVE` / `self_review_NEGATIVE`,
Stage 1840 `reversal_changes_incorrect_denial`, Stage 1844
`end_to_end_positive`. Phase D appeals challenge evidence
decisions; none challenges a proof receipt or re-runs a proof
decision on a corrected credential. This stage joins them.
No superseded index draft kept.

**Status: PARTIAL (conditional).** Timeliness windows, reviewer
capacity and remedy enforcement are supplied or OPEN; appeal
against the rule itself is Wave IX. Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyGate

open InstitutionalAccessControl PrivateEligibility

/-- An appeal against a proof-gate decision: the challenged
receipt, stated grounds, reviewer institution, filing time. -/
structure ProofDecisionAppeal where
  receipt : DecisionReceipt
  grounds : List AppealGround
  reviewer : Institution
  filedAt : Nat
  deriving DecidableEq, Repr

/-- Canonical appeal: factual grounds against the canonical
receipt, reviewed by the verifier institution, filed at 12
against a decision at 10 with appeal deadline 40. -/
def canonicalProofAppeal : ProofDecisionAppeal where
  receipt := canonicalReceipt
  grounds := [AppealGround.factual]
  reviewer := verifierInst
  filedAt := 12

/-- A proof appeal is valid when grounds are stated, filing is
not before the decision and within the receipt's appeal
deadline, and the reviewer is independent of the deciding
institution under the governance structure. -/
def ProofAppealValid (gov : Governance) (spec : GateSpec)
    (a : ProofDecisionAppeal) : Prop :=
  a.grounds ≠ [] ∧ a.receipt.decidedAt ≤ a.filedAt ∧
    a.filedAt ≤ a.receipt.appealDeadline ∧
    IndependentOf gov a.reviewer spec.institution

/-- Witness (Test A): the canonical proof appeal is valid under
canonical governance, and the same reviewer holds a valid
independent review of the canonical evidence appeal
(Stage 1839), so one independent reviewer serves both paths. -/
theorem witness_1911 :
    ProofAppealValid canonicalGovernance recognitionGateSpec
        canonicalProofAppeal ∧
      ValidReview recognitionGateSpec canonicalGovernance
        canonicalAppeal verifierInst ∧
      canonicalProofAppeal.reviewer ≠ registry :=
  ⟨⟨by decide, by decide, by decide,
      canonical_reviewer_independent⟩,
    canonical_valid_review, by decide⟩

/-- Correction reverses: an erroneous recorded age of 17 makes
the proof invalid and the lawful exact-version gate denies;
the corrected credential's proof is valid and the same gate
approves. The evidence path reverses identically
(Stages 1840/1844): correction is a remedy, not a rehearing
of the same error. -/
theorem correction_reverses_proof_decision :
    proofValidFor { witnessCred with attrs := [(Attr.age, 17)] }
        = false ∧
      gateDecisionFromProof true true
          (proofValidFor
            { witnessCred with attrs := [(Attr.age, 17)] })
          canonicalPolicy = GateOutcome.denied ∧
      proofValidFor witnessCred = true ∧
      canonicalGateOutcome = GateOutcome.approved ∧
      (applyOutcome canonicalAppeal AppealOutcome.reversed
        correctedRedecision).outcome = GateOutcome.approved ∧
      ClaimTrue canonicalWorld herdClaim :=
  ⟨by decide, by decide, by decide, by decide,
    reversal_changes_incorrect_denial.2.1,
    end_to_end_positive.1⟩

/-- NEGATIVE (Test B, dropped hypotheses: independence, grounds,
timeliness). Self-review by the deciding registry is invalid;
under captured governance the nominally separate verifier is
not independent (Stage 1839), so the same appeal fails; an
appeal with no grounds or filed after the deadline fails. -/
theorem appeal_independence_drop_NEGATIVE :
    ¬ ProofAppealValid canonicalGovernance recognitionGateSpec
        { canonicalProofAppeal with reviewer := registry } ∧
      ¬ ProofAppealValid capturedGovernance recognitionGateSpec
          canonicalProofAppeal ∧
      NominallySeparated verifierInst registry ∧
      ¬ ProofAppealValid canonicalGovernance recognitionGateSpec
          { canonicalProofAppeal with grounds := [] } ∧
      ¬ ProofAppealValid canonicalGovernance recognitionGateSpec
          { canonicalProofAppeal with filedAt := 41 } := by
  refine ⟨?_, ?_, nominal_not_independent_NEGATIVE.1, ?_, ?_⟩
  · intro h
    exact self_review_NEGATIVE canonicalGovernance h.2.2.2
  · intro h
    exact nominal_not_independent_NEGATIVE.2.1 h.2.2.2
  · intro h
    exact h.1 rfl
  · intro h
    exact absurd h.2.2.1 (by decide)

/-- Privacy test: appeal exposes no private value. The
challenged receipt discloses nothing, and the corrected
credential behind the reversal is accepted with the identical
verifier view as an age-35 credential. -/
theorem appeal_privacy_not_determining :
    canonicalProofAppeal.receipt.disclosed = [] ∧
      eligibilityView witnessCred canonicalGateContext
          witnessSnapshot
        = eligibilityView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.govId, 111999),
                (Attr.address, 222555),
                (Attr.birthDate, 19900101)] }
            canonicalGateContext witnessSnapshot ∧
      lookupAttr witnessCred.attrs Attr.age ≠ 35 := by
  decide

/-- Hollow audit (Test D): validity is computed from grounds,
timing and independence, not supplied; changing only the
reviewer to the decider, or only the filing time past the
deadline, flips the same appeal from valid to invalid. -/
theorem appeal_not_supplied_hollow :
    ProofAppealValid canonicalGovernance recognitionGateSpec
        canonicalProofAppeal ∧
      ¬ ProofAppealValid canonicalGovernance recognitionGateSpec
          { canonicalProofAppeal with reviewer := registry } ∧
      ¬ ProofAppealValid canonicalGovernance recognitionGateSpec
          { canonicalProofAppeal with filedAt := 41 } :=
  ⟨witness_1911.1, appeal_independence_drop_NEGATIVE.1,
    appeal_independence_drop_NEGATIVE.2.2.2.2⟩

/-- Headline, PARTIAL conditional: correction, challenge and
independent review for proof-gate decisions, with reversal on
a corrected credential and independence that captured
governance and self-review both fail. -/
theorem proofDecisionAppeal1911_canonical_check_PARTIAL :
    ProofAppealValid canonicalGovernance recognitionGateSpec
        canonicalProofAppeal ∧
      gateDecisionFromProof true true
          (proofValidFor
            { witnessCred with attrs := [(Attr.age, 17)] })
          canonicalPolicy = GateOutcome.denied ∧
      canonicalGateOutcome = GateOutcome.approved ∧
      ¬ ProofAppealValid capturedGovernance recognitionGateSpec
          canonicalProofAppeal :=
  ⟨witness_1911.1, correction_reverses_proof_decision.2.1,
    correction_reverses_proof_decision.2.2.2.1,
    appeal_independence_drop_NEGATIVE.2.1⟩

#print axioms PrivacyGate.proofDecisionAppeal1911_canonical_check_PARTIAL
#print axioms PrivacyGate.appeal_independence_drop_NEGATIVE
#print axioms PrivacyGate.witness_1911

end PrivacyGate
