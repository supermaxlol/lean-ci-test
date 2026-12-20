/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GateDecisionFromProof1909
import DecisionTraceDisclosure1842

/-!
# Reasoned decision receipt (Stage 1910, Wave IV)

Plan: record outcome, reasons, relevant proof references and
rule version. The receipt is the claimant-facing record of a
Stage 1909 decision: gate, institution, five-outcome result,
named reasons, a proof reference (the Stage 1902 context tag,
not the private witness), the exact rule version, the declared
purpose, what was actually disclosed, decision time and appeal
deadline. It has no field for exact age, birth date, government
id or address, so a well-formed receipt cannot leak them; the
canonical receipt discloses nothing. Reasons are derived from
the decision legs, so an outcome without reasons is not a
receipt the system can issue.

Overlap audit (exact): composes Stage 1909
`canonicalGateOutcome`, Stage 1902 `contextTag`, Stage 1898
`disclose`, Stage 1842 `evaluate_disclosure_sufficient` /
`DisclosureSufficient` over Stage 1818 `GateDecision` trace.
1842 discloses an evidence decision's trace; it carries no
proof reference, purpose or disclosed-attribute record. This
receipt is the proof-gate analogue, joined to 1842 on the same
gate. No superseded index draft kept.

**Status: PARTIAL (conditional).** Receipt integrity against
tampering, delivery to the claimant and retention limits are
OPEN (Wave V/IX). Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyGate

open InstitutionalAccessControl PrivateEligibility

/-- Named reasons for a proof-gate decision, one per Stage 1909
branch. Distinct from Stage 1818 evidence `Reason`: these name
proof, request and policy legs. -/
inductive ProofDecisionReason where
  | predicateSatisfied
  | predicateNotSatisfied
  | conditionOutstanding
  | verificationOutstanding
  | humanReview
  | unlawfulRequest
  | ruleVersionMismatch
  deriving DecidableEq, Repr

/-- Reasons recorded for each outcome. Every outcome carries at
least one named reason; there is no reasonless decision. -/
def reasonsForOutcome : GateOutcome → List ProofDecisionReason
  | GateOutcome.approved => [ProofDecisionReason.predicateSatisfied]
  | GateOutcome.denied =>
      [ProofDecisionReason.predicateNotSatisfied]
  | GateOutcome.conditional =>
      [ProofDecisionReason.conditionOutstanding]
  | GateOutcome.pending =>
      [ProofDecisionReason.verificationOutstanding]
  | GateOutcome.referred => [ProofDecisionReason.humanReview]

/-- The claimant-facing decision receipt. `proofRef` is the
context tag of the presentation, `disclosed` is exactly what
was disclosed, and no field can carry a private attribute
value beyond that list. -/
structure DecisionReceipt where
  gate : GateId
  institution : Institution
  outcome : GateOutcome
  reasons : List ProofDecisionReason
  proofRef : Nat
  ruleVersion : Nat
  purpose : Purpose
  disclosed : List (Attr × Nat)
  decidedAt : Nat
  appealDeadline : Nat
  deriving DecidableEq, Repr

/-- Issue a receipt for a request, context and outcome: reasons
derived from the outcome, proof reference from the context
tag, appeal deadline thirty periods after decision, matching
the Stage 1818 appeal-route discipline. -/
def makeReceipt (req : ProofRequest) (ctx : PrivateEligibility.ProofContext)
    (outcome : GateOutcome) (disclosed : List (Attr × Nat))
    (decidedAt : Nat) : DecisionReceipt where
  gate := req.gate
  institution := req.institution
  outcome := outcome
  reasons := reasonsForOutcome outcome
  proofRef := contextTag ctx
  ruleVersion := req.ruleVersion
  purpose := req.purpose
  disclosed := disclosed
  decidedAt := decidedAt
  appealDeadline := decidedAt + 30

/-- Canonical receipt: approved under rule version 1 for
ownership recognition, disclosing nothing, decided at 10. -/
def canonicalReceipt : DecisionReceipt :=
  makeReceipt canonicalProofRequest canonicalGateContext
    canonicalGateOutcome
    (disclose canonicalProofRequest.requestedAttrs
      witnessCred.attrs) 10

/-- A receipt is well-formed against its gate and request when
reasons are stated, gate and exact rule version match, every
disclosed attribute was actually requested, and the appeal
deadline is thirty periods after decision. -/
def ReceiptWellFormed (spec : GateSpec) (req : ProofRequest)
    (r : DecisionReceipt) : Prop :=
  r.reasons ≠ [] ∧ r.gate = req.gate ∧
    r.ruleVersion = spec.rulebook.version.version ∧
    (∀ p ∈ r.disclosed, p.1 ∈ req.requestedAttrs) ∧
    r.appealDeadline = r.decidedAt + 30

/-- Witness (Test A): the canonical receipt is well-formed,
records approval with the predicate-satisfied reason, exact
rule version 1, empty disclosure and appeal deadline 40; and
the same gate's evidence decision discloses sufficiently
(Stage 1842), so proof receipt and decision trace agree. -/
theorem witness_1910 :
    ReceiptWellFormed recognitionGateSpec canonicalProofRequest
        canonicalReceipt ∧
      canonicalReceipt.outcome = GateOutcome.approved ∧
      canonicalReceipt.reasons
        = [ProofDecisionReason.predicateSatisfied] ∧
      canonicalReceipt.ruleVersion = 1 ∧
      canonicalReceipt.disclosed = [] ∧
      canonicalReceipt.appealDeadline = 40 ∧
      DisclosureSufficient recognitionGateSpec
        (evaluate recognitionGateSpec herdClaim canonicalEvidence
          [] 10) canonicalEvidence :=
  ⟨⟨by decide, rfl, rfl, by decide, rfl⟩, by decide, by decide,
    rfl, by decide, rfl,
    evaluate_disclosure_sufficient recognitionGateSpec herdClaim
      canonicalEvidence [] 10⟩

/-- NEGATIVE (Test B, dropped hypotheses: reasons, exact
version, requested-only disclosure). A receipt stripped of
reasons, citing the wrong rule version, or disclosing an
attribute never requested is not well-formed in each case. -/
theorem receipt_stripped_NEGATIVE :
    ¬ ReceiptWellFormed recognitionGateSpec canonicalProofRequest
        { canonicalReceipt with reasons := [] } ∧
      ¬ ReceiptWellFormed recognitionGateSpec
          canonicalProofRequest
          { canonicalReceipt with ruleVersion := 3 } ∧
      ¬ ReceiptWellFormed recognitionGateSpec
          canonicalProofRequest
          { canonicalReceipt with
            disclosed := [(Attr.govId, 999111)] } := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact h.1 rfl
  · intro h
    exact absurd h.2.2.1 (by decide)
  · intro h
    exact absurd (h.2.2.2.1 (Attr.govId, 999111) (by decide))
      (by decide)

/-- Privacy test: the receipt determines no private value. It
discloses nothing, its proof reference is the context tag, and
the age-35 credential produces the identical verifier view
behind the same receipt shape. -/
theorem receipt_privacy_not_determining :
    canonicalReceipt.disclosed = [] ∧
      canonicalReceipt.proofRef
        = contextTag canonicalGateContext ∧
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

/-- Hollow audit (Test D): reasons are derived from the
outcome, not supplied; issuing the same receipt for a denial
or a referral changes the recorded reasons to that branch's. -/
theorem receipt_not_supplied_hollow :
    (makeReceipt canonicalProofRequest canonicalGateContext
        GateOutcome.denied [] 10).reasons
      = [ProofDecisionReason.predicateNotSatisfied] ∧
      (makeReceipt canonicalProofRequest canonicalGateContext
          GateOutcome.referred [] 10).reasons
        = [ProofDecisionReason.humanReview] ∧
      canonicalReceipt.reasons
        ≠ (makeReceipt canonicalProofRequest canonicalGateContext
            GateOutcome.denied [] 10).reasons := by
  decide

/-- Headline, PARTIAL conditional: a reasoned receipt recording
outcome, derived reasons, proof reference, exact rule version,
purpose, actual disclosure and appeal deadline, well-formed
only with reasons stated and nothing unrequested disclosed. -/
theorem reasonedDecisionReceipt1910_canonical_check_PARTIAL :
    ReceiptWellFormed recognitionGateSpec canonicalProofRequest
        canonicalReceipt ∧
      canonicalReceipt.outcome = GateOutcome.approved ∧
      canonicalReceipt.disclosed = [] ∧
      ¬ ReceiptWellFormed recognitionGateSpec
          canonicalProofRequest
          { canonicalReceipt with reasons := [] } :=
  ⟨witness_1910.1, witness_1910.2.1, witness_1910.2.2.2.2.1,
    receipt_stripped_NEGATIVE.1⟩

#print axioms PrivacyGate.reasonedDecisionReceipt1910_canonical_check_PARTIAL
#print axioms PrivacyGate.receipt_stripped_NEGATIVE
#print axioms PrivacyGate.witness_1910

end PrivacyGate
