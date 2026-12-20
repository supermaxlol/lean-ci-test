/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import RuleVersionBoundVerification1908

/-!
# Gate decision from proof (Stage 1909, Wave IV)

Plan: derive a gate outcome from valid proof and policy
conditions. The outcome is the Stage 1818 five-outcome
`GateOutcome`, never a Boolean: approved, denied, conditional,
pending, referred for human review. A valid proof establishes
one condition; it does not by itself require approval. With a
valid proof the gate may still be conditional on a facility,
pending completed verification, or referred for human review.
An unlawful over-asking request (Stage 1907) is referred, not
denied against the applicant; a rule-version mismatch (Stage
1908) pends for re-proof under the applicable version; only an
invalid proof under a lawful, exact-version request is denied.

Overlap audit (exact): composes Stage 1907
`minimumDisclosureAccepted`, Stage 1908 `exactVersionCheck`,
Stage 1904 `privateEligibilityAccepted`, Stage 1822
`outcome_semantics_partition` / `witness_1822` over Stage 1818
`GateOutcome` / `evaluate`. 1818 evaluates claim and evidence;
it has no proof, request-lawfulness or version-binding inputs.
No second outcome type is invented. No superseded index draft
kept.

**Status: PARTIAL (conditional).** Policy conditions (facility,
verification completion, human-review trigger) are supplied
named inputs, not derived; legitimacy of the underlying rule
is Wave IX. Counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL unchanged.
-/

namespace PrivacyGate

open InstitutionalAccessControl PrivateEligibility

/-- Institutional policy conditions beyond the proof itself:
whether an authorising facility is in place, whether
verification is complete, and whether human review is
required. Supplied inputs, recorded as such. -/
structure PolicyConditions where
  facilityAvailable : Bool
  verificationComplete : Bool
  humanReviewRequired : Bool
  deriving DecidableEq, Repr

/-- Canonical policy state: facility in place, verification
complete, no human review triggered. -/
def canonicalPolicy : PolicyConditions :=
  ⟨true, true, false⟩

/-- The proof-validity leg for a credential in the canonical
gate context, computed by Stage 1904's relation. -/
def proofValidFor (cred : PrivateEligibility.Credential) : Bool :=
  privateEligibilityAccepted witnessIssuerEntry cred
    canonicalGateContext witnessSnapshot 10 witnessPossession
    witnessSigTag canonicalBound

/-- Derive the five-outcome gate decision. Unlawful request:
referred. Version mismatch: pending. Invalid proof: denied.
Human review required: referred. Verification incomplete:
pending. Facility outstanding: conditional. Otherwise:
approved. Valid proof alone reaches none of these by itself. -/
def gateDecisionFromProof (lawful exactVersion proofValid : Bool)
    (pol : PolicyConditions) : GateOutcome :=
  if lawful = false then GateOutcome.referred
  else if exactVersion = false then GateOutcome.pending
  else if proofValid = false then GateOutcome.denied
  else if pol.humanReviewRequired then GateOutcome.referred
  else if pol.verificationComplete = false then
    GateOutcome.pending
  else if pol.facilityAvailable = false then
    GateOutcome.conditional
  else GateOutcome.approved

/-- Canonical gate outcome: lawful minimum-disclosure request,
exact version, valid canonical proof, canonical policy. -/
def canonicalGateOutcome : GateOutcome :=
  gateDecisionFromProof
    (minimumDisclosureAccepted canonicalProofRequest)
    (exactVersionCheck recognitionGateSpec canonicalProofRequest
      canonicalGateContext)
    (proofValidFor witnessCred) canonicalPolicy

/-- Witness (Test A): the canonical path approves, and the
outcome sits in Stage 1822's semantic partition as granting
access, on the same gate that approves the canonical claim. -/
theorem witness_1909 :
    canonicalGateOutcome = GateOutcome.approved ∧
      GrantsAccess canonicalGateOutcome ∧
      GrantsAccess (evaluate recognitionGateSpec herdClaim
        canonicalEvidence [] 10).outcome ∧
      proofValidFor witnessCred = true :=
  ⟨by decide,
    (by decide : canonicalGateOutcome = GateOutcome.approved),
    witness_1822.1, by decide⟩

/-- All five outcomes exhibited from proof and policy legs:
approved, denied on invalid proof, conditional without a
facility, pending on incomplete verification, referred for
human review. No Boolean collapse. -/
theorem five_outcomes_from_proof :
    gateDecisionFromProof true true true canonicalPolicy
        = GateOutcome.approved ∧
      gateDecisionFromProof true true false canonicalPolicy
        = GateOutcome.denied ∧
      gateDecisionFromProof true true true
          { canonicalPolicy with facilityAvailable := false }
        = GateOutcome.conditional ∧
      gateDecisionFromProof true true true
          { canonicalPolicy with verificationComplete := false }
        = GateOutcome.pending ∧
      gateDecisionFromProof true true true
          { canonicalPolicy with humanReviewRequired := true }
        = GateOutcome.referred := by
  decide

/-- NEGATIVE (Test B, dropped hypothesis: policy conditions).
A valid proof does not require approval: the identical valid
canonical proof is conditional without a facility, pending
with verification incomplete, and referred under human review;
an over-asking request is referred rather than approved or
denied against the applicant; a version mismatch pends. -/
theorem valid_proof_not_must_approve_NEGATIVE :
    proofValidFor witnessCred = true ∧
      gateDecisionFromProof true true (proofValidFor witnessCred)
          { canonicalPolicy with facilityAvailable := false }
        = GateOutcome.conditional ∧
      gateDecisionFromProof true true (proofValidFor witnessCred)
          { canonicalPolicy with verificationComplete := false }
        = GateOutcome.pending ∧
      gateDecisionFromProof true true (proofValidFor witnessCred)
          { canonicalPolicy with humanReviewRequired := true }
        = GateOutcome.referred ∧
      gateDecisionFromProof
          (minimumDisclosureAccepted
            { canonicalProofRequest with
              requestedAttrs := [Attr.govId] })
          true (proofValidFor witnessCred) canonicalPolicy
        = GateOutcome.referred ∧
      gateDecisionFromProof true
          (exactVersionCheck recognitionGateSpec
            canonicalProofRequest witnessContext)
          (proofValidFor witnessCred) canonicalPolicy
        = GateOutcome.pending := by
  decide

/-- Privacy test: the decision determines no private value.
The age-35 credential's proof is valid and approves under the
same legs, with the identical verifier view and empty
disclosure as the age-20 canonical credential. -/
theorem gate_decision_privacy_not_determining :
    proofValidFor
        { witnessCred with
          attrs := [(Attr.age, 35), (Attr.income, 1),
            (Attr.govId, 111999), (Attr.address, 222555),
            (Attr.birthDate, 19900101)] } = true ∧
      eligibilityView witnessCred canonicalGateContext
          witnessSnapshot
        = eligibilityView
            { witnessCred with
              attrs := [(Attr.age, 35), (Attr.income, 1),
                (Attr.govId, 111999), (Attr.address, 222555),
                (Attr.birthDate, 19900101)] }
            canonicalGateContext witnessSnapshot ∧
      lookupAttr witnessCred.attrs Attr.age ≠ 35 := by
  decide

/-- Hollow audit (Test D): the outcome is computed leg by leg,
not supplied; an under-age credential's proof is invalid and
the same lawful exact-version request then denies, while each
policy flip moves the outcome to its own named state. -/
theorem gate_decision_not_supplied_hollow :
    canonicalGateOutcome = GateOutcome.approved ∧
      proofValidFor { witnessCred with attrs := [(Attr.age, 17)] }
        = false ∧
      gateDecisionFromProof true true
          (proofValidFor
            { witnessCred with attrs := [(Attr.age, 17)] })
          canonicalPolicy = GateOutcome.denied ∧
      ((GrantsAccess canonicalGateOutcome ∧
        ¬ FinalDenial canonicalGateOutcome) ∨
        (FinalDenial canonicalGateOutcome ∧
          ¬ GrantsAccess canonicalGateOutcome) ∨
        (AwaitsCondition canonicalGateOutcome ∧
          ¬ GrantsAccess canonicalGateOutcome ∧
          ¬ FinalDenial canonicalGateOutcome) ∨
        (AwaitsVerification canonicalGateOutcome ∧
          ¬ GrantsAccess canonicalGateOutcome ∧
          ¬ FinalDenial canonicalGateOutcome) ∨
        (ReferredElsewhere canonicalGateOutcome ∧
          ¬ GrantsAccess canonicalGateOutcome ∧
          ¬ FinalDenial canonicalGateOutcome)) :=
  ⟨by decide, by decide, by decide,
    outcome_semantics_partition canonicalGateOutcome⟩

/-- Headline, PARTIAL conditional: a five-outcome gate decision
derived from request lawfulness, exact rule version, proof
validity and named policy conditions, with valid proof shown
not to compel approval. -/
theorem gateDecisionFromProof1909_canonical_check_PARTIAL :
    canonicalGateOutcome = GateOutcome.approved ∧
      gateDecisionFromProof true true true
          { canonicalPolicy with facilityAvailable := false }
        = GateOutcome.conditional ∧
      gateDecisionFromProof true true false canonicalPolicy
        = GateOutcome.denied ∧
      proofValidFor witnessCred = true :=
  ⟨witness_1909.1, five_outcomes_from_proof.2.2.1,
    five_outcomes_from_proof.2.1, witness_1909.2.2.2⟩

#print axioms PrivacyGate.gateDecisionFromProof1909_canonical_check_PARTIAL
#print axioms PrivacyGate.valid_proof_not_must_approve_NEGATIVE
#print axioms PrivacyGate.witness_1909

end PrivacyGate
