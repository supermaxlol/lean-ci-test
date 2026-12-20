/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import NoUniversalPersonalProfile1947

/-!
# Anti-coercive disclosure (Stage 1948, Wave IX)

Plan: model excessive or unrelated proof demands and their
challengeability. A demand is coercive when it exceeds
minimum disclosure or targets a never-requestable identity
attribute. The remedy in-model is referral, not denial: the
applicant is not punished for the institution's over-asking,
and the demand itself becomes the object of challenge
(Stage 1911 appeal route). This is the plan's failure mode 2,
unauthorised institutional demands, with its remedy stated.

Overlap audit (exact): composes Stage 1907
`minimumDisclosureAccepted` / `unnecessary_disclosure_NEGATIVE`,
Stage 1905 `neverRequestable`, Stage 1909
`gateDecisionFromProof`, Stage 1912
`gate_capstone_leg_drop_NEGATIVE`. 1907 rejects the request;
the coercion classification and referral remedy are new.

**Status: PARTIAL (conditional).** Coercive demands are
classified and referred in-model; real sanctions, burden of
proof and remedy enforcement are OPEN. Counts 0/2/10
unchanged. Merged to main; not a tagged release.
-/

namespace PrivacyConstitution

open InstitutionalAccessControl PrivateEligibility PrivacyGate

/-- A demand is coercive when it fails minimum disclosure or
its predicate targets a never-requestable identity attribute. -/
def coerciveDemand (req : ProofRequest) : Bool :=
  !minimumDisclosureAccepted req ||
    decide (req.predicate.attr ∈ neverRequestable)

/-- Witness (Test A): the canonical default demand is not
coercive, processes for its declared purpose, and the gate
approves on the private proof alone. -/
theorem witness_1948 :
    coerciveDemand canonicalProofRequest = false ∧
      processingAllowed canonicalProofRequest
        Purpose.ownershipRecognition = true ∧
      canonicalGateOutcome = GateOutcome.approved := by
  refine ⟨by decide, witness_1946.1, witness_1945.2.2.2⟩

/-- NEGATIVE (Test B, dropped hypothesis: minimum
disclosure). Demanding the government id, the exact age or
the exact income is coercive in each case although the
predicate proof decides the condition without any of them;
and the gate refers the over-asking request instead of
denying the applicant (Stage 1912 leg). -/
theorem coercive_demand_NEGATIVE :
    coerciveDemand
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } = true ∧
      coerciveDemand
        { canonicalProofRequest with
          requestedAttrs := [Attr.age] } = true ∧
      coerciveDemand
        { canonicalProofRequest with
          requestedAttrs := [Attr.income] } = true ∧
      gateDecisionFromProof
          (minimumDisclosureAccepted
            { canonicalProofRequest with
              requestedAttrs := [Attr.govId] })
          true (proofValidFor witnessCred) canonicalPolicy
        = GateOutcome.referred :=
  ⟨by decide, by decide, by decide,
    gate_capstone_leg_drop_NEGATIVE.2.1⟩

/-- Challengeability: a coercive demand is exactly a demand
whose defaulted form is non-coercive when lawfully shaped,
so the challenge has a concrete lawful alternative to point
to. -/
theorem coercive_demand_challengeable :
    coerciveDemand
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } = true ∧
      coerciveDemand
        (defaulted { canonicalProofRequest with
          requestedAttrs := [Attr.govId] }) = false := by
  decide

/-- Privacy test: refusing the coercive demand exposes
nothing; the receipt on the lawful path discloses nothing. -/
theorem anti_coercive_privacy :
    canonicalReceipt.disclosed = [] ∧
      coerciveDemand (defaulted canonicalProofRequest) = false := by
  decide

/-- Hollow audit (Test D): coercion classification is
computed from the demand; adding one exact disclosure flips
the canonical demand from lawful to coercive. -/
theorem anti_coercive_not_supplied_hollow :
    coerciveDemand canonicalProofRequest = false ∧
      coerciveDemand
        { canonicalProofRequest with
          requestedAttrs := [Attr.age] } = true := by
  decide

/-- Headline, PARTIAL conditional: excessive demands are
classified coercive, referred rather than denied, and
challengeable against their lawful defaulted form, while the
canonical demand is not coercive. -/
theorem antiCoerciveDisclosure1948_canonical_check_PARTIAL :
    coerciveDemand canonicalProofRequest = false ∧
      coerciveDemand
        { canonicalProofRequest with
          requestedAttrs := [Attr.govId] } = true ∧
      gateDecisionFromProof
          (minimumDisclosureAccepted
            { canonicalProofRequest with
              requestedAttrs := [Attr.govId] })
          true (proofValidFor witnessCred) canonicalPolicy
        = GateOutcome.referred ∧
      coerciveDemand
        (defaulted { canonicalProofRequest with
          requestedAttrs := [Attr.govId] }) = false :=
  ⟨witness_1948.1, coercive_demand_NEGATIVE.1,
    coercive_demand_NEGATIVE.2.2.2,
    coercive_demand_challengeable.2⟩

#print axioms PrivacyConstitution.antiCoerciveDisclosure1948_canonical_check_PARTIAL
#print axioms PrivacyConstitution.coercive_demand_NEGATIVE
#print axioms PrivacyConstitution.witness_1948

end PrivacyConstitution
