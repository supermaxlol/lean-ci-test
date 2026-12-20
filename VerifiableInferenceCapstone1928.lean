/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import VerifiableInferenceProtocol1927

/-!
# Verifiable inference capstone (Stage 1928, Wave VI) -- Theorem C

Plan: complete an end-to-end model execution proof. Theorem C
(verifiable AI execution): for a specified model, committed input
and exact execution semantics, an accepted proof establishes that
the output corresponds to the specified computation, within the
stated assumptions. The foundational invariant is formalised in the
same theorem: execution is not truth. The canonical model executes
correctly and its proof is accepted, yet its output differs from
the externally supplied correct answer, so acceptance does not
imply factual truth, reliable sources or sound reasoning. Model
substitution, input replay, semantics change and output tampering
are each rejected. The Stage 1895 composition/domain-separation
and Stage 1896 assumption-registry legs are composed into the
capstone below (`inference_registry_separation_bridge1928`):
hiding and zero-knowledge assumptions are registered with named
statuses and a total registered error, not merely named OPEN, and
the registry does not discharge them. Concrete ZK proof system,
hiding commitments, succinctness, prover/verifier cost,
transformer-scale arithmetic and evidence grounding (Wave VII)
remain OPEN.

**Status: PARTIAL.** Counts 0 closed-conditional / 2
NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace VerifiableAI

open InstitutionalAccessControl

/-- Externally supplied correct answer for the canonical request.
Truth is an external leg; no execution proof establishes it. -/
def correctAnswer1928 : Nat := 6

/-- Headline (PARTIAL as a stage) -- Theorem C in-model plus the
execution-is-not-truth invariant: (1) any accepted proof has output
equal to execution of the witnessed committed model and input under
the witnessed semantics, with statement commitment legs holding;
(2) the canonical proof is accepted with output 5 while the correct
answer is 6, so accepted execution does not imply truth;
(3) substitution, replay, semantics change and tampering reject. -/
theorem verifiableInferenceCapstone1928_PARTIAL :
    (∀ (x : InferenceStatement) (p : InferenceProof),
      verifyInference x p = true →
      p.output = execute p.manifest p.request p.semantics ∧
      verifyManifestOpening x.modelCommitment p.manifest 0 = true ∧
      verifyRequestOpening x.inputCommitment p.request 0 = true ∧
      semanticsCode p.semantics = x.semanticsCode ∧
      outputCommitmentOf p.output = x.outputCommitment) ∧
    (verifyInference canonicalStatement1925
        (proveInference canonicalWitness1925) = true ∧
     canonicalWitness1925.output ≠ correctAnswer1928) ∧
    verifyInference canonicalStatement1925
        (proveInference
          { canonicalWitness1925 with manifest := substitutedManifest }) =
      false ∧
    verifyInference canonicalStatement1925
        (proveInference
          { canonicalWitness1925 with
            request := { canonicalRequest with nonce := 78 } }) = false ∧
    verifyInference canonicalStatement1925
        (proveInference
          { canonicalWitness1925 with
            semantics :=
              { scale := 10, rounding := Rounding.nearest } }) = false ∧
    verifyTranscriptOpening (transcriptCommitment canonicalTranscript)
        { canonicalTranscript with tokens := [6] } = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  intro x p h
  have hrel := verifiableInferenceProtocol1927_PARTIAL.2 x p h
  exact ⟨hrel.2.2.2.1, hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.2⟩

/-- Witness (Test A): the full canonical path -- manifest, identity,
request, semantics, relation, transcript, protocol -- on one model,
one input, one semantics, one output. -/
theorem witness_1928 :
    canonicalIdentity = { family := 10, version := 1 } ∧
    execute canonicalManifest canonicalRequest canonicalSemantics = 5 ∧
    canonicalTranscript.tokens = [5] ∧
    verifyInference canonicalStatement1925
        (proveInference canonicalWitness1925) = true := by
  decide

/-- NEGATIVE (Test B, truth leg): the general claim "accepted proof
implies true output" is false in this very model -- the canonical
accepted output is not the correct answer. A valid proof of a
misleading AI answer (plan failure mode 5) is exactly this case. -/
theorem execution_not_truth_NEGATIVE :
    ¬ (∀ (x : InferenceStatement) (p : InferenceProof),
        verifyInference x p = true → p.output = correctAnswer1928) := by
  intro h
  have hacc : verifyInference canonicalStatement1925
      (proveInference canonicalWitness1925) = true := by decide
  have htrue := h canonicalStatement1925
    (proveInference canonicalWitness1925) hacc
  have hfalse : ¬ (proveInference canonicalWitness1925).output =
      correctAnswer1928 := by decide
  exact hfalse htrue

/-- Hollow audit (Test D): the capstone conclusion flips when any
leg flips (output, model, semantics); it is not a supplied verdict,
and the truth counterexample uses the same accepted proof. -/
theorem capstone_not_supplied_hollow :
    verifyInference canonicalStatement1925
        (proveInference canonicalWitness1925) ≠
      verifyInference canonicalStatement1925
        (proveInference { canonicalWitness1925 with output := 6 }) ∧
    canonicalWitness1925.output = 5 ∧ correctAnswer1928 = 6 := by
  decide

/-- Bridge legs for the capstone (PARTIAL as a stage): Stage 1895
composition/domain separation and the Stage 1896 assumption
registry, composed with Theorem C on one tuple. The canonical
registry is structurally valid with total registered error `1/50`
and discharges nothing (every entry assumed or open); the combined
conditional error arithmetic of Stage 1896 applies to the
witness-revealing system under the registry's identifiers, giving
the honest-minus-adversarial acceptance gap; a proof tagged with
the canonical Stage 1895 context verifies there and is rejected
under a lending-purpose context; and the Stage 1895 union bound
bounds the composed acceptance event of the canonical inference
check by the sum of its legs' errors. Registered is not
discharged: hiding and zero-knowledge remain conditional on
assumptions whose statuses this theorem exhibits. -/
theorem inference_registry_separation_bridge1928 :
    ValidRegistry canonicalRegistry ∧
      totalRegisteredError canonicalRegistry = 1 / 50 ∧
      ¬ RegistryDischarged canonicalRegistry ∧
      1 - (0 + 0) ≤
        probEvent witnessRevealingSystem.coins
            (fun c => witnessRevealingSystem.verify canonicalStatement
              (witnessRevealingSystem.prove canonicalStatement
                canonicalWitness c)) -
          probEvent witnessRevealingSystem.coins
            (fun c => witnessRevealingSystem.verify
              healthPurposeStatement
              ((⟨fun _ _ => canonicalWitness, 0⟩ :
                SoundnessAdversary PrivateWitness Unit).produce
                  healthPurposeStatement c)) ∧
      verifyInContext witnessRevealingSystem canonicalContext
          canonicalStatement
          ⟨canonicalContext, canonicalWitness⟩ = true ∧
      verifyInContext witnessRevealingSystem
          { canonicalContext with purpose := Purpose.lending }
          canonicalStatement
          ⟨canonicalContext, canonicalWitness⟩ = false ∧
      probEvent [()]
          (fun _ => checkInference canonicalStatement1925
              canonicalWitness1925 || false) ≤ 1 + 0 ∧
      verifyInference canonicalStatement1925
          (proveInference canonicalWitness1925) = true := by
  have hsound : Soundness witnessRevealingSystem 1000000
      (canonicalRegistry.map CryptoAssumption.id) (fun _ => True) 0 :=
    fun _ adv hadv x hinvalid =>
      witnessRevealing_sound (by simp [AssumptionsHold]) adv hadv x
        hinvalid
  refine ⟨cryptographicAssumptionRegistry1896_PARTIAL.1,
    cryptographicAssumptionRegistry1896_PARTIAL.2.1,
    cryptographicAssumptionRegistry1896_PARTIAL.2.2.1,
    combined_conditional_error witnessRevealingSystem 1000000
      canonicalRegistry (fun _ => True) 0 0
      witnessRevealing_complete hsound
      (by simp [AssumptionsHold]) canonicalStatement canonicalWitness
      proofRelation1891_PARTIAL.2.1
      ⟨fun _ _ => canonicalWitness, 0⟩ (by decide)
      healthPurposeStatement healthPurposeStatement_invalid,
    witness_1895.1, witness_1895.2.1, ?_,
    verifiableInferenceCapstone1928_PARTIAL.2.1.1⟩
  exact composition_error_bound [()]
    (fun _ => checkInference canonicalStatement1925
      canonicalWitness1925) (fun _ => false) 1 0
    (by rw [witness_bridge1925.1])
    (by rw [probEvent_eq_zero_of_none [()] _ (fun _ _ => rfl)])

/-- Witness (Test A) for the bridge: applying it on the canonical
path -- the registry identifiers are exactly `[1, 2, 3]` (Stage 1896
witness composed), the tagged canonical proof verifies in its
context, and the canonical inference proof is accepted, on one
tuple. -/
theorem witness_bridge1928 :
    canonicalRegistry.map CryptoAssumption.id = [1, 2, 3] ∧
      verifyInContext witnessRevealingSystem canonicalContext
          canonicalStatement
          ⟨canonicalContext, canonicalWitness⟩ = true ∧
      verifyInference canonicalStatement1925
          (proveInference canonicalWitness1925) = true :=
  ⟨witness_1896.1,
    inference_registry_separation_bridge1928.2.2.2.2.1,
    inference_registry_separation_bridge1928.2.2.2.2.2.2.2⟩

/-- NEGATIVE (Test B, dropped hypotheses: registry status, and the
context tag). A compromised-setup registry can be structurally
valid with tiny total error and still discharge nothing (Stage 1896
`registry_leg_drop_NEGATIVE`, composed), and without the context
tag the same proof verifies whatever purpose the verifier intended
(Stage 1895 `domain_separation_drop_NEGATIVE`, composed) while
tagged verification under the lending purpose rejects. Neither leg
can be dropped without the conditional claim masquerading as
established. -/
theorem inference_registry_separation_drop_NEGATIVE :
    ValidRegistry [⟨2, AssumptionKind.trustedSetup, 128, 1 / 1000,
        SetupRequirement.trustedCeremony,
        AssumptionStatus.compromised⟩] ∧
      ¬ RegistryDischarged [⟨2, AssumptionKind.trustedSetup, 128,
          1 / 1000, SetupRequirement.trustedCeremony,
          AssumptionStatus.compromised⟩] ∧
      witnessRevealingSystem.verify canonicalStatement
          canonicalWitness = true ∧
      verifyInContext witnessRevealingSystem
          { canonicalContext with purpose := Purpose.lending }
          canonicalStatement
          ⟨canonicalContext, canonicalWitness⟩ = false :=
  ⟨registry_leg_drop_NEGATIVE.1, registry_leg_drop_NEGATIVE.2.1,
    domain_separation_drop_NEGATIVE.1, witness_1895.2.1⟩

/-- Hollow audit (Test D) for the bridge: flipping only the domain
tag rejects the tagged canonical proof (Stage 1895 hollow leg
composed), and the empty registry discharges vacuously while the
canonical registry does not (Stage 1896 hollow leg composed), so
neither verdict is a supplied field. -/
theorem inference_registry_not_supplied_hollow :
    verifyInContext witnessRevealingSystem
        { canonicalContext with domainTag := 1895 }
        canonicalStatement
        ⟨canonicalContext, canonicalWitness⟩ = false ∧
      RegistryDischarged [] ∧
      ¬ RegistryDischarged canonicalRegistry :=
  ⟨context_legs_hollow.2.1, registry_not_discharge_hollow.2.1,
    registry_not_discharge_hollow.2.2⟩

#print axioms VerifiableAI.inference_registry_separation_bridge1928
#print axioms VerifiableAI.witness_bridge1928
#print axioms VerifiableAI.inference_registry_separation_drop_NEGATIVE
#print axioms VerifiableAI.inference_registry_not_supplied_hollow
#print axioms VerifiableAI.verifiableInferenceCapstone1928_PARTIAL
#print axioms VerifiableAI.execution_not_truth_NEGATIVE
#print axioms VerifiableAI.witness_1928

end VerifiableAI
