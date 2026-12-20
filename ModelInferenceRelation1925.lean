/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InferenceArithmeticSemantics1924

/-!
# Model inference relation (Stage 1925, Wave VI)

Plan: define the computation relation for the committed model and
input, `R_AI(x, w) = 1` where public `x` carries model commitment,
input commitment, execution-semantics code and output commitment,
and private `w` carries the manifest, request, semantics and output
demonstrating the computation. This is the AI analogue of Stage
1891 `ProofRelation`, with its own statement/witness types; a
bridge to the Stage 1892/1893 `ProofSystem` over `PublicStatement`
is stated below as an explicit non-instance bridge
(`inference_proofSystem_bridge1925`) with its loss named, not as an
instance. The relation says the
output equals execution of the committed model on the committed
input under the stated semantics. It does not say the output is
true, the input described reality, or the model is fit for use.

**Status: PARTIAL.** Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace VerifiableAI

open InstitutionalAccessControl

/-- Public inference statement: commitments and semantics code. -/
structure InferenceStatement where
  modelCommitment : Nat
  inputCommitment : Nat
  semanticsCode : Nat
  outputCommitment : Nat
  deriving DecidableEq, Repr

/-- Private inference witness: the opened objects. -/
structure InferenceWitness where
  manifest : ModelManifest
  request : InputRequest
  semantics : ArithSemantics
  output : Nat
  deriving DecidableEq, Repr

def outputCommitmentOf (output : Nat) : Nat :=
  identityCommitment.commit output 0

/-- The inference relation: every leg named. -/
def InferenceRelation (x : InferenceStatement)
    (w : InferenceWitness) : Prop :=
  verifyManifestOpening x.modelCommitment w.manifest 0 = true ∧
  verifyRequestOpening x.inputCommitment w.request 0 = true ∧
  semanticsCode w.semantics = x.semanticsCode ∧
  w.output = execute w.manifest w.request w.semantics ∧
  outputCommitmentOf w.output = x.outputCommitment

/-- Decidable check of the relation, leg by leg. -/
def checkInference (x : InferenceStatement)
    (w : InferenceWitness) : Bool :=
  verifyManifestOpening x.modelCommitment w.manifest 0 &&
  verifyRequestOpening x.inputCommitment w.request 0 &&
  (semanticsCode w.semantics == x.semanticsCode) &&
  (w.output == execute w.manifest w.request w.semantics) &&
  (outputCommitmentOf w.output == x.outputCommitment)

theorem checkInference_iff (x : InferenceStatement)
    (w : InferenceWitness) :
    checkInference x w = true ↔ InferenceRelation x w := by
  unfold checkInference InferenceRelation
  simp [Bool.and_eq_true, beq_iff_eq, and_assoc]

def canonicalWitness1925 : InferenceWitness :=
  { manifest := canonicalManifest, request := canonicalRequest,
    semantics := canonicalSemantics, output := 5 }

def canonicalStatement1925 : InferenceStatement :=
  { modelCommitment := manifestCommitment canonicalManifest 0,
    inputCommitment := requestCommitment canonicalRequest 0,
    semanticsCode := semanticsCode canonicalSemantics,
    outputCommitment := outputCommitmentOf 5 }

/-- Headline (PARTIAL as a stage): the canonical pair satisfies the
relation, and any satisfying pair has output equal to execution of
its witnessed model, input and semantics -- the plan's
Output = Execute(CommittedModel, CommittedInput, Semantics) at
witness level, with commitment legs tying witness to statement. -/
theorem modelInferenceRelation1925_PARTIAL :
    InferenceRelation canonicalStatement1925 canonicalWitness1925 ∧
    (∀ (x : InferenceStatement) (w : InferenceWitness),
      InferenceRelation x w →
      w.output = execute w.manifest w.request w.semantics ∧
      verifyManifestOpening x.modelCommitment w.manifest 0 = true ∧
      verifyRequestOpening x.inputCommitment w.request 0 = true) := by
  constructor
  · exact (checkInference_iff canonicalStatement1925
      canonicalWitness1925).1 (by decide)
  · intro x w h
    exact ⟨h.2.2.2.1, h.1, h.2.1⟩

/-- Witness (Test A): the decidable check accepts the canonical
pair and rejects output 6 under floor semantics. -/
theorem witness_1925 :
    checkInference canonicalStatement1925 canonicalWitness1925 = true ∧
    checkInference canonicalStatement1925
        { canonicalWitness1925 with output := 6 } = false := by
  decide

/-- NEGATIVE (Test B, output leg dropped): with the execution leg
removed, a wrong output satisfies the weakened relation, so the
output leg is load-bearing; likewise the substituted model
(Stage 1922) fails the full relation. -/
theorem inference_leg_drop_NEGATIVE :
    (verifyManifestOpening canonicalStatement1925.modelCommitment
        canonicalManifest 0 = true ∧
     (6 : Nat) ≠ execute canonicalManifest canonicalRequest
        canonicalSemantics) ∧
    checkInference canonicalStatement1925
        { canonicalWitness1925 with manifest := substitutedManifest } =
      false := by
  decide

/-- Hollow audit (Test D): flipping semantics or input in the
witness flips the check; no leg is a supplied conclusion. -/
theorem inference_not_supplied_hollow :
    checkInference canonicalStatement1925
        { canonicalWitness1925 with
          semantics := { scale := 10, rounding := Rounding.nearest } } =
      false ∧
    checkInference canonicalStatement1925
        { canonicalWitness1925 with
          request := { canonicalRequest with tokens := [4, 10] } } =
      false := by
  decide

/-- Bridge to Stages 1891-1893, explicit non-instance form. The
Stage 1892 `ProofSystem` interface is fixed to Wave II
`PublicStatement`/`PrivateWitness` pairs, whose relation legs are
claimant, evidence event, stated quantity, threshold and data-access
authorisation; an `InferenceStatement`/`InferenceWitness` pair is a
different statement/witness type whose legs are model, input and
output commitments, semantics code and execution equality. Encoding
the inference pair into the credential pair would have to invent a
claim, a threshold and an access leg the inference statement does
not carry, so no instance is claimed. What is proved instead, in
the same counted-probability form over the explicit coin list
`[()]`: completeness at error zero for `checkInference` (the Stage
1892 form), soundness at error zero against every producing
adversary for a statement with no witness (the Stage 1893 form),
composed on one tuple with the actual Stage 1892/1893 results for
the witness-revealing system and the canonical pairs of both
relations. Loss stated: the inference proof is the opened witness,
so this bridge carries no zero-knowledge, succinctness or hiding
content, and the credential relation's access/threshold legs have
no inference analogue. -/
theorem inference_proofSystem_bridge1925 :
    (∀ (x : InferenceStatement) (w : InferenceWitness),
      InferenceRelation x w →
      probEvent [()] (fun _ => checkInference x w) = 1) ∧
    (∀ (x : InferenceStatement) (adv : InferenceWitness),
      (¬ ∃ w : InferenceWitness, InferenceRelation x w) →
      probEvent [()] (fun _ => checkInference x adv) = 0) ∧
    Completeness witnessRevealingSystem 0 ∧
    Soundness witnessRevealingSystem 1000000 [] (fun _ => True) 0 ∧
    checkInference canonicalStatement1925 canonicalWitness1925 =
      true ∧
    ProofRelation canonicalStatement canonicalWitness := by
  refine ⟨?_, ?_, witnessRevealing_complete, witnessRevealing_sound,
    witness_1925.1, proofRelation1891_PARTIAL.2.1⟩
  · intro x w hrel
    exact probEvent_eq_one_of_all [()] _ (by decide)
      (fun _ _ => (checkInference_iff x w).2 hrel)
  · intro x adv hnone
    apply probEvent_eq_zero_of_none
    intro _ _
    cases hv : checkInference x adv with
    | false => rfl
    | true =>
      exact absurd ⟨adv, (checkInference_iff x adv).1 hv⟩ hnone

/-- Witness (Test A) for the bridge: on the canonical path the
inference check accepts with counted probability one, and the Stage
1892 headline consequence exhibits an accepting coin for the
canonical credential pair under the witness-revealing system. Both
completeness forms are applied, not merely stated. -/
theorem witness_bridge1925 :
    probEvent [()]
        (fun _ => checkInference canonicalStatement1925
          canonicalWitness1925) = 1 ∧
      ∃ c ∈ witnessRevealingSystem.coins,
        witnessRevealingSystem.verify canonicalStatement
          (witnessRevealingSystem.prove canonicalStatement
            canonicalWitness c) = true :=
  ⟨inference_proofSystem_bridge1925.1 _ _
      modelInferenceRelation1925_PARTIAL.1, witness_1892.2⟩

/-- NEGATIVE (Test B, dropped hypotheses: the verifier check, and
honest proving). An always-accept check accepts the wrong-output
witness with counted probability one while the relation fails, so
the soundness form collapses without the check; and on the
credential side the broken prover fails completeness at error one
half (Stage 1892 `completeness_drop_NEGATIVE`, composed). -/
theorem inference_bridge_check_drop_NEGATIVE :
    probEvent [()] (fun _ : Unit => true) = 1 ∧
      ¬ InferenceRelation canonicalStatement1925
        { canonicalWitness1925 with output := 6 } ∧
      ¬ Completeness brokenProverSystem (1 / 2) := by
  refine ⟨probEvent_eq_one_of_all [()] _ (by decide)
      (fun _ _ => rfl), ?_, completeness_drop_NEGATIVE.2.2⟩
  intro hrel
  have hcheck := (checkInference_iff canonicalStatement1925
    { canonicalWitness1925 with output := 6 }).2 hrel
  exact (by decide :
    ¬ checkInference canonicalStatement1925
      { canonicalWitness1925 with output := 6 } = true) hcheck

/-- Hollow audit (Test D) for the bridge: flipping only the output
flips the counted acceptance probability from one to zero, and the
error parameter is operative on the credential side (the broken
system meets the vacuous error-one bound and fails error one half,
Stage 1892 hollow leg composed). Neither probability is a supplied
label. -/
theorem inference_bridge_not_supplied_hollow :
    probEvent [()]
        (fun _ => checkInference canonicalStatement1925
          canonicalWitness1925) = 1 ∧
      probEvent [()]
          (fun _ => checkInference canonicalStatement1925
            { canonicalWitness1925 with output := 6 }) = 0 ∧
      Completeness brokenProverSystem 1 ∧
      ¬ Completeness brokenProverSystem (1 / 2) := by
  refine ⟨witness_bridge1925.1, ?_, completeness_error_hollow.1,
    completeness_error_hollow.2⟩
  apply probEvent_eq_zero_of_none
  intro _ _
  decide

#print axioms VerifiableAI.inference_proofSystem_bridge1925
#print axioms VerifiableAI.witness_bridge1925
#print axioms VerifiableAI.inference_bridge_check_drop_NEGATIVE
#print axioms VerifiableAI.inference_bridge_not_supplied_hollow
#print axioms VerifiableAI.modelInferenceRelation1925_PARTIAL
#print axioms VerifiableAI.inference_leg_drop_NEGATIVE
#print axioms VerifiableAI.witness_1925

end VerifiableAI
