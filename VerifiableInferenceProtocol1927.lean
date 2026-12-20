/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import OutputTranscriptBinding1926

/-!
# Verifiable inference protocol (Stage 1927, Wave VI)

Plan: prove and independently verify inference execution. In-model
protocol: the prover supplies the Stage 1925 witness, the verifier
runs the decidable relation check against the public statement.
Completeness: an honest witness for a true relation is accepted.
Soundness in-model: acceptance implies the relation, exactly, with
no error term -- because this verifier recomputes. That is also the
honest limit: the proof reveals the witness (model, input, output),
so zero-knowledge privacy (Stage 1894), succinctness, prover cost
and a concrete proof system under Stage 1896 assumptions are OPEN.
This is independent verifiability, not yet a ZK inference proof.

**Status: PARTIAL.** Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace VerifiableAI

/-- A proof is the opened witness; privacy is explicitly not
claimed (see NEGATIVE). -/
def InferenceProof := InferenceWitness

def proveInference (w : InferenceWitness) : InferenceProof := w

def verifyInference (x : InferenceStatement) (p : InferenceProof) :
    Bool :=
  checkInference x p

/-- Headline (PARTIAL as a stage): completeness and exact in-model
soundness for the Stage 1925 relation, by the check/relation
equivalence. Independent verification needs only the public
statement and the proof. -/
theorem verifiableInferenceProtocol1927_PARTIAL :
    (∀ (x : InferenceStatement) (w : InferenceWitness),
      InferenceRelation x w →
      verifyInference x (proveInference w) = true) ∧
    (∀ (x : InferenceStatement) (p : InferenceProof),
      verifyInference x p = true → InferenceRelation x p) := by
  constructor
  · intro x w h
    exact (checkInference_iff x w).2 h
  · intro x p h
    exact (checkInference_iff x p).1 h

/-- Witness (Test A): honest canonical proof accepted; substituted
model and wrong output rejected by the independent verifier. -/
theorem witness_1927 :
    verifyInference canonicalStatement1925
        (proveInference canonicalWitness1925) = true ∧
    verifyInference canonicalStatement1925
        (proveInference
          { canonicalWitness1925 with manifest := substitutedManifest }) =
      false ∧
    verifyInference canonicalStatement1925
        (proveInference { canonicalWitness1925 with output := 6 }) =
      false := by
  decide

/-- NEGATIVE (Test B): an always-accept verifier accepts an invalid
statement, so verification must actually check the relation; and
the honest proof reveals the private input tokens, so this
protocol is not zero-knowledge. -/
def alwaysAcceptVerify (_x : InferenceStatement)
    (_p : InferenceProof) : Bool := true

theorem protocol_check_privacy_drop_NEGATIVE :
    alwaysAcceptVerify canonicalStatement1925
        { canonicalWitness1925 with output := 6 } = true ∧
    ¬ InferenceRelation canonicalStatement1925
        { canonicalWitness1925 with output := 6 } ∧
    (proveInference canonicalWitness1925).request.tokens = [4, 9] := by
  refine ⟨rfl, ?_, rfl⟩
  intro h
  have hcheck := (checkInference_iff canonicalStatement1925
    { canonicalWitness1925 with output := 6 }).2 h
  have hfalse : ¬ checkInference canonicalStatement1925
      { canonicalWitness1925 with output := 6 } = true := by decide
  exact hfalse hcheck

/-- Hollow audit (Test D): acceptance flips with the witness legs;
it is the computed check, not a supplied verdict. -/
theorem protocol_not_supplied_hollow :
    verifyInference canonicalStatement1925
        (proveInference canonicalWitness1925) ≠
      verifyInference canonicalStatement1925
        (proveInference { canonicalWitness1925 with output := 6 }) := by
  decide

#print axioms VerifiableAI.verifiableInferenceProtocol1927_PARTIAL
#print axioms VerifiableAI.protocol_check_privacy_drop_NEGATIVE
#print axioms VerifiableAI.witness_1927

end VerifiableAI
