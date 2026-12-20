/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import InputRequestCommitment1923

/-!
# Inference arithmetic semantics (Stage 1924, Wave VI)

Plan: define quantisation, rounding, numerical and decoding
semantics. Execution here is a small deterministic model: dot
product of weights and input tokens, then quantisation at a stated
scale with a stated rounding mode, greedy (deterministic) decoding.
The plan's warning is formalised: a proof for one arithmetic is not
a proof for another -- floor and nearest rounding give different
outputs on the canonical path, and a different scale does too.
Floating-point semantics, stochastic sampling (Stage 1941) and
transformer-scale arithmetic are OPEN; this is the small
independently verifiable computation the plan starts from.

**Status: PARTIAL.** Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace VerifiableAI

inductive Rounding where
  | floor
  | nearest
  deriving DecidableEq, Repr

/-- Execution semantics: quantisation scale, rounding, decoding.
Decoding is greedy only in this wave; sampling is Stage 1941. -/
structure ArithSemantics where
  scale : Nat
  rounding : Rounding
  deriving DecidableEq, Repr

def roundingCode : Rounding → Nat
  | Rounding.floor => 0
  | Rounding.nearest => 1

def semanticsCode (s : ArithSemantics) : Nat :=
  s.scale * 10 + roundingCode s.rounding

def quantise (s : ArithSemantics) (x : Nat) : Nat :=
  match s.rounding with
  | Rounding.floor => x / s.scale
  | Rounding.nearest => (x + s.scale / 2) / s.scale

def dotStep (acc : Nat) (p : Nat × Nat) : Nat := acc + p.1 * p.2

def dotProduct (ws xs : List Nat) : Nat :=
  (ws.zip xs).foldl dotStep 0

/-- Execute the committed model on the committed input under the
stated semantics: one greedy output token. -/
def execute (m : ModelManifest) (q : InputRequest)
    (s : ArithSemantics) : Nat :=
  quantise s (dotProduct m.weights q.tokens)

def canonicalSemantics : ArithSemantics :=
  { scale := 10, rounding := Rounding.floor }

/-- Headline (PARTIAL as a stage): canonical execution is
3*4 + 5*9 = 57, quantised floor at scale 10 to 5; the semantics
code distinguishes rounding mode and scale. -/
theorem inferenceArithmeticSemantics1924_canonical_check_PARTIAL :
    dotProduct canonicalManifest.weights canonicalRequest.tokens = 57 ∧
    execute canonicalManifest canonicalRequest canonicalSemantics = 5 ∧
    semanticsCode canonicalSemantics ≠
      semanticsCode { scale := 10, rounding := Rounding.nearest } ∧
    semanticsCode canonicalSemantics ≠
      semanticsCode { scale := 5, rounding := Rounding.floor } := by
  decide

/-- Witness (Test A): nearest rounding on the same model and input
gives 6, not 5 -- semantics is part of the statement proved. -/
theorem witness_1924 :
    execute canonicalManifest canonicalRequest
        { scale := 10, rounding := Rounding.nearest } = 6 ∧
    execute canonicalManifest canonicalRequest
        { scale := 5, rounding := Rounding.floor } = 11 := by
  decide

/-- NEGATIVE (Test B, semantics leg dropped): the same model and
input produce different outputs under different semantics, so a
proof that does not bind semantics does not determine the output;
an integer-quantised proof is not a proof of another arithmetic. -/
theorem semantics_leg_drop_NEGATIVE :
    execute canonicalManifest canonicalRequest canonicalSemantics ≠
      execute canonicalManifest canonicalRequest
        { scale := 10, rounding := Rounding.nearest } := by
  decide

/-- Hollow audit (Test D): flipping scale or rounding flips the
output on the canonical path; output is computed, not supplied. -/
theorem semantics_not_supplied_hollow :
    quantise canonicalSemantics 57 ≠
      quantise { scale := 10, rounding := Rounding.nearest } 57 ∧
    quantise canonicalSemantics 57 ≠
      quantise { scale := 100, rounding := Rounding.floor } 57 := by
  decide

#print axioms VerifiableAI.inferenceArithmeticSemantics1924_canonical_check_PARTIAL
#print axioms VerifiableAI.semantics_leg_drop_NEGATIVE
#print axioms VerifiableAI.witness_1924

end VerifiableAI
