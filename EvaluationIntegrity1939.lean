/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import TrainingProcessAttestation1938

/-!
# Evaluation integrity (Stage 1939, Wave VIII)

Plan: prove that declared evaluation metrics follow from committed
evaluation data and procedures. In-model, an evaluation record
names the model identity, the cases (expected versus predicted),
and the declared correct/total counts; the metric check recomputes
the counts from the cases rather than trusting the declaration.
That establishes arithmetic integrity of the declared metric over
the committed cases. It does not establish that the cases are
representative, uncontaminated by training data, correctly labelled
in reality, or that the model is good: the canonical metric follows
exactly while one of three cases is wrong, and that wrong case is
the canonical execution 5 against correct answer 6. Benchmark
validity and label truth are OPEN.

**Status: PARTIAL.** Counts 0 closed-conditional / 2
NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main; not a tagged release.
-/

namespace VerifiableAI

/-- One evaluation case: expected and predicted values. -/
structure EvalCase where
  caseId : Nat
  expected : Nat
  predicted : Nat
  deriving DecidableEq, Repr

/-- An evaluation record for one model identity, with declared
metric counts to be recomputed, not trusted. -/
structure EvalRecord where
  modelFamily : Nat
  modelVersion : Nat
  cases : List EvalCase
  declaredCorrect : Nat
  declaredTotal : Nat
  deriving DecidableEq, Repr

def countCorrect : List EvalCase → Nat
  | [] => 0
  | c :: cs =>
      (if c.expected == c.predicted then 1 else 0) + countCorrect cs

/-- The declared metric follows from the committed cases. -/
def evalMetricFollows (r : EvalRecord) : Bool :=
  (countCorrect r.cases == r.declaredCorrect) &&
    (r.cases.length == r.declaredTotal)

/-- Metric integrity for a named model: identity leg plus metric
leg, kept separate. -/
def evalIntegrityFor (r : EvalRecord) (m : ModelManifest) : Bool :=
  (r.modelFamily == m.family) && (r.modelVersion == m.version) &&
    evalMetricFollows r

/-- Canonical evaluation of model (10, 1): case 1 is the canonical
request (expected 6, predicted executed output 5), cases 2-3
correct; declared 2 of 3. -/
def canonicalEval : EvalRecord :=
  { modelFamily := 10, modelVersion := 1,
    cases :=
      [ { caseId := 1, expected := 6, predicted := 5 },
        { caseId := 2, expected := 4, predicted := 4 },
        { caseId := 3, expected := 7, predicted := 7 } ],
    declaredCorrect := 2, declaredTotal := 3 }

/-- Headline (PARTIAL as a stage): the declared 2-of-3 metric
follows by recomputation from the committed cases for the canonical
model, the substituted version fails the identity leg, and the
training attestation for the same model (Stage 1938) is a separate
leg that neither implies nor is implied by evaluation integrity. -/
theorem evaluationIntegrity1939_canonical_check_PARTIAL :
    evalMetricFollows canonicalEval = true ∧
    countCorrect canonicalEval.cases = 2 ∧
    evalIntegrityFor canonicalEval canonicalManifest = true ∧
    evalIntegrityFor canonicalEval substitutedManifest = false ∧
    verifyTrainingAttestation canonicalTrainingRun canonicalLineage
        canonicalManifest = true := by
  decide

/-- Witness (Test A): case 1 predicted value is exactly the
canonical execution and its expected value is the Stage 1928
correct answer, so the evaluation is about the same path. -/
theorem witness_1939 :
    execute canonicalManifest canonicalRequest canonicalSemantics =
      5 ∧
    correctAnswer1928 = 6 ∧
    countCorrect canonicalEval.cases = 2 ∧
    canonicalEval.declaredTotal = 3 := by
  decide

/-- NEGATIVE (Test B, recomputation leg dropped): an inflated
declaration of 3-of-3 over the same committed cases does not follow,
so a declared metric alone establishes nothing; and the honest
metric following exactly is compatible with a wrong case, so
evaluation integrity is not model correctness. -/
theorem declared_metric_not_integrity_NEGATIVE :
    evalMetricFollows
        { canonicalEval with declaredCorrect := 3 } = false ∧
    evalMetricFollows canonicalEval = true ∧
    countCorrect canonicalEval.cases ≠ canonicalEval.declaredTotal ∧
    evalMetricFollows
        { canonicalEval with declaredTotal := 4 } = false := by
  decide

/-- Hollow audit (Test D): flipping one predicted value flips the
recomputed count and breaks the declared metric. -/
theorem evaluation_not_supplied_hollow :
    countCorrect canonicalEval.cases ≠
      countCorrect
        [ { caseId := 1, expected := 6, predicted := 6 },
          { caseId := 2, expected := 4, predicted := 4 },
          { caseId := 3, expected := 7, predicted := 7 } ] ∧
    evalMetricFollows canonicalEval = true := by
  decide

#print axioms VerifiableAI.evaluationIntegrity1939_canonical_check_PARTIAL
#print axioms VerifiableAI.declared_metric_not_integrity_NEGATIVE
#print axioms VerifiableAI.witness_1939

end VerifiableAI
