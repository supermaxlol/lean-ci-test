/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import RuleVersionedThresholds1825

/-!
# Classification correctness relative to target and rules (Stage 1826)

Plan objective (Phase B): prove decision correctness relative to the
stated target and applicable rules. Correctness is target-relative: the
bank's classification is correct relative to the repayment target and the
employer's correct relative to the qualification target, simultaneously,
although they differ (Stage 1823). The four correctness forms of Stage
1819 -- factual, evidential, procedural, rule-relative -- apply to the
gate decision on the same path. Normative legitimacy of the target or
rule itself is OPEN and unformalised by design: correct application of a
rule does not establish that the rule or target is legitimate.

Headline: threshold classification is correct relative to its stated
target generally; bank and employer are each correct relative to their
own target on the canonical farmer; the bank classification is incorrect
relative to the employer's target.

Composition (exact): Stage 1819 `witness_1819` (four correctness forms);
Stage 1820 `incorrect_rejection_record_error_case` (rule-relative correct,
factually incorrect); Stage 1825 `thresholdClassify`; Stage 1823
`modular_classification_differs`. Salvage: none from the superseded 1826
file (rights consequence, renames to 1817 support per remap).

**Status: PARTIAL, legitimacy OPEN.** Target-relative correctness proved
in-model; whether targets/rules are legitimate, and factual correctness
where evidence misstates the world, are not established. Counts 0/2/10
unchanged.
-/

namespace InstitutionalAccessControl

/-- A classifier is correct relative to a stated target on given data when
it classifies eligible exactly where the target holds. The target is an
explicit argument: correctness without a stated target is meaningless. -/
def CorrectRelativeTo (classify : ActorData → Classification)
    (target : ActorData → Prop) (d : ActorData) : Prop :=
  (classify d = Classification.eligible ↔ target d)

/-- Bank target: repayment history meets the bank's criterion. -/
def bankTarget (d : ActorData) : Prop := 5 ≤ d.repayment

/-- Employer target: qualification meets the employer's criterion. -/
def employerTarget (d : ActorData) : Prop := 5 ≤ d.qualification

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): threshold
classification is correct relative to its stated threshold target, for
any criteria and value. -/
theorem threshold_correct_relative (c : ThresholdCriteria) (value : Nat) :
    (thresholdClassify c value = Classification.eligible ↔
      c.threshold ≤ value) := by
  unfold thresholdClassify
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    exact ⟨fun helig => absurd helig (by decide), fun hle => absurd hle h⟩

/-- Headline leg 2: bank and employer classifications are each correct
relative to their own stated target on the canonical farmer, although
they differ; and the gate decision on the same path carries all four
Stage 1819 correctness forms. Correctness is mandate- and
target-relative, not a universal verdict on the person. -/
theorem classification_correct_relative_targets :
    CorrectRelativeTo bankClassify bankTarget farmerData ∧
      CorrectRelativeTo employerClassify employerTarget farmerData ∧
      bankClassifier.classify farmerData ≠
        employerClassifier.classify farmerData ∧
      FactualCorrect canonicalWorld
          (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) ∧
      EvidentiaryCorrect recognitionGateSpec
          (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10)
          canonicalEvidence 10 ∧
      ProceduralCorrect recognitionGateSpec
          (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10) 10 ∧
      RuleRelativeCorrect recognitionGateSpec
          (evaluate recognitionGateSpec herdClaim canonicalEvidence [] 10)
          canonicalEvidence [] 10 := by
  refine ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by simp [bankTarget, farmerData])⟩,
    ⟨fun _ => by simp [employerTarget, farmerData], fun _ => by decide⟩,
    modular_classification_differs.2.2.1,
    witness_1819.1, witness_1819.2.1, witness_1819.2.2.1, witness_1819.2.2.2⟩

/-- Witness: the headline applied, plus the error case -- a denial that is
rule-relative correct on erroneous evidence yet factually incorrect
(Stage 1820). Correct rule application does not manufacture factual
correctness, and neither establishes legitimacy of the rule. -/
theorem witness_1826 :
    CorrectRelativeTo bankClassify bankTarget farmerData ∧
      CorrectRelativeTo employerClassify employerTarget farmerData ∧
      (evaluate recognitionGateSpec herdClaim erroneousEvidence [] 10).outcome
          = GateOutcome.denied ∧
      RuleRelativeCorrect recognitionGateSpec
          (evaluate recognitionGateSpec herdClaim erroneousEvidence [] 10)
          erroneousEvidence [] 10 ∧
      ¬ FactualCorrect canonicalWorld
          (evaluate recognitionGateSpec herdClaim erroneousEvidence [] 10) :=
  ⟨classification_correct_relative_targets.1,
    classification_correct_relative_targets.2.1,
    incorrect_rejection_record_error_case.2.2.2.2.2.1,
    incorrect_rejection_record_error_case.2.2.2.2.2.2.1,
    incorrect_rejection_record_error_case.2.2.2.2.2.2.2⟩

/-- NEGATIVE (dropped hypothesis: the stated target). Drop target
specification and the same bank classification of the same farmer is
correct relative to one target and incorrect relative to another: there
is no target-free correctness fact to report. Legitimacy of either target
remains OPEN -- this theorem bounds correctness claims, it does not
settle which target an institution ought to use. -/
theorem target_drop_NEGATIVE :
    CorrectRelativeTo bankClassify bankTarget farmerData ∧
      ¬ CorrectRelativeTo bankClassify employerTarget farmerData := by
  refine ⟨classification_correct_relative_targets.1, ?_⟩
  intro h
  have ht : employerTarget farmerData := by simp [employerTarget, farmerData]
  have helig := h.2 ht
  exact absurd helig (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.threshold_correct_relative
#print axioms InstitutionalAccessControl.classification_correct_relative_targets
#print axioms InstitutionalAccessControl.witness_1826
#print axioms InstitutionalAccessControl.target_drop_NEGATIVE
