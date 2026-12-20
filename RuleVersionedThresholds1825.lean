/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import ContextualDataProjection1824

/-!
# Rule-versioned thresholds and criteria (Stage 1825)

Plan objective (Phase B): model version-dependent thresholds and
classification criteria. The same actor with the same data is legitimately
classified differently under different rule versions, because the criteria
are versioned objects, not properties of the person. Thresholds here are
per-mandate criteria (Stage 1823: no universal person-score); raising a
threshold is monotone, and grandfathering -- eligibility under the old
version survives adoption of the new -- is a distinct, explicit policy,
not a silent transfer.

Headline: version 1 and version 2 criteria classify the canonical farmer
differently on identical data; threshold monotonicity holds generally;
grandfathering preserves old-version eligibility.

Composition (exact): Stage 1815 `admissibility_rule_dependent` and Stage
1820 `insufficient_evidence_case` (same evidence admissible under V1,
inadmissible under V2's window -- versioned criteria one pipeline step
earlier); Stage 1823 `farmerData`. Salvage: grandfathering /
no-silent-transfer idea of the superseded `GateVersioning1823`, rebuilt
on versioned criteria per remap; no code kept as-is.

**Status: PARTIAL.** Two versions, one threshold criterion each; who may
adopt a version and transition legitimacy are Phases E/I. Counts 0/2/10
unchanged.
-/

namespace InstitutionalAccessControl

/-- Versioned classification criteria: the governing rule version and its
threshold for the mandate's criterion. -/
structure ThresholdCriteria where
  version : RuleVersion
  threshold : Nat
  deriving DecidableEq, Repr

/-- Classify a criterion value against versioned criteria. -/
def thresholdClassify (c : ThresholdCriteria) (value : Nat) :
    Classification :=
  if c.threshold ≤ value then Classification.eligible
  else Classification.ineligible

/-- Criteria by rule version. Unknown versions have no criteria --
classification under them is `review`, never a default threshold. -/
def criteriaFor (v : RuleVersion) : Option ThresholdCriteria :=
  match v.version with
  | 1 => some ⟨ruleV1, 5⟩
  | 2 => some ⟨ruleV2, 10⟩
  | _ => none

/-- Classify actor data under a rule version, on the qualification
criterion. -/
def classifyVersioned (v : RuleVersion) (d : ActorData) : Classification :=
  match criteriaFor v with
  | some c => thresholdClassify c d.qualification
  | none => Classification.review

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): identical data,
different rule versions, different classifications -- and the same
version-dependence already governed evidence admissibility on this path
(Stages 1815/1820). The classification is a property of (data, version),
not of the person alone. -/
theorem versioned_classification_differs :
    classifyVersioned ruleV1 farmerData = Classification.eligible ∧
      classifyVersioned ruleV2 farmerData = Classification.ineligible ∧
      classifyVersioned ruleV1 farmerData ≠
        classifyVersioned ruleV2 farmerData ∧
      classifyVersioned ⟨99⟩ farmerData = Classification.review ∧
      Admissible canonicalEvidence rulebookV1 10 ∧
      ¬ Admissible canonicalEvidence rulebookV2 10 ∧
      (evaluate recognitionGateSpecV2 herdClaim canonicalEvidence [] 10).outcome
          = GateOutcome.denied :=
  ⟨by decide, by decide, by decide, by decide,
    admissibility_rule_dependent.1, admissibility_rule_dependent.2.1,
    insufficient_evidence_case.2.2.1⟩

/-- Headline leg 2: threshold monotonicity. Eligibility under a higher
threshold implies eligibility under a lower one, for any value. -/
theorem threshold_mono {c₁ c₂ : ThresholdCriteria} {value : Nat}
    (h : c₁.threshold ≤ c₂.threshold)
    (helig : thresholdClassify c₂ value = Classification.eligible) :
    thresholdClassify c₁ value = Classification.eligible := by
  unfold thresholdClassify at helig ⊢
  split at helig
  · rename_i hle
    simp [Nat.le_trans h hle]
  · exact absurd helig (by decide)

/-- Grandfathered classification: eligible under the old version or the
new. An explicit transition policy, recorded as such. -/
def grandfatheredClassify (old new : ThresholdCriteria) (value : Nat) :
    Classification :=
  if thresholdClassify old value = Classification.eligible ∨
      thresholdClassify new value = Classification.eligible then
    Classification.eligible
  else Classification.ineligible

/-- Grandfathering preserves old-version eligibility generally. -/
theorem grandfathered_preserves_old (old new : ThresholdCriteria)
    (value : Nat)
    (h : thresholdClassify old value = Classification.eligible) :
    grandfatheredClassify old new value = Classification.eligible := by
  unfold grandfatheredClassify
  simp [h]

/-- Witness: the farmer, eligible under V1 criteria, remains eligible
under grandfathering into V2, although V2 criteria alone classify the
farmer ineligible. -/
theorem witness_1825 :
    grandfatheredClassify ⟨ruleV1, 5⟩ ⟨ruleV2, 10⟩ farmerData.qualification =
        Classification.eligible ∧
      classifyVersioned ruleV2 farmerData = Classification.ineligible :=
  ⟨grandfathered_preserves_old ⟨ruleV1, 5⟩ ⟨ruleV2, 10⟩
      farmerData.qualification (by decide),
    versioned_classification_differs.2.1⟩

/-- NEGATIVE (dropped hypothesis: grandfathering / version discipline).
Apply the new version's threshold retroactively with no transition policy
and the farmer's eligibility is destroyed by a rule change alone, on
identical data; and an unversioned classification cannot represent both
version outcomes at once. Version is load-bearing. -/
theorem version_drop_NEGATIVE :
    classifyVersioned ruleV1 farmerData = Classification.eligible ∧
      classifyVersioned ruleV2 farmerData = Classification.ineligible ∧
      ¬ ∃ unversioned : ActorData → Classification,
          unversioned farmerData = Classification.eligible ∧
            unversioned farmerData = Classification.ineligible := by
  refine ⟨versioned_classification_differs.1,
    versioned_classification_differs.2.1, ?_⟩
  rintro ⟨unversioned, h1, h2⟩
  exact absurd (h1.symm.trans h2) (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.versioned_classification_differs
#print axioms InstitutionalAccessControl.threshold_mono
#print axioms InstitutionalAccessControl.grandfathered_preserves_old
#print axioms InstitutionalAccessControl.witness_1825
#print axioms InstitutionalAccessControl.version_drop_NEGATIVE
