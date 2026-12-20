/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import ClassifierDrift1857

/-!
# Threshold revision: rule-version transitions and eligibility
thresholds (Stage 1858)

Plan objective (Phase F): formalize rule-version transitions and
changing eligibility thresholds. A revision is a dated transition
from one versioned criteria object to another, with an explicit
transition policy: immediate application of the new threshold, or
grandfathering, under which eligibility earned under the old
version survives adoption of the new (Stage 1825
`grandfatheredClassify` / `grandfathered_preserves_old` composed).
Before the effective date the old criteria govern under either
policy -- revisions are not retroactive in this model -- and after
it the policies separate exactly on actors eligible under the old
version but not the new. The canonical revision tightens the
qualification threshold from 5 (rule version 1) to 10 (rule
version 2) effective at time 20; the farmer's qualification 8 is
eligible before, ineligible after under immediate application, and
still eligible after under grandfathering.

Composition (exact): Stage 1825 `grandfathered_preserves_old` /
`threshold_mono` / `versioned_classification_differs` /
`witness_1825`; Stage 1857 `ClassifierDrift` (a revision is the
governed form of drift); Stage 1820 `insufficient_evidence_case`
via Stage 1825's headline. Salvage: none kept as-is from the
superseded batch1853-1860; saturation idea rebuilt as explicit
transition policies.

**Status: PARTIAL.** Transition semantics proved in-model; who
may adopt a revision and whether adoption is legitimate are
Phases E/I and remain OPEN -- a revision object existing does not
establish its authority. Counts 0/2/10 unchanged. No
publish/merge/push.
-/

namespace InstitutionalAccessControl

/-- Transition policy for a threshold revision. -/
inductive TransitionPolicy where
  | immediate
  | grandfathered
  deriving DecidableEq, Repr

/-- A threshold revision: from-criteria, to-criteria, effective
date. The criteria carry their rule versions, so the revision is
a rule-version transition, not a silent threshold edit. -/
structure ThresholdRevision where
  fromCriteria : ThresholdCriteria
  toCriteria : ThresholdCriteria
  effectiveAt : Time
  deriving DecidableEq, Repr

/-- Classification of a criterion value under a revision and
policy at a date: old criteria before the effective date; after
it, new criteria immediately, or grandfathered eligibility. -/
def revisedClassify (rev : ThresholdRevision)
    (policy : TransitionPolicy) (value : Nat) (t : Time) :
    Classification :=
  if t < rev.effectiveAt then thresholdClassify rev.fromCriteria value
  else
    match policy with
    | TransitionPolicy.immediate =>
      thresholdClassify rev.toCriteria value
    | TransitionPolicy.grandfathered =>
      grandfatheredClassify rev.fromCriteria rev.toCriteria value

/-- Canonical revision: qualification threshold 5 under rule
version 1 to 10 under rule version 2, effective at time 20. -/
def canonicalRevision : ThresholdRevision :=
  ⟨⟨ruleV1, 5⟩, ⟨ruleV2, 10⟩, 20⟩

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): before
the effective date the old criteria govern under either policy,
for any revision, value and date. Revisions do not reach back. -/
theorem revision_before_effective (rev : ThresholdRevision)
    (policy : TransitionPolicy) (value : Nat) (t : Time)
    (h : t < rev.effectiveAt) :
    revisedClassify rev policy value t =
      thresholdClassify rev.fromCriteria value := by
  unfold revisedClassify
  simp [h]

/-- Headline leg 2: after the effective date, grandfathering
preserves old-version eligibility generally (Stage 1825
`grandfathered_preserves_old` composed), while immediate
application is exactly the new criteria. The policy choice, not
the actor, decides the transitional outcome. -/
theorem revision_after_effective (rev : ThresholdRevision)
    (value : Nat) (t : Time) (h : ¬ t < rev.effectiveAt) :
    (thresholdClassify rev.fromCriteria value =
        Classification.eligible →
      revisedClassify rev TransitionPolicy.grandfathered value t =
        Classification.eligible) ∧
    revisedClassify rev TransitionPolicy.immediate value t =
      thresholdClassify rev.toCriteria value := by
  refine ⟨?_, ?_⟩
  · intro hold
    unfold revisedClassify
    simp only [h, ↓reduceIte]
    exact grandfathered_preserves_old rev.fromCriteria rev.toCriteria
      value hold
  · unfold revisedClassify
    simp [h]

/-- Headline leg 3: the canonical revision is a genuine
rule-version transition (version 1 to version 2, threshold 5 to
10), it is classifier drift in governed form, and Stage 1825's
versioned classification of the farmer already separated by
exactly these versions. -/
theorem canonical_revision_transition :
    canonicalRevision.fromCriteria.version = ruleV1 ∧
      canonicalRevision.toCriteria.version = ruleV2 ∧
      canonicalRevision.fromCriteria.threshold = 5 ∧
      canonicalRevision.toCriteria.threshold = 10 ∧
      canonicalRevision.fromCriteria ≠ canonicalRevision.toCriteria ∧
      classifyVersioned ruleV1 farmerData = Classification.eligible ∧
      classifyVersioned ruleV2 farmerData = Classification.ineligible :=
  ⟨rfl, rfl, rfl, rfl, by decide,
    versioned_classification_differs.1,
    versioned_classification_differs.2.1⟩

/-- Witness: the farmer's qualification 8 under the canonical
revision -- eligible at time 10 under either policy, ineligible at
time 20 under immediate application, eligible at time 20 under
grandfathering. Same actor, same value; date and policy decide. -/
theorem witness_1858 :
    revisedClassify canonicalRevision TransitionPolicy.immediate
        farmerData.qualification 10 = Classification.eligible ∧
      revisedClassify canonicalRevision TransitionPolicy.grandfathered
        farmerData.qualification 10 = Classification.eligible ∧
      revisedClassify canonicalRevision TransitionPolicy.immediate
        farmerData.qualification 20 = Classification.ineligible ∧
      revisedClassify canonicalRevision TransitionPolicy.grandfathered
        farmerData.qualification 20 = Classification.eligible :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- NEGATIVE (dropped hypothesis: grandfathering / transition
policy). Apply the tightened threshold immediately with no
transition protection and eligibility earned under version 1 is
destroyed by the rule change alone, on an identical value -- the
retroactive-withdrawal failure Stage 1825's `version_drop_NEGATIVE`
identified, here dated. Transition policy is load-bearing. Same
model, one leg dropped. -/
theorem grandfathering_drop_NEGATIVE :
    revisedClassify canonicalRevision TransitionPolicy.grandfathered
        farmerData.qualification 20 = Classification.eligible ∧
      revisedClassify canonicalRevision TransitionPolicy.immediate
        farmerData.qualification 20 = Classification.ineligible ∧
      ¬ ∃ policyBlind : Nat → Classification,
          policyBlind farmerData.qualification =
              Classification.eligible ∧
            policyBlind farmerData.qualification =
              Classification.ineligible := by
  refine ⟨witness_1858.2.2.2, witness_1858.2.2.1, ?_⟩
  rintro ⟨policyBlind, hgrand, himm⟩
  exact absurd (hgrand.symm.trans himm) (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.revision_before_effective
#print axioms InstitutionalAccessControl.revision_after_effective
#print axioms InstitutionalAccessControl.canonical_revision_transition
#print axioms InstitutionalAccessControl.witness_1858
#print axioms InstitutionalAccessControl.grandfathering_drop_NEGATIVE
