/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import EndogenousClassificationLoop1855

/-!
# State change versus classification change: four sources separated
(Stage 1856)

Plan objective (Phase F): distinguish genuine changes in actor
circumstances from changes caused by prior institutional decisions.
The plan names four sources that must not be confused: (1) the
actor genuinely becoming more or less capable; (2) the institution
changing its standards; (3) the actor's opportunities deteriorating
or improving because of an earlier classification/access decision;
(4) the measurement system changing what it observes. Each source
is exhibited on the common path with exactly one component moving
and the others fixed, and an attribution lemma proves a
classification change under this model requires the data or the
criteria to have changed -- so a bare classification sequence
cannot by itself identify which source moved. The NEGATIVE makes
that precise: one observed ineligible classification is produced
both by genuinely low data and by distorted measurement of capable
data, so no attribution function of the classification alone can
separate them.

Composition (exact): Stage 1825 `thresholdClassify` /
`versioned_classification_differs`; Stage 1854
`classification_feedback_canonical` (prior-decision source);
Stage 1855 `restriction_drop_NEGATIVE`; Stage 1823 `farmerData` /
`modular_classification_differs`. Salvage: none kept as-is from
the superseded batch1853-1860; correction idea rebuilt as source
separation.

**Status: PARTIAL.** Four sources separated in-model on one actor;
real attribution from observational data, and interactions between
sources, are open. Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- The four plan sources of an observed classification change. -/
inductive ChangeSource where
  | genuine
  | standards
  | priorDecision
  | measurement
  deriving DecidableEq, Repr

/-- Classify dated data by versioned criteria on the repayment
criterion (Stage 1825 `thresholdClassify` composed). -/
def classifyBy (criteria : ThresholdCriteria) (data : ActorData) :
    Classification :=
  thresholdClassify criteria data.repayment

/-- Bank repayment criteria, version 1: threshold 5. -/
def repaymentCriteriaV1 : ThresholdCriteria := ⟨ruleV1, 5⟩

/-- Tightened repayment criteria, version 2: threshold 10. -/
def repaymentCriteriaV2 : ThresholdCriteria := ⟨ruleV2, 10⟩

/-- Measurement distortion: the measurement system reports
repayment capacity reduced by `error`; the underlying data is
untouched. -/
def measuredData (error : Nat) (data : ActorData) : ActorData :=
  { data with repayment := data.repayment - error }

/-- Genuinely more capable data: repayment capacity 8, every other
field the canonical farmer's. -/
def capableData : ActorData := { farmerData with repayment := 8 }

/-- Headline leg 1, attribution (PARTIAL as a stage, proved
in-model): if the classification changes, the data or the criteria
changed. Contrapositively, identical data under identical criteria
cannot change classification -- any observed change must be traced
to a component, never asserted of the person alone. -/
theorem classification_change_attribution
    (c₁ c₂ : ThresholdCriteria) (d₁ d₂ : ActorData)
    (h : classifyBy c₁ d₁ ≠ classifyBy c₂ d₂) :
    d₁ ≠ d₂ ∨ c₁ ≠ c₂ := by
  by_cases hd : d₁ = d₂
  · by_cases hc : c₁ = c₂
    · rw [hd, hc] at h
      exact absurd rfl h
    · exact Or.inr hc
  · exact Or.inl hd

/-- Headline leg 2: the four sources, each exhibited with exactly
one component moving. Genuine: data improves, criteria fixed,
ineligible becomes eligible. Standards: data fixed, criteria
tighten, eligible becomes ineligible (and Stage 1825's versioned
classification already differed on this path). Prior decision:
identical initial data, restricted access reproduces ineligible
data while financed access produces eligible data (Stages
1854-1855), qualification unchanged in both. Measurement:
underlying capable data fixed, distorted measurement reports
ineligible. -/
theorem four_sources_separated :
    classifyBy repaymentCriteriaV1 farmerData =
        Classification.ineligible ∧
      classifyBy repaymentCriteriaV1 capableData =
        Classification.eligible ∧
      classifyBy repaymentCriteriaV2 capableData =
        Classification.ineligible ∧
      classifyVersioned ruleV1 farmerData = Classification.eligible ∧
      classifyVersioned ruleV2 farmerData = Classification.ineligible ∧
      nextData canonicalDynamicState = farmerData ∧
      bankClassifier.classify (nextData financedDynamicState) =
        Classification.eligible ∧
      (nextData canonicalDynamicState).qualification =
        (nextData financedDynamicState).qualification ∧
      classifyBy repaymentCriteriaV1 capableData =
        Classification.eligible ∧
      classifyBy repaymentCriteriaV1 (measuredData 6 capableData) =
        Classification.ineligible ∧
      capableData.repayment = 8 :=
  ⟨by decide, by decide, by decide,
    versioned_classification_differs.1,
    versioned_classification_differs.2.1,
    classification_feedback_canonical.1,
    classification_feedback_canonical.2.2.2.2.2.1, by decide,
    by decide, by decide, rfl⟩

/-- Witness: source separation applied -- the same observed move
from eligible to ineligible is produced by tightening standards
over fixed capable data and by distorted measurement of the same
data, while genuine improvement under fixed criteria moves the
other way. -/
theorem witness_1856 :
    classifyBy repaymentCriteriaV1 capableData =
        Classification.eligible ∧
      classifyBy repaymentCriteriaV2 capableData =
        Classification.ineligible ∧
      classifyBy repaymentCriteriaV1 (measuredData 6 capableData) =
        Classification.ineligible ∧
      classifyBy repaymentCriteriaV1 farmerData =
        Classification.ineligible ∧
      farmerData ≠ capableData ∧
      repaymentCriteriaV1 ≠ repaymentCriteriaV2 :=
  ⟨four_sources_separated.2.1, four_sources_separated.2.2.1,
    four_sources_separated.2.2.2.2.2.2.2.2.2.1,
    four_sources_separated.1, by decide, by decide⟩

/-- NEGATIVE (dropped hypothesis: component-level attribution).
Observe only the classification and attribution is impossible:
genuinely low data and distorted measurement of capable data both
present as ineligible, so no function from the observed
classification to a change source can name both correctly.
Collapsing state, standards, prior decisions and measurement into
the classification destroys exactly the information the plan
requires separating. Same model, one distinction dropped. -/
theorem classification_only_attribution_NEGATIVE :
    classifyBy repaymentCriteriaV1 farmerData =
        Classification.ineligible ∧
      classifyBy repaymentCriteriaV1 (measuredData 6 capableData) =
        Classification.ineligible ∧
      ¬ ∃ attributeSource : Classification → ChangeSource,
          attributeSource Classification.ineligible = ChangeSource.genuine ∧
            attributeSource Classification.ineligible =
              ChangeSource.measurement := by
  refine ⟨four_sources_separated.1,
    four_sources_separated.2.2.2.2.2.2.2.2.2.1, ?_⟩
  rintro ⟨attributeSource, hgenuine, hmeasurement⟩
  exact absurd (hgenuine.symm.trans hmeasurement) (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.classification_change_attribution
#print axioms InstitutionalAccessControl.four_sources_separated
#print axioms InstitutionalAccessControl.witness_1856
#print axioms InstitutionalAccessControl.classification_only_attribution_NEGATIVE
