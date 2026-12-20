/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import StateChangeVsClassification1856

/-!
# Classifier drift: criteria change over time (Stage 1857)

Plan objective (Phase F): model changes in classification
functions and criteria over time -- the gate itself modulates.
A dated classifier carries its institution, mandate, date and
versioned criteria; drift is a later dated classifier of the same
institution with different criteria. On the common path the bank's
repayment threshold tightens from 5 to 10 between dates, so
capable data that was eligible becomes ineligible with the actor
unchanged: a standards-source change (Stage 1856), not a genuine
deterioration. Drift is monotone in the threshold (Stage 1825
`threshold_mono` composed): eligibility surviving a tightened
criterion was already eligible under the looser one, and identical
criteria at two dates classify identically, so drift is exactly
the criteria change and nothing else.

Composition (exact): Stage 1825 `threshold_mono` /
`versioned_classification_differs`; Stage 1856 `classifyBy` /
`four_sources_separated` / `capableData`; Stage 1823
`bankClassifier`. Salvage: none kept as-is from the superseded
batch1853-1860; delay idea rebuilt as dated criteria drift.

**Status: PARTIAL.** Threshold drift of one criterion; drift in
features, mandates or measurement, and who may move criteria
(Phases E/I), are open. Counts 0/2/10 unchanged. No
publish/merge/push.
-/

namespace InstitutionalAccessControl

/-- A classifier at a date: institution, mandate, date and the
versioned criteria then in force. -/
structure DatedClassifier where
  institution : Institution
  mandate : String
  time : Time
  criteria : ThresholdCriteria

/-- Classification by a dated classifier on the repayment
criterion. -/
def driftClassify (dc : DatedClassifier) (data : ActorData) :
    Classification :=
  classifyBy dc.criteria data

/-- Drift: same institution, later date, different criteria. -/
def ClassifierDrift (earlier later : DatedClassifier) : Prop :=
  earlier.institution = later.institution ∧
    earlier.time < later.time ∧
    earlier.criteria ≠ later.criteria

/-- Bank dated classifier at time 10, threshold 5. -/
def bankClassifierAt10 : DatedClassifier :=
  ⟨bank, "lending", 10, repaymentCriteriaV1⟩

/-- Bank dated classifier at time 20 after tightening, threshold
10 under rule version 2. -/
def bankClassifierAt20 : DatedClassifier :=
  ⟨bank, "lending", 20, repaymentCriteriaV2⟩

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): the
bank classifier drifted, and the drift alone reclassifies capable
data from eligible to ineligible with the data fixed -- while
Stage 1825's versioned classification of the canonical farmer
already differed by rule version on this path. The actor did not
change; the gate did. -/
theorem classifier_drift_canonical :
    ClassifierDrift bankClassifierAt10 bankClassifierAt20 ∧
      driftClassify bankClassifierAt10 capableData =
        Classification.eligible ∧
      driftClassify bankClassifierAt20 capableData =
        Classification.ineligible ∧
      classifyVersioned ruleV1 farmerData = Classification.eligible ∧
      classifyVersioned ruleV2 farmerData = Classification.ineligible :=
  ⟨⟨rfl, by decide, by decide⟩, by decide, by decide,
    versioned_classification_differs.1,
    versioned_classification_differs.2.1⟩

/-- Headline leg 2, drift monotonicity: eligibility under a
tightened (higher-threshold) dated classifier implies eligibility
under the earlier looser one, for any data -- Stage 1825
`threshold_mono` composed over dated classifiers. Tightening can
only remove eligibility, never create it. -/
theorem drift_tightening_mono (earlier later : DatedClassifier)
    (data : ActorData)
    (hthreshold : earlier.criteria.threshold ≤ later.criteria.threshold)
    (helig : driftClassify later data = Classification.eligible) :
    driftClassify earlier data = Classification.eligible :=
  threshold_mono hthreshold helig

/-- Headline leg 3, no drift no change: dated classifiers with
identical criteria classify every data identically, whatever their
dates. Classification change over time with fixed data is
therefore attributable to criteria drift (Stage 1856 attribution),
not to the passage of time itself. -/
theorem no_drift_same_classification (dc₁ dc₂ : DatedClassifier)
    (hcriteria : dc₁.criteria = dc₂.criteria) (data : ActorData) :
    driftClassify dc₁ data = driftClassify dc₂ data := by
  unfold driftClassify
  rw [hcriteria]

/-- Witness: drift applied -- same institution, same capable data,
eligible at time 10 and ineligible at time 20, with the farmer's
qualification classification untouched by the bank's drift. -/
theorem witness_1857 :
    ClassifierDrift bankClassifierAt10 bankClassifierAt20 ∧
      driftClassify bankClassifierAt10 capableData =
        Classification.eligible ∧
      driftClassify bankClassifierAt20 capableData =
        Classification.ineligible ∧
      employerClassifier.classify farmerData = Classification.eligible :=
  ⟨classifier_drift_canonical.1, classifier_drift_canonical.2.1,
    classifier_drift_canonical.2.2.1,
    modular_classification_differs.2.1⟩

/-- NEGATIVE (dropped hypothesis: tracking drift). Assume the
classifier fixed at its time-10 criteria and the time-20 outcome
is mispredicted: no single fixed classification of capable data
equals both the time-10 eligible and the time-20 ineligible
results. A static-classifier model cannot represent modulation.
Same model, one hypothesis dropped. -/
theorem fixed_classifier_NEGATIVE :
    driftClassify bankClassifierAt10 capableData =
        Classification.eligible ∧
      driftClassify bankClassifierAt20 capableData =
        Classification.ineligible ∧
      ¬ ∃ fixed : ActorData → Classification,
          fixed capableData = Classification.eligible ∧
            fixed capableData = Classification.ineligible := by
  refine ⟨classifier_drift_canonical.2.1,
    classifier_drift_canonical.2.2.1, ?_⟩
  rintro ⟨fixed, h10, h20⟩
  exact absurd (h10.symm.trans h20) (by decide)

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.classifier_drift_canonical
#print axioms InstitutionalAccessControl.drift_tightening_mono
#print axioms InstitutionalAccessControl.no_drift_same_classification
#print axioms InstitutionalAccessControl.witness_1857
#print axioms InstitutionalAccessControl.fixed_classifier_NEGATIVE
