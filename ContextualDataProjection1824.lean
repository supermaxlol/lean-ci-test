/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import ModularClassification1823

/-!
# Contextual data projection: information restricted by purpose (Stage 1824)

Plan objective (Phase B): restrict which information an institution can
use for a specified purpose. Each classifier operates on a projection of
the actor's data containing only the fields its purpose allows; fields
outside the projection cannot influence the classification, proved as
invariance under changes to unauthorised fields. Health data changing
does not change the lending projection or the lending classification.

Headline: agreement on purpose-allowed fields implies equal projections
(general), and on the common path health/qualification changes leave the
lending classification unchanged while repayment changes move it.

Composition (exact): Stage 1823 `bankClassify` / `farmerData` (projected
lending classification agrees with the bank classifier on canonical data);
Stage 1818 `witness_1818` referred leg (health-scope evidence at an
ownership gate is referred, not used). Salvage: the authorised-set
invariance idea of the superseded `GateEvidencePort1825`, rebuilt here as
purpose projection per remap; no code kept as-is.

**Status: PARTIAL.** Projection is by field presence; inference from
allowed fields to disallowed attributes (proxy leakage) is not modelled.
Counts 0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Data fields an institution might hold about an actor. -/
inductive DataField where
  | repayment
  | qualification
  | health
  | income
  | herdOwnership
  deriving DecidableEq, Repr

/-- Purposes for which data may be used. Purpose is part of the access
relation (Stage 1827), not an afterthought. -/
inductive Purpose where
  | lending
  | employment
  | healthCare
  | ownershipRecognition
  deriving DecidableEq, Repr

/-- Fields allowed per purpose. Lending: repayment, income, herd
ownership -- not health, not qualification. Employment: qualification.
Health care: health. Ownership recognition: herd ownership. -/
def allowedFields : Purpose → List DataField
  | Purpose.lending =>
      [DataField.repayment, DataField.income, DataField.herdOwnership]
  | Purpose.employment => [DataField.qualification]
  | Purpose.healthCare => [DataField.health]
  | Purpose.ownershipRecognition => [DataField.herdOwnership]

/-- Projected data: only allowed fields are present; the rest are absent
(`none`), not merely unexamined. -/
structure ProjectedData where
  repayment : Option Nat
  qualification : Option Nat
  health : Option Nat
  income : Option Nat
  herdQuantity : Option Nat
  deriving DecidableEq, Repr

/-- Project full actor data to a purpose's allowed fields. -/
def project (purpose : Purpose) (d : ActorData) : ProjectedData :=
  match purpose with
  | Purpose.lending => ⟨some d.repayment, none, none, some d.income,
      some d.herdQuantity⟩
  | Purpose.employment => ⟨none, some d.qualification, none, none, none⟩
  | Purpose.healthCare => ⟨none, none, some d.health, none, none⟩
  | Purpose.ownershipRecognition => ⟨none, none, none, none,
      some d.herdQuantity⟩

/-- Lending classification from the projection alone. Absent repayment
data is `review`, not a guessed score. -/
def lendingClassifyProjected (p : ProjectedData) : Classification :=
  match p.repayment with
  | some r => if 5 ≤ r then Classification.eligible
      else Classification.ineligible
  | none => Classification.review

/-- Headline leg 1 (PARTIAL as a stage, proved in-model): the lending
projection depends only on lending-allowed fields. Data agreeing on
repayment, income and herd quantity project identically, whatever their
health and qualification values. -/
theorem lending_projection_invariant {d₁ d₂ : ActorData}
    (hrep : d₁.repayment = d₂.repayment)
    (hinc : d₁.income = d₂.income)
    (hherd : d₁.herdQuantity = d₂.herdQuantity) :
    project Purpose.lending d₁ = project Purpose.lending d₂ := by
  simp [project, hrep, hinc, hherd]

/-- Headline leg 2: classification through the projection is invariant
under unauthorised-field changes, and agrees with Stage 1823's bank
classifier on the canonical data. -/
theorem lending_classification_health_invariant (d : ActorData)
    (health' qualification' : Nat) :
    lendingClassifyProjected
        (project Purpose.lending
          { d with health := health', qualification := qualification' }) =
      lendingClassifyProjected (project Purpose.lending d) := by
  have h := lending_projection_invariant
    (d₁ := { d with health := health', qualification := qualification' })
    (d₂ := d) rfl rfl rfl
  rw [h]

/-- Witness: on the common path the projected lending classification
matches the bank classifier (ineligible), health and qualification
changes do not move it, a repayment change does, and health-scope
evidence at the ownership gate is referred rather than used (Stage 1818). -/
theorem witness_1824 :
    lendingClassifyProjected (project Purpose.lending farmerData) =
        bankClassifier.classify farmerData ∧
      lendingClassifyProjected
          (project Purpose.lending { farmerData with health := 9 }) =
        Classification.ineligible ∧
      lendingClassifyProjected
          (project Purpose.lending { farmerData with repayment := 7 }) =
        Classification.eligible ∧
      DataField.health ∉ allowedFields Purpose.lending ∧
      (evaluate recognitionGateSpec herdClaim
        { canonicalEvidence with scope := EvidenceScope.health } [] 10).outcome
          = GateOutcome.referred :=
  ⟨by decide, by decide, by decide, by decide, witness_1818.2.2.2.2⟩

/-- Lax lending classification without projection: health leaks into the
lending judgement through a combined figure. -/
def laxLendingClassify (d : ActorData) : Classification :=
  if 5 ≤ d.repayment + d.health then Classification.eligible
  else Classification.ineligible

/-- NEGATIVE (dropped hypothesis: purpose projection). Without the
projection, changing only the farmer's health flips the lending
classification on the same model, while the projected classification is
unchanged: cross-purpose data use is exactly what the projection
prevents. -/
theorem projection_drop_NEGATIVE :
    laxLendingClassify farmerData = Classification.eligible ∧
      laxLendingClassify { farmerData with health := 0 } =
        Classification.ineligible ∧
      lendingClassifyProjected
          (project Purpose.lending { farmerData with health := 0 }) =
        lendingClassifyProjected (project Purpose.lending farmerData) :=
  ⟨by decide, by decide, lending_classification_health_invariant farmerData 0 8⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.lending_projection_invariant
#print axioms InstitutionalAccessControl.lending_classification_health_invariant
#print axioms InstitutionalAccessControl.witness_1824
#print axioms InstitutionalAccessControl.projection_drop_NEGATIVE
