/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/

import ClassificationCorrectness1826

/-!
# Institutional data boundary: authorised access, no cross-purpose reuse
(Stage 1827)

Plan objective (Phase B): model authorised information sharing and
prohibited cross-purpose reuse through `CanAccess(I, D, Purpose)`. A bank
must not import a health classification into lending merely because the
information exists elsewhere. Representations of the same individual are
partial and context-specific (the dividual): each institution accesses
named fields for named purposes, sharing is an explicit policy entry, and
classification through the Stage 1824 projection cannot be moved by data
outside the boundary.

Headline: the bank cannot access health data for lending (nor for any
purpose in the policy), the health institution can access health data for
health care only, herd-ownership sharing between registry and bank is
explicit while employer access to it is not granted, and lending
classification is invariant under health changes.

Composition (exact): Stage 1824 `lending_classification_health_invariant`,
`projection_drop_NEGATIVE`, `allowedFields`; Stage 1818 `witness_1818`
health-scope referral. Salvage: authorised-set invariance idea of the
superseded `GateEvidencePort1825` via Stage 1824; the superseded 1827
file (finance access) renames to 1817 support per remap.

**Status: PARTIAL.** Policy is a stipulated list; who sets it, consent,
inference/proxy leakage and enforcement are not established. Counts
0/2/10 unchanged.
-/

namespace InstitutionalAccessControl

/-- Canonical health institution, distinct from registry, bank, verifier,
employer. -/
def healthInst : Institution := ⟨5⟩

/-- Authorised access policy: explicit (institution, field, purpose)
entries. Absence from the list is prohibition, not silence. -/
def accessPolicy : List (Institution × DataField × Purpose) :=
  [(bank, DataField.repayment, Purpose.lending),
   (bank, DataField.income, Purpose.lending),
   (bank, DataField.herdOwnership, Purpose.lending),
   (employer, DataField.qualification, Purpose.employment),
   (healthInst, DataField.health, Purpose.healthCare),
   (registry, DataField.herdOwnership, Purpose.ownershipRecognition)]

/-- `CanAccess(I, D, Purpose)`: institution `I` may access data field `D`
for the stated purpose, by explicit policy entry. -/
def CanAccess (inst : Institution) (field : DataField)
    (purpose : Purpose) : Prop :=
  (inst, field, purpose) ∈ accessPolicy

instance (inst : Institution) (field : DataField) (purpose : Purpose) :
    Decidable (CanAccess inst field purpose) := by
  unfold CanAccess; infer_instance

/-- Headline (PARTIAL as a stage, proved in-model): no unauthorised
cross-purpose reuse. The bank has no health access for lending; health
access exists only for the health institution for health care; the
employer has no herd-ownership access; and lending classification
through the projection is invariant under health changes (Stage 1824),
so data outside the boundary cannot move the decision. -/
theorem data_boundary_no_cross_purpose :
    ¬ CanAccess bank DataField.health Purpose.lending ∧
      ¬ CanAccess bank DataField.health Purpose.healthCare ∧
      CanAccess healthInst DataField.health Purpose.healthCare ∧
      ¬ CanAccess healthInst DataField.health Purpose.lending ∧
      ¬ CanAccess employer DataField.herdOwnership Purpose.employment ∧
      DataField.health ∉ allowedFields Purpose.lending ∧
      lendingClassifyProjected
          (project Purpose.lending { farmerData with health := 9 }) =
        lendingClassifyProjected (project Purpose.lending farmerData) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  exact lending_classification_health_invariant farmerData 9 8

/-- Witness: authorised sharing is explicit. Registry and bank both have
herd-ownership access, for their own named purposes; that sharing does
not extend to the employer, and health-scope evidence at the ownership
gate is referred rather than consumed (Stage 1818). -/
theorem witness_1827 :
    CanAccess registry DataField.herdOwnership
        Purpose.ownershipRecognition ∧
      CanAccess bank DataField.herdOwnership Purpose.lending ∧
      ¬ CanAccess employer DataField.herdOwnership Purpose.lending ∧
      (evaluate recognitionGateSpec herdClaim
        { canonicalEvidence with scope := EvidenceScope.health } [] 10).outcome
          = GateOutcome.referred :=
  ⟨by decide, by decide, by decide, witness_1818.2.2.2.2⟩

/-- Permissive access with the boundary dropped: everything accessible
for every purpose. -/
def CanAccessPermissive (_inst : Institution) (_field : DataField)
    (_purpose : Purpose) : Prop := True

/-- NEGATIVE (dropped hypothesis: the data boundary). Under permissive
access the bank may use health data for lending, and the unprojected
lending classification flips on a health change alone (Stage 1824
`projection_drop_NEGATIVE`) on the same model: the boundary is what
prevents health status from becoming a lending criterion by default. -/
theorem boundary_drop_NEGATIVE :
    CanAccessPermissive bank DataField.health Purpose.lending ∧
      ¬ CanAccess bank DataField.health Purpose.lending ∧
      laxLendingClassify farmerData = Classification.eligible ∧
      laxLendingClassify { farmerData with health := 0 } =
        Classification.ineligible :=
  ⟨trivial, data_boundary_no_cross_purpose.1,
    projection_drop_NEGATIVE.1, projection_drop_NEGATIVE.2.1⟩

end InstitutionalAccessControl

#print axioms InstitutionalAccessControl.data_boundary_no_cross_purpose
#print axioms InstitutionalAccessControl.witness_1827
#print axioms InstitutionalAccessControl.boundary_drop_NEGATIVE
