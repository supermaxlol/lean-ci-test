/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ObservationalPower1977
import InstitutionalDataBoundary1827

/-!
# Data access and surveillance (Stage 1978, Wave III)

Plan: access rights, monitoring systems and information asymmetry.
Surveillance reach is purpose-indexed: the bank's visible field set
for lending is exactly repayment/income/herd-ownership and excludes
health, while the health institution sees health only for health
care (Stages 1824/1827 composed, not redefined). Asymmetry is
therefore a proved relation among institution, field and purpose,
not a generic claim that one actor "has more data".

Overlap audit (exact): reuses Stage 1827 `CanAccess` /
`accessPolicy` / `data_boundary_no_cross_purpose` /
`boundary_drop_NEGATIVE`, Stage 1824 `DataField` / `Purpose` /
`allowedFields`, Stage 1977 `ObservesEvent`. `visibleFields` is
new: 1827 states the boundary propositionally; the enumerated
visible set per (institution, purpose) did not exist.

**Status: PARTIAL (conditional).** Policy is the stipulated 1827
list; enforcement, inference/proxy leakage, retention and consent
are OPEN (privacy constitution 1945–1952 composed at 1983).
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace EpistemicPower

open InstitutionalAccessControl

/-- Every data field in the Stage 1824 ontology. -/
def allFields : List DataField :=
  [DataField.repayment, DataField.qualification, DataField.health,
   DataField.income, DataField.herdOwnership]

/-- Fields `inst` may see for `purpose`, enumerated from the
Stage 1827 access policy. -/
def visibleFields (inst : Institution) (purpose : Purpose) :
    List DataField :=
  allFields.filter (fun f => decide (CanAccess inst f purpose))

/-- Surveillance reach for one purpose: count of visible fields.
A count within one purpose, never summed across purposes into a
total-power score (plan Part III.5). -/
def surveillanceReach (inst : Institution) (purpose : Purpose) :
    Nat :=
  (visibleFields inst purpose).length

/-- Headline (PARTIAL as a stage, proved in-model): the bank's
lending view is exactly the three lending fields and excludes
health; the health institution's health-care view is health alone
and its lending view is empty; reach is asymmetric by purpose.
Stage 1827's boundary theorem is composed, not restated as new. -/
theorem dataAccessAndSurveillance1978_PARTIAL :
    visibleFields bank Purpose.lending =
        [DataField.repayment, DataField.income,
         DataField.herdOwnership] ∧
      DataField.health ∉ visibleFields bank Purpose.lending ∧
      visibleFields healthInst Purpose.healthCare =
        [DataField.health] ∧
      visibleFields healthInst Purpose.lending = [] ∧
      surveillanceReach bank Purpose.lending = 3 ∧
      ¬ CanAccess bank DataField.health Purpose.lending := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact data_boundary_no_cross_purpose.1

/-- Witness (Test A): authorised sharing is explicit and bounded —
registry and bank both see herd ownership for their own purposes
(Stage 1827 witness), and the registry additionally observes the
underlying event (Stage 1977): access and observation are
different legs. -/
theorem witness_1978 :
    CanAccess registry DataField.herdOwnership
        Purpose.ownershipRecognition ∧
      CanAccess bank DataField.herdOwnership Purpose.lending ∧
      ObservesEvent [canonicalObservation] registry herdEvent ∧
      ¬ ObservesEvent [canonicalObservation] bank herdEvent :=
  ⟨witness_1827.1, witness_1827.2.1,
    observationalPower1977_PARTIAL.1,
    observationalPower1977_PARTIAL.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: the data boundary).
Under permissive access the bank may use health data for lending
and the unprojected classification flips on health alone
(Stages 1824/1827 composed): surveillance without purpose
binding is exactly the failure the boundary prevents. -/
theorem surveillance_boundary_drop_NEGATIVE :
    CanAccessPermissive bank DataField.health Purpose.lending ∧
      ¬ CanAccess bank DataField.health Purpose.lending ∧
      laxLendingClassify farmerData = Classification.eligible ∧
      laxLendingClassify { farmerData with health := 0 } =
        Classification.ineligible :=
  boundary_drop_NEGATIVE

/-- Hollow audit (Test D): the same field, same institution,
different purpose flips access; visibility is a relation, not a
field of the data or the institution. -/
theorem visibility_not_a_field_hollow :
    CanAccess healthInst DataField.health Purpose.healthCare ∧
      ¬ CanAccess healthInst DataField.health Purpose.lending ∧
      visibleFields healthInst Purpose.healthCare ≠
        visibleFields healthInst Purpose.lending :=
  ⟨data_boundary_no_cross_purpose.2.2.1,
    data_boundary_no_cross_purpose.2.2.2.1, by decide⟩

end EpistemicPower

#print axioms EpistemicPower.dataAccessAndSurveillance1978_PARTIAL
#print axioms EpistemicPower.witness_1978
#print axioms EpistemicPower.surveillance_boundary_drop_NEGATIVE
#print axioms EpistemicPower.visibility_not_a_field_hollow
