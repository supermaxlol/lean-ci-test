/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompetitionAndInteroperabilityPower2026

/-!
# Public information and data rights (Stage 2027, Wave IX)

Plan: access, purpose limitation and information rights. Two
distinct legs, never identified: public-information disclosure
(Stage 1870 recorded spend -- a record exists) and data rights
(Stages 1824/1827/1978 -- who may see which field for which
purpose). Disclosure alone changed no influence weight in 1870;
data rights bound surveillance reach by purpose in 1978. L8
seven questions in `dataRightsAudit`.

Overlap audit (exact): reuses Stage 1978 `visibleFields`,
`surveillanceReach`, `dataAccessAndSurveillance1978_PARTIAL`;
Stage 1827 `CanAccess`, `data_boundary_no_cross_purpose`;
Stage 1870 `recordedSpend`, `disclosure_no_weight_effect`;
Stage 1824 projection invariance through the 1827 boundary
theorem. Stages 1945/1946 privacy-by-default/purpose-limited
processing and 1950 independent audit are the credential form,
bridged in the overlap audit, not duplicated. `DataRight` is
new: a claimed field set checked against the 1827 policy.

**Status: PARTIAL (conditional).** Policy arithmetic in-model;
real disclosure regimes, data quality and enforcement OPEN.
Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace CountervailingPower

open InstitutionalAccessControl SocialTemporalPower
  InstitutionalPower PowerArchitecture EpistemicPower

/-- A data right as claimed: holder, fields, purpose. -/
structure DataRight where
  holder : Institution
  fields : List DataField
  purpose : Purpose
  deriving DecidableEq, Repr

/-- One claimed field checked against the Stage 1827 policy. -/
def fieldAccessible (r : DataRight) (f : DataField) : Bool :=
  decide (CanAccess r.holder f r.purpose)

/-- The right is respected exactly when every claimed field is
accessible to the holder for that purpose under Stage 1827. -/
def DataRightRespected (r : DataRight) : Prop :=
  r.fields.all (fieldAccessible r) = true

instance (r : DataRight) : Decidable (DataRightRespected r) :=
  inferInstanceAs (Decidable (r.fields.all (fieldAccessible r)
    = true))

/-- Canonical: bank's three lending fields for lending. -/
def canonicalDataRight : DataRight :=
  ⟨bank, [DataField.repayment, DataField.income,
    DataField.herdOwnership], Purpose.lending⟩

/-- L8 audit: constrains observational power, bank loses
unbounded data access, farmer/registry route gains, no shift,
no new bottleneck, capturable, challengeable. -/
def dataRightsAudit : InterventionAudit :=
  ⟨PowerDomain.observational, bank, registry,
    true, none, false, true, true⟩

/-- A respected right's fields are all visible fields (1978),
generally: rights and visibility are the same policy read two
ways, proved field by field. -/
theorem respected_fields_visible (r : DataRight)
    (h : DataRightRespected r) (f : DataField) (hf : f ∈ r.fields) :
    CanAccess r.holder f r.purpose := by
  unfold DataRightRespected at h
  rw [List.all_eq_true] at h
  have hfield := h f hf
  unfold fieldAccessible at hfield
  simpa using hfield

/-- Headline (PARTIAL as a stage, proved in-model): canonical
right respected, health excluded from the bank's lending view
(1978), surveillance reach 3, disclosure records spend 10
without changing weight (1870), L8 audit passes. -/
theorem publicInformationAndDataRights2027_canonical_check_PARTIAL :
    DataRightRespected canonicalDataRight ∧
      DataField.health ∉ visibleFields bank Purpose.lending ∧
      surveillanceReach bank Purpose.lending = 3 ∧
      recordedSpend L8Intervention.disclosure 10 = 10 ∧
      intervenedWeight bankResources 10
          L8Intervention.disclosure =
        intervenedWeight bankResources 10 L8Intervention.none ∧
      L8AuditPasses dataRightsAudit :=
  ⟨by decide, dataAccessAndSurveillance1978_PARTIAL.2.1,
    dataAccessAndSurveillance1978_PARTIAL.2.2.2.2.1, rfl,
    (disclosure_no_weight_effect bankResources 10).1,
    by decide⟩

/-- Witness (Test A): headline applied fieldwise -- herd
ownership accessible for lending, health not, competition leg
composed on the same path. -/
theorem witness_2027 :
    CanAccess bank DataField.herdOwnership Purpose.lending ∧
      ¬ CanAccess bank DataField.health Purpose.lending ∧
      EffectiveCompetition canonicalProviders ∧
      dataRightsAudit.constrained = PowerDomain.observational :=
  ⟨respected_fields_visible canonicalDataRight
      publicInformationAndDataRights2027_canonical_check_PARTIAL.1
      DataField.herdOwnership (by decide),
    data_boundary_no_cross_purpose.1,
    competitionAndInteroperabilityPower2026_canonical_check_PARTIAL.1, rfl⟩

/-- NEGATIVE (Test B, dropped hypothesis: purpose limitation).
Claim health for lending and the right is not respected; the
health institution's lending view is empty (1978); disclosure
with no data right leaves weight at the uncapped 25 (1870) --
public information alone is not a data right. -/
theorem data_rights_leg_drop_NEGATIVE :
    ¬ DataRightRespected ⟨bank, [DataField.health],
        Purpose.lending⟩ ∧
      visibleFields healthInst Purpose.lending = [] ∧
      intervenedWeight bankResources 10
          L8Intervention.disclosure = 25 ∧
      ¬ L8AuditPasses ⟨PowerDomain.observational, bank, registry,
          false, none, false, true, true⟩ :=
  ⟨by decide, dataAccessAndSurveillance1978_PARTIAL.2.2.2.1,
    l8InstitutionalInterventions1870_PARTIAL.2.2.2.1, by decide⟩

/-- Hollow audit (Test D): respectedness flips with the field
list and with the purpose alone, holder fixed. -/
theorem data_rights_not_supplied_hollow :
    DataRightRespected canonicalDataRight ∧
      ¬ DataRightRespected ⟨bank, [DataField.health],
          Purpose.lending⟩ ∧
      ¬ DataRightRespected ⟨bank, [DataField.repayment],
          Purpose.healthCare⟩ :=
  ⟨publicInformationAndDataRights2027_canonical_check_PARTIAL.1,
    data_rights_leg_drop_NEGATIVE.1, by decide⟩

end CountervailingPower

/-- General headline (Stage 2027, hollow-headline fix): quantified
statement proved by applying the in-file general lemma. The closed
canonical conjunction is retained as `publicInformationAndDataRights2027_canonical_check_PARTIAL`;
canonical values and composition legs stay there. PARTIAL: the
general statement is narrower than the canonical conjunction. -/
theorem publicInformationAndDataRights2027_PARTIAL (r : DataRight)
    (h : DataRightRespected r) (f : DataField) (hf : f ∈ r.fields) :
    CanAccess r.holder f r.purpose :=
  respected_fields_visible r h f hf

#print axioms CountervailingPower.respected_fields_visible
#print axioms CountervailingPower.publicInformationAndDataRights2027_canonical_check_PARTIAL
#print axioms CountervailingPower.publicInformationAndDataRights2027_PARTIAL
#print axioms CountervailingPower.witness_2027
#print axioms CountervailingPower.data_rights_leg_drop_NEGATIVE
#print axioms CountervailingPower.data_rights_not_supplied_hollow
