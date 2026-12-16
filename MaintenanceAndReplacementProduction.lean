/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EscReplacementAndDistribution

/-!
# Maintenance and replacement production (Stage 1532)

TEER roadmap 1517--1616, Stage 1532: `MaintenanceAndReplacementProduction`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `MaintenanceLedger` and `maintenanceTotal` / `maintenanceSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** maintenance inputs and free cash.
**Derived:** maintenance total, slack over due, NEGATIVE.

**Built on.** `EscReplacementAndDistribution.topUp_bounds`; ESC cited, not redefined, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim maintenance is funded in practice; funding is the cited bound. Witness numbers are stated numbers, not measurements.
-/

namespace MaintenanceAndReplacementProduction

noncomputable section

structure MaintenanceLedger where
  /-- maintenance labour. -/
  maintenanceLabour : ℝ
  /-- spare parts produced. -/
  spareParts : ℝ
  /-- replacement goods produced. -/
  replacementGoods : ℝ
  /-- inspection services. -/
  inspectionServices : ℝ
  /-- free cash available. -/
  freeCash : ℝ
  /-- maintenance due. -/
  maintenanceDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def maintenanceTotal (a : MaintenanceLedger) : ℝ :=
  a.maintenanceLabour + a.spareParts + a.replacementGoods + a.inspectionServices + a.freeCash

/-- Aggregate minus the final due quantity. -/
def maintenanceSlack (a : MaintenanceLedger) : ℝ :=
  maintenanceTotal a - a.maintenanceDue

theorem total_eq (a : MaintenanceLedger) :
    maintenanceTotal a = a.maintenanceLabour + a.spareParts + a.replacementGoods + a.inspectionServices + a.freeCash := rfl

theorem slack_pos_iff (a : MaintenanceLedger) :
    0 < maintenanceSlack a ↔ a.maintenanceDue < maintenanceTotal a := by
  unfold maintenanceSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : MaintenanceLedger)
    (h : a.maintenanceDue ≤ maintenanceTotal a) : 0 ≤ maintenanceSlack a := by
  unfold maintenanceSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < maintenanceTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ maintenanceSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [maintenanceTotal, maintenanceSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    0 ≤ EscReplacementAndDistribution.topUp 5 8 3 :=
  (EscReplacementAndDistribution.topUp_bounds 5 8 3).1

theorem headline (a : MaintenanceLedger) (h : a.maintenanceDue < maintenanceTotal a) :
    0 < maintenanceSlack a ∧ 0 ≤ EscReplacementAndDistribution.topUp 5 8 3 :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < maintenanceSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ maintenanceSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [maintenanceTotal, maintenanceSlack]; norm_num

end

end MaintenanceAndReplacementProduction

#print axioms MaintenanceAndReplacementProduction.MaintenanceLedger
#print axioms MaintenanceAndReplacementProduction.maintenanceTotal
#print axioms MaintenanceAndReplacementProduction.maintenanceSlack
#print axioms MaintenanceAndReplacementProduction.total_eq
#print axioms MaintenanceAndReplacementProduction.slack_pos_iff
#print axioms MaintenanceAndReplacementProduction.slack_nonneg_of_due_le_total
#print axioms MaintenanceAndReplacementProduction.positive_total_negative_slack_NEGATIVE
#print axioms MaintenanceAndReplacementProduction.cited_leg
#print axioms MaintenanceAndReplacementProduction.headline
#print axioms MaintenanceAndReplacementProduction.witness_concrete
