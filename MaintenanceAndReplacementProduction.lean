/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EscReplacementAndDistribution

/-!
# Maintenance and replacement production (Stage 1532)

TEER roadmap 1517--1616, Stage 1532: `MaintenanceAndReplacementProduction`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `MaintenanceLedger` and `maintenanceTotal` / `maintenanceSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hlink_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `EscReplacementAndDistribution.topUp_bounds`)
* `witness_concrete` (concrete headline instance)

**Supplied:** maintenance inputs and free cash.
**Derived:** maintenance total, slack over due, NEGATIVE.


**Built on.** `EscReplacementAndDistribution.topUp_bounds`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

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

/-- NEGATIVE: same ledger, with `hlink` dropped. The top-up at free
cash `10` is `10` while the ledger total is `50`, and the headline
bound fails. -/
theorem hlink_drop_NEGATIVE :
    ¬ maintenanceTotal ⟨10, 10, 10, 10, 10, 40⟩ =
        EscReplacementAndDistribution.topUp 10 50 0 ∧
      ¬ maintenanceSlack ⟨10, 10, 10, 10, 10, 40⟩ ≤
        max 10 0 -
          (⟨10, 10, 10, 10, 10, 40⟩ : MaintenanceLedger).maintenanceDue := by
  refine ⟨by norm_num [maintenanceTotal,
    EscReplacementAndDistribution.topUp], ?_⟩
  norm_num [maintenanceSlack, maintenanceTotal]

theorem headline (a : MaintenanceLedger)
    (freeCash obligation reserve : ℝ)
    (hlink : maintenanceTotal a =
      EscReplacementAndDistribution.topUp freeCash obligation reserve) :
    maintenanceSlack a ≤ max freeCash 0 - a.maintenanceDue := by
  have h := EscReplacementAndDistribution.topUp_bounds freeCash obligation reserve
  unfold maintenanceSlack
  linarith [h.2.1]

theorem witness_concrete :
    maintenanceTotal ⟨10, 10, 10, 10, 10, 40⟩ =
        EscReplacementAndDistribution.topUp 50 50 0 ∧
      maintenanceSlack ⟨10, 10, 10, 10, 10, 40⟩ ≤
        max 50 0 -
          (⟨10, 10, 10, 10, 10, 40⟩ : MaintenanceLedger).maintenanceDue := by
  have hlink : maintenanceTotal ⟨10, 10, 10, 10, 10, 40⟩ =
      EscReplacementAndDistribution.topUp 50 50 0 := by
    norm_num [maintenanceTotal, EscReplacementAndDistribution.topUp]
  exact ⟨hlink, headline _ 50 50 0 hlink⟩

end

end MaintenanceAndReplacementProduction

#print axioms MaintenanceAndReplacementProduction.MaintenanceLedger
#print axioms MaintenanceAndReplacementProduction.maintenanceTotal
#print axioms MaintenanceAndReplacementProduction.maintenanceSlack
#print axioms MaintenanceAndReplacementProduction.total_eq
#print axioms MaintenanceAndReplacementProduction.slack_pos_iff
#print axioms MaintenanceAndReplacementProduction.slack_nonneg_of_due_le_total
#print axioms MaintenanceAndReplacementProduction.hlink_drop_NEGATIVE
#print axioms MaintenanceAndReplacementProduction.headline
#print axioms MaintenanceAndReplacementProduction.witness_concrete
