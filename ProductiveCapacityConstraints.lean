/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CapacityReplacement

/-!
# Productive capacity constraints (Stage 1529)

TEER roadmap 1517--1616, Stage 1529: `ProductiveCapacityConstraints`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `CapacityLedger` and `capacityTotal` / `capacitySlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** capacity totals by constraint.
**Derived:** capacity total, slack over demand, NEGATIVE.

**Built on.** `CapacityReplacement.no_replacement_decays`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim constraints bind in any real plant. Witness numbers are stated numbers, not measurements.
-/

namespace ProductiveCapacityConstraints

noncomputable section

structure CapacityLedger where
  /-- installed capacity. -/
  installedCapacity : ℝ
  /-- utilised capacity. -/
  utilisedCapacity : ℝ
  /-- labour capacity. -/
  labourCapacity : ℝ
  /-- energy capacity. -/
  energyCapacity : ℝ
  /-- maintenance capacity. -/
  maintenanceCapacity : ℝ
  /-- demand due. -/
  demandDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def capacityTotal (a : CapacityLedger) : ℝ :=
  a.installedCapacity + a.utilisedCapacity + a.labourCapacity + a.energyCapacity + a.maintenanceCapacity

/-- Aggregate minus the final due quantity. -/
def capacitySlack (a : CapacityLedger) : ℝ :=
  capacityTotal a - a.demandDue

theorem total_eq (a : CapacityLedger) :
    capacityTotal a = a.installedCapacity + a.utilisedCapacity + a.labourCapacity + a.energyCapacity + a.maintenanceCapacity := rfl

theorem slack_pos_iff (a : CapacityLedger) :
    0 < capacitySlack a ↔ a.demandDue < capacityTotal a := by
  unfold capacitySlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : CapacityLedger)
    (h : a.demandDue ≤ capacityTotal a) : 0 ≤ capacitySlack a := by
  unfold capacitySlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < capacityTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ capacitySlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [capacityTotal, capacitySlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    CapacityReplacement.K (1 / 10) 0 100 (2 + 1) < CapacityReplacement.K (1 / 10) 0 100 2 :=
  CapacityReplacement.no_replacement_decays (by norm_num) (by norm_num) (by norm_num) 2

theorem headline (a : CapacityLedger) (h : a.demandDue < capacityTotal a) :
    0 < capacitySlack a ∧ CapacityReplacement.K (1 / 10) 0 100 (2 + 1) < CapacityReplacement.K (1 / 10) 0 100 2 :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < capacitySlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ capacitySlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [capacityTotal, capacitySlack]; norm_num

end

end ProductiveCapacityConstraints

#print axioms ProductiveCapacityConstraints.CapacityLedger
#print axioms ProductiveCapacityConstraints.capacityTotal
#print axioms ProductiveCapacityConstraints.capacitySlack
#print axioms ProductiveCapacityConstraints.total_eq
#print axioms ProductiveCapacityConstraints.slack_pos_iff
#print axioms ProductiveCapacityConstraints.slack_nonneg_of_due_le_total
#print axioms ProductiveCapacityConstraints.positive_total_negative_slack_NEGATIVE
#print axioms ProductiveCapacityConstraints.cited_leg
#print axioms ProductiveCapacityConstraints.headline
#print axioms ProductiveCapacityConstraints.witness_concrete
