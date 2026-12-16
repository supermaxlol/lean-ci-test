/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ControlRights

/-!
# Residual control allocation (Stage 1539)

TEER roadmap 1517--1616, Stage 1539: `ResidualControlAllocation`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ControlLedger` and `controlTotal` / `controlSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** control totals by channel.
**Derived:** control total, slack over accountability, NEGATIVE.

**Built on.** `ControlRights.aligned_iff`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** legal ownership is not effective control; that wedge is the point. Witness numbers are stated numbers, not measurements.
-/

namespace ResidualControlAllocation

noncomputable section

structure ControlLedger where
  /-- legal ownership share. -/
  legalOwnership : ℝ
  /-- board control share. -/
  boardControl : ℝ
  /-- managerial control share. -/
  managerialControl : ℝ
  /-- veto rights. -/
  vetoRights : ℝ
  /-- residual decisions held. -/
  residualDecisions : ℝ
  /-- accountability due. -/
  accountabilityDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def controlTotal (a : ControlLedger) : ℝ :=
  a.legalOwnership + a.boardControl + a.managerialControl + a.vetoRights + a.residualDecisions

/-- Aggregate minus the final due quantity. -/
def controlSlack (a : ControlLedger) : ℝ :=
  controlTotal a - a.accountabilityDue

theorem total_eq (a : ControlLedger) :
    controlTotal a = a.legalOwnership + a.boardControl + a.managerialControl + a.vetoRights + a.residualDecisions := rfl

theorem slack_pos_iff (a : ControlLedger) :
    0 < controlSlack a ↔ a.accountabilityDue < controlTotal a := by
  unfold controlSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : ControlLedger)
    (h : a.accountabilityDue ≤ controlTotal a) : 0 ≤ controlSlack a := by
  unfold controlSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < controlTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ controlSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [controlTotal, controlSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    0 < ControlRights.gain (1 / 4) 8 0 ↔ 0 < (8 : ℝ) :=
  ControlRights.aligned_iff (by norm_num)

theorem headline (a : ControlLedger) (h : a.accountabilityDue < controlTotal a) :
    0 < controlSlack a ∧ (0 < ControlRights.gain (1 / 4) 8 0 ↔ 0 < (8 : ℝ)) :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < controlSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ controlSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [controlTotal, controlSlack]; norm_num

end

end ResidualControlAllocation

#print axioms ResidualControlAllocation.ControlLedger
#print axioms ResidualControlAllocation.controlTotal
#print axioms ResidualControlAllocation.controlSlack
#print axioms ResidualControlAllocation.total_eq
#print axioms ResidualControlAllocation.slack_pos_iff
#print axioms ResidualControlAllocation.slack_nonneg_of_due_le_total
#print axioms ResidualControlAllocation.positive_total_negative_slack_NEGATIVE
#print axioms ResidualControlAllocation.cited_leg
#print axioms ResidualControlAllocation.headline
#print axioms ResidualControlAllocation.witness_concrete
