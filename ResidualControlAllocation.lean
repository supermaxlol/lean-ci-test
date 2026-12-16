/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ControlRights

/-!
# Residual control allocation (Stage 1539)

TEER roadmap 1517--1616, Stage 1539: `ResidualControlAllocation`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ControlLedger` and `controlTotal` / `controlSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hs_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `ControlRights.aligned_iff`)
* `witness_concrete` (concrete headline instance)

**Supplied:** control totals by channel.
**Derived:** control total, slack over accountability, NEGATIVE.


**Built on.** `ControlRights.aligned_iff`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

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

/-- NEGATIVE: same ledger, link and total positivity, with `hs`
dropped. A negative stake `s = -1/2` gives negative gain, and the
headline conclusion fails. -/
theorem hs_drop_NEGATIVE :
    ¬ 0 < (-1 / 2 : ℝ) ∧
      (50 : ℝ) = controlTotal ⟨10, 10, 10, 10, 10, 40⟩ ∧
      0 < controlTotal ⟨10, 10, 10, 10, 10, 40⟩ ∧
      ¬ 0 < ControlRights.gain (-1 / 2)
        (controlTotal ⟨10, 10, 10, 10, 10, 40⟩) 0 := by
  refine ⟨by norm_num, by norm_num [controlTotal],
    by norm_num [controlTotal], ?_⟩
  norm_num [controlTotal, ControlRights.gain]

theorem headline {s dV : ℝ} (a : ControlLedger) (hs : 0 < s)
    (hlink : dV = controlTotal a) (hpos : 0 < controlTotal a) :
    0 < ControlRights.gain s (controlTotal a) 0 := by
  rw [← hlink]
  exact (ControlRights.aligned_iff hs).mpr (hlink.symm ▸ hpos)

theorem witness_concrete :
    0 < (1 / 2 : ℝ) ∧
      (50 : ℝ) = controlTotal ⟨10, 10, 10, 10, 10, 40⟩ ∧
      0 < controlTotal ⟨10, 10, 10, 10, 10, 40⟩ ∧
      0 < ControlRights.gain (1 / 2)
        (controlTotal ⟨10, 10, 10, 10, 10, 40⟩) 0 := by
  have hs : 0 < (1 / 2 : ℝ) := by norm_num
  have hlink : (50 : ℝ) = controlTotal ⟨10, 10, 10, 10, 10, 40⟩ := by
    norm_num [controlTotal]
  have hpos : 0 < controlTotal ⟨10, 10, 10, 10, 10, 40⟩ := by
    norm_num [controlTotal]
  exact ⟨hs, hlink, hpos,
    headline (s := 1 / 2) (dV := 50) _ hs hlink hpos⟩

end

end ResidualControlAllocation

#print axioms ResidualControlAllocation.ControlLedger
#print axioms ResidualControlAllocation.controlTotal
#print axioms ResidualControlAllocation.controlSlack
#print axioms ResidualControlAllocation.total_eq
#print axioms ResidualControlAllocation.slack_pos_iff
#print axioms ResidualControlAllocation.slack_nonneg_of_due_le_total
#print axioms ResidualControlAllocation.hs_drop_NEGATIVE
#print axioms ResidualControlAllocation.headline
#print axioms ResidualControlAllocation.witness_concrete
