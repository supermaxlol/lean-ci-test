/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SelfReproduction

/-!
# Physical reproduction existence (bridge) (Stage 1535)

TEER roadmap 1517--1616, Stage 1535: `PhysicalReproductionExistence`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ReproductionLedger` and `reproductionTotal` / `reproductionSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** reproduction quantities.
**Derived:** reproduction total, slack over due, NEGATIVE.

**Built on.** `SelfReproduction.one_good_stock`; bridge, Leontief existence cited in audit, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim existence survives financial or institutional failure. Witness numbers are stated numbers, not measurements.
-/

namespace PhysicalReproductionExistence

noncomputable section

structure ReproductionLedger where
  /-- output produced. -/
  outputProduced : ℝ
  /-- inputs consumed. -/
  inputsConsumed : ℝ
  /-- stock maintained. -/
  stockMaintained : ℝ
  /-- consumption delivered. -/
  consumptionDelivered : ℝ
  /-- surplus carried. -/
  surplusCarried : ℝ
  /-- reproduction due. -/
  reproductionDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def reproductionTotal (a : ReproductionLedger) : ℝ :=
  a.outputProduced + a.inputsConsumed + a.stockMaintained + a.consumptionDelivered + a.surplusCarried

/-- Aggregate minus the final due quantity. -/
def reproductionSlack (a : ReproductionLedger) : ℝ :=
  reproductionTotal a - a.reproductionDue

theorem total_eq (a : ReproductionLedger) :
    reproductionTotal a = a.outputProduced + a.inputsConsumed + a.stockMaintained + a.consumptionDelivered + a.surplusCarried := rfl

theorem slack_pos_iff (a : ReproductionLedger) :
    0 < reproductionSlack a ↔ a.reproductionDue < reproductionTotal a := by
  unfold reproductionSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : ReproductionLedger)
    (h : a.reproductionDue ≤ reproductionTotal a) : 0 ≤ reproductionSlack a := by
  unfold reproductionSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < reproductionTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ reproductionSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [reproductionTotal, reproductionSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    8 / (1 - 1 / 2 : ℝ) = 1 / 2 * (8 / (1 - 1 / 2)) + 8 :=
  SelfReproduction.one_good_stock (by norm_num)

theorem headline (a : ReproductionLedger) (h : a.reproductionDue < reproductionTotal a) :
    0 < reproductionSlack a ∧ 8 / (1 - 1 / 2 : ℝ) = 1 / 2 * (8 / (1 - 1 / 2)) + 8 :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < reproductionSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ reproductionSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [reproductionTotal, reproductionSlack]; norm_num

end

end PhysicalReproductionExistence

#print axioms PhysicalReproductionExistence.ReproductionLedger
#print axioms PhysicalReproductionExistence.reproductionTotal
#print axioms PhysicalReproductionExistence.reproductionSlack
#print axioms PhysicalReproductionExistence.total_eq
#print axioms PhysicalReproductionExistence.slack_pos_iff
#print axioms PhysicalReproductionExistence.slack_nonneg_of_due_le_total
#print axioms PhysicalReproductionExistence.positive_total_negative_slack_NEGATIVE
#print axioms PhysicalReproductionExistence.cited_leg
#print axioms PhysicalReproductionExistence.headline
#print axioms PhysicalReproductionExistence.witness_concrete
