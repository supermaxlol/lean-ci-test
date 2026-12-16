/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SelfReproduction

/-!
# Material balance (bridge) (Stage 1530)

TEER roadmap 1517--1616, Stage 1530: `MaterialBalanceEquilibrium`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `BalanceLedger` and `balanceTotal` / `balanceSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** gross outputs and uses.
**Derived:** balance total, slack over material due, NEGATIVE.

**Built on.** `SelfReproduction.one_good_stock`; bridge, network balance cited in audit, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim balance holds at market prices. Witness numbers are stated numbers, not measurements.
-/

namespace MaterialBalanceEquilibrium

noncomputable section

structure BalanceLedger where
  /-- gross capital-goods output. -/
  grossCapitalOutput : ℝ
  /-- gross consumption output. -/
  grossConsumptionOutput : ℝ
  /-- intermediate use. -/
  intermediateUse : ℝ
  /-- replacement use. -/
  replacementUse : ℝ
  /-- final use. -/
  finalUse : ℝ
  /-- material due. -/
  materialDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def balanceTotal (a : BalanceLedger) : ℝ :=
  a.grossCapitalOutput + a.grossConsumptionOutput + a.intermediateUse + a.replacementUse + a.finalUse

/-- Aggregate minus the final due quantity. -/
def balanceSlack (a : BalanceLedger) : ℝ :=
  balanceTotal a - a.materialDue

theorem total_eq (a : BalanceLedger) :
    balanceTotal a = a.grossCapitalOutput + a.grossConsumptionOutput + a.intermediateUse + a.replacementUse + a.finalUse := rfl

theorem slack_pos_iff (a : BalanceLedger) :
    0 < balanceSlack a ↔ a.materialDue < balanceTotal a := by
  unfold balanceSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : BalanceLedger)
    (h : a.materialDue ≤ balanceTotal a) : 0 ≤ balanceSlack a := by
  unfold balanceSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < balanceTotal ⟨30, 20, 10, 10, 10, 90⟩ ∧ balanceSlack ⟨30, 20, 10, 10, 10, 90⟩ < 0 := by
  simp only [balanceTotal, balanceSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    6 / (1 - 1 / 4 : ℝ) = 1 / 4 * (6 / (1 - 1 / 4)) + 6 :=
  SelfReproduction.one_good_stock (by norm_num)

theorem headline (a : BalanceLedger) (h : a.materialDue < balanceTotal a) :
    0 < balanceSlack a ∧ 6 / (1 - 1 / 4 : ℝ) = 1 / 4 * (6 / (1 - 1 / 4)) + 6 :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < balanceSlack ⟨30, 20, 10, 10, 10, 70⟩ ∧ 0 ≤ balanceSlack ⟨30, 20, 10, 10, 10, 70⟩ := by
  simp only [balanceTotal, balanceSlack]; norm_num

end

end MaterialBalanceEquilibrium

#print axioms MaterialBalanceEquilibrium.BalanceLedger
#print axioms MaterialBalanceEquilibrium.balanceTotal
#print axioms MaterialBalanceEquilibrium.balanceSlack
#print axioms MaterialBalanceEquilibrium.total_eq
#print axioms MaterialBalanceEquilibrium.slack_pos_iff
#print axioms MaterialBalanceEquilibrium.slack_nonneg_of_due_le_total
#print axioms MaterialBalanceEquilibrium.positive_total_negative_slack_NEGATIVE
#print axioms MaterialBalanceEquilibrium.cited_leg
#print axioms MaterialBalanceEquilibrium.headline
#print axioms MaterialBalanceEquilibrium.witness_concrete
