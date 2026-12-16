/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution

/-!
# Productive income entitlement (bridge) (Stage 1540)

TEER roadmap 1517--1616, Stage 1540: `ProductiveIncomeEntitlement`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `EntitlementLedger` and `entitlementTotal` / `entitlementSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** entitlements by source.
**Derived:** entitlement total, slack over consumption, NEGATIVE.

**Built on.** `OwnershipDistribution.capital_income_share`; bridge, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim entitlements are paid; payment is settlement, cited elsewhere. Witness numbers are stated numbers, not measurements.
-/

namespace ProductiveIncomeEntitlement

noncomputable section

structure EntitlementLedger where
  /-- dividend entitlement. -/
  dividendEntitlement : ℝ
  /-- rent entitlement. -/
  rentEntitlement : ℝ
  /-- wage entitlement. -/
  wageEntitlement : ℝ
  /-- transfer entitlement. -/
  transferEntitlement : ℝ
  /-- retained entitlement. -/
  retainedEntitlement : ℝ
  /-- consumption due. -/
  consumptionDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def entitlementTotal (a : EntitlementLedger) : ℝ :=
  a.dividendEntitlement + a.rentEntitlement + a.wageEntitlement + a.transferEntitlement + a.retainedEntitlement

/-- Aggregate minus the final due quantity. -/
def entitlementSlack (a : EntitlementLedger) : ℝ :=
  entitlementTotal a - a.consumptionDue

theorem total_eq (a : EntitlementLedger) :
    entitlementTotal a = a.dividendEntitlement + a.rentEntitlement + a.wageEntitlement + a.transferEntitlement + a.retainedEntitlement := rfl

theorem slack_pos_iff (a : EntitlementLedger) :
    0 < entitlementSlack a ↔ a.consumptionDue < entitlementTotal a := by
  unfold entitlementSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : EntitlementLedger)
    (h : a.consumptionDue ≤ entitlementTotal a) : 0 ≤ entitlementSlack a := by
  unfold entitlementSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < entitlementTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ entitlementSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [entitlementTotal, entitlementSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    Function.const Unit (1 : ℝ) () * 80 / (∑ k : Unit, Function.const Unit (1 : ℝ) k * 80) =
      Function.const Unit (1 : ℝ) () :=
  OwnershipDistribution.capital_income_share (Function.const Unit (1 : ℝ)) 80 (by norm_num) (by simp) ()

theorem headline (a : EntitlementLedger) (h : a.consumptionDue < entitlementTotal a) :
    0 < entitlementSlack a ∧ Function.const Unit (1 : ℝ) () * 80 / (∑ k : Unit, Function.const Unit (1 : ℝ) k * 80) =
      Function.const Unit (1 : ℝ) () :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < entitlementSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ entitlementSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [entitlementTotal, entitlementSlack]; norm_num

end

end ProductiveIncomeEntitlement

#print axioms ProductiveIncomeEntitlement.EntitlementLedger
#print axioms ProductiveIncomeEntitlement.entitlementTotal
#print axioms ProductiveIncomeEntitlement.entitlementSlack
#print axioms ProductiveIncomeEntitlement.total_eq
#print axioms ProductiveIncomeEntitlement.slack_pos_iff
#print axioms ProductiveIncomeEntitlement.slack_nonneg_of_due_le_total
#print axioms ProductiveIncomeEntitlement.positive_total_negative_slack_NEGATIVE
#print axioms ProductiveIncomeEntitlement.cited_leg
#print axioms ProductiveIncomeEntitlement.headline
#print axioms ProductiveIncomeEntitlement.witness_concrete
