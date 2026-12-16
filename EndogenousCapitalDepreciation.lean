/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DepreciationGolden

/-!
# Endogenous capital depreciation (Stage 1531)

TEER roadmap 1517--1616, Stage 1531: `EndogenousCapitalDepreciation`. Separate draft, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `DepreciationLedger` and `depreciationTotal` / `depreciationSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `positive_total_negative_slack_NEGATIVE` (NEGATIVE)
* `cited_leg`, `headline` (headline proof uses `cited_leg`), `witness_concrete`

**Supplied:** depreciation by cause and investment.
**Derived:** depreciation total, slack over replacement due, NEGATIVE.

**Built on.** `DepreciationGolden.D_pos`, instantiated as `cited_leg` and used in `headline`.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim depreciation rates are estimated from data. Witness numbers are stated numbers, not measurements.
-/

namespace EndogenousCapitalDepreciation

noncomputable section

structure DepreciationLedger where
  /-- wear depreciation. -/
  wearDepreciation : ℝ
  /-- obsolescence depreciation. -/
  obsolescenceDepreciation : ℝ
  /-- damage depreciation. -/
  damageDepreciation : ℝ
  /-- idle-capacity depreciation. -/
  idleDepreciation : ℝ
  /-- gross investment. -/
  grossInvestment : ℝ
  /-- replacement due. -/
  replacementDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def depreciationTotal (a : DepreciationLedger) : ℝ :=
  a.wearDepreciation + a.obsolescenceDepreciation + a.damageDepreciation + a.idleDepreciation + a.grossInvestment

/-- Aggregate minus the final due quantity. -/
def depreciationSlack (a : DepreciationLedger) : ℝ :=
  depreciationTotal a - a.replacementDue

theorem total_eq (a : DepreciationLedger) :
    depreciationTotal a = a.wearDepreciation + a.obsolescenceDepreciation + a.damageDepreciation + a.idleDepreciation + a.grossInvestment := rfl

theorem slack_pos_iff (a : DepreciationLedger) :
    0 < depreciationSlack a ↔ a.replacementDue < depreciationTotal a := by
  unfold depreciationSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : DepreciationLedger)
    (h : a.replacementDue ≤ depreciationTotal a) : 0 ≤ depreciationSlack a := by
  unfold depreciationSlack; linarith

/-- NEGATIVE: positive aggregate does not give positive slack. -/
theorem positive_total_negative_slack_NEGATIVE :
    0 < depreciationTotal ⟨10, 10, 10, 10, 10, 60⟩ ∧ depreciationSlack ⟨10, 10, 10, 10, 10, 60⟩ < 0 := by
  simp only [depreciationTotal, depreciationSlack]; norm_num

/-- Cited existing leg, instantiated; used in `headline`. -/
theorem cited_leg :
    0 < 1 - (9 / 10 : ℝ) * (1 - 1 / 10) :=
  DepreciationGolden.D_pos (9 / 10) (1 / 10) (by norm_num) (by norm_num) (by norm_num)

theorem headline (a : DepreciationLedger) (h : a.replacementDue < depreciationTotal a) :
    0 < depreciationSlack a ∧ 0 < 1 - (9 / 10 : ℝ) * (1 - 1 / 10) :=
  ⟨(slack_pos_iff a).2 h, cited_leg⟩

theorem witness_concrete :
    0 < depreciationSlack ⟨10, 10, 10, 10, 10, 40⟩ ∧ 0 ≤ depreciationSlack ⟨10, 10, 10, 10, 10, 40⟩ := by
  simp only [depreciationTotal, depreciationSlack]; norm_num

end

end EndogenousCapitalDepreciation

#print axioms EndogenousCapitalDepreciation.DepreciationLedger
#print axioms EndogenousCapitalDepreciation.depreciationTotal
#print axioms EndogenousCapitalDepreciation.depreciationSlack
#print axioms EndogenousCapitalDepreciation.total_eq
#print axioms EndogenousCapitalDepreciation.slack_pos_iff
#print axioms EndogenousCapitalDepreciation.slack_nonneg_of_due_le_total
#print axioms EndogenousCapitalDepreciation.positive_total_negative_slack_NEGATIVE
#print axioms EndogenousCapitalDepreciation.cited_leg
#print axioms EndogenousCapitalDepreciation.headline
#print axioms EndogenousCapitalDepreciation.witness_concrete
