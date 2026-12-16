/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution

/-!
# Household income without wages (Stage 1427)

Roadmap 1417--1466, Milestone 23 (1427--1431), Stage 1427: derive
household budgets when labour income is absent or negligible.

**Results.**

* `income_zero_wage`: at zero wage, income is exactly dividends plus
  rent plus transfers -- the wage term drops out and nothing replaces
  it automatically.
* `consumption_le_income`: a feasible budget (consumption plus saving
  equals income) with non-negative saving bounds consumption by income.
* `income_floor_of_dividend_floor`: a dividend floor plus non-negative
  rent and transfers gives an income floor at zero wage.
* `no_claims_no_income_NEGATIVE` (NEGATIVE): zero wage with zero
  dividends, rent and transfers gives zero income, however large
  supplied aggregate output is; production alone creates no household
  claim.
* `witness_concrete`: dividends `30`, rent `10`, transfers `20`,
  consumption `45`, saving `15` is a feasible zero-wage budget with
  income `60`.

**Supplied:** wage, dividends, rent, transfers, consumption, saving,
aggregate output (for the NEGATIVE only).
**Derived:** zero-wage income decomposition, consumption bound, income
floor, the NEGATIVE and the witness arithmetic.

**Built on.** `AutomationOwnership` (Stage 251: income split between
labour and ownership, assetless income vanishing with the labour
share) and `OwnershipDistribution` (Stage 250: wealth as labour income
plus ownership share of profit), cited as proved there.

**Status: PARTIAL.** The one-household budget arithmetic is proved as
stated. Not yet joined: where dividends, rent and transfers come from
(1428--1429), household optimisation (1430), market clearing (1431),
prices, credit constraints, taxes in detail, dynamics.

**Not claimed.** No claim that any real household has zero wage income,
that transfers exist or are financed, or that output reaches
households without an ownership or institutional claim.
-/

namespace HouseholdIncomeWithoutWages

noncomputable section

/-- One household budget at stated numbers. -/
structure HouseholdBudget where
  wage : ℝ
  dividend : ℝ
  rent : ℝ
  transfer : ℝ
  consumption : ℝ
  saving : ℝ

/-- Total household income from the four stated sources. -/
def income (b : HouseholdBudget) : ℝ :=
  b.wage + b.dividend + b.rent + b.transfer

/-- A budget is feasible when consumption plus saving exhausts income. -/
def Feasible (b : HouseholdBudget) : Prop :=
  b.consumption + b.saving = income b

theorem income_zero_wage (b : HouseholdBudget) (hw : b.wage = 0) :
    income b = b.dividend + b.rent + b.transfer := by
  unfold income
  rw [hw]
  ring

theorem consumption_le_income (b : HouseholdBudget) (hf : Feasible b)
    (hs : 0 ≤ b.saving) : b.consumption ≤ income b := by
  unfold Feasible at hf
  linarith

theorem income_floor_of_dividend_floor (b : HouseholdBudget) (m : ℝ)
    (hw : b.wage = 0) (hd : m ≤ b.dividend) (hr : 0 ≤ b.rent)
    (ht : 0 ≤ b.transfer) : m ≤ income b := by
  rw [income_zero_wage b hw]
  linarith

/-- NEGATIVE: positive aggregate output with no wage and no ownership,
rent or transfer claim gives the household exactly nothing. -/
theorem no_claims_no_income_NEGATIVE (b : HouseholdBudget) (output : ℝ)
    (hY : 0 < output) (hw : b.wage = 0) (hd : b.dividend = 0)
    (hr : b.rent = 0) (ht : b.transfer = 0) :
    income b = 0 ∧ income b < output := by
  have h0 : income b = 0 := by
    rw [income_zero_wage b hw, hd, hr, ht]
    ring
  exact ⟨h0, by rw [h0]; exact hY⟩

theorem witness_concrete :
    income ⟨0, 30, 10, 20, 45, 15⟩ = 60 ∧
    Feasible ⟨0, 30, 10, 20, 45, 15⟩ ∧
    (⟨0, 30, 10, 20, 45, 15⟩ : HouseholdBudget).consumption ≤
      income ⟨0, 30, 10, 20, 45, 15⟩ := by
  refine ⟨by norm_num [income], by norm_num [Feasible, income], ?_⟩
  norm_num [income]

end

end HouseholdIncomeWithoutWages

#print axioms HouseholdIncomeWithoutWages.income_zero_wage
#print axioms HouseholdIncomeWithoutWages.consumption_le_income
#print axioms HouseholdIncomeWithoutWages.income_floor_of_dividend_floor
#print axioms HouseholdIncomeWithoutWages.no_claims_no_income_NEGATIVE
#print axioms HouseholdIncomeWithoutWages.witness_concrete
