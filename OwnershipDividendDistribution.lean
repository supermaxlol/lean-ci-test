/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution

/-!
# Ownership dividend distribution (Stage 1428)

Roadmap 1417--1466, Milestone 23 (1427--1431), Stage 1428: derive
household income from ownership claims on productive assets.

**Results.**

* `dividend_eq_zero_labour_income`: at zero labour share, the Stage 251
  income of a household is exactly its ownership share of revenue.
* `total_dividends`: dividends at shares summing to one pay out exactly
  the profit -- no more, no less.
* `dividend_nonneg` and `dividend_floor`: non-negative shares of
  non-negative profit pay non-negative dividends, and a share floor
  gives a dividend floor.
* `assetless_no_dividend_NEGATIVE` (NEGATIVE): a household with zero
  share receives zero dividend however large positive profit is.
* `witness_concrete`: shares `1/4` and `3/4` of profit `100` pay
  dividends `25` and `75`, totalling `100`.

**Supplied:** ownership shares, profit/revenue, share floor.
**Derived:** dividend identity, total payout, sign and floor bounds,
the NEGATIVE and the witness arithmetic.

**Built on.** `AutomationOwnership.income` / `income_floor` (Stage
251) and `OwnershipDistribution.capital_income_share` (Stage 250),
cited as proved there, not re-derived.

**Status: PARTIAL.** Dividend arithmetic at stated shares is proved as
stated. Not yet joined: how shares are acquired or broadened (1429,
1432--1436), contract enforcement of claims, retained earnings versus
payout policy, risk and losses (negative profit).

**Not claimed.** No claim that shares are broadly held, that profit is
positive, or that dividend rights are enforceable in any jurisdiction.
-/

namespace OwnershipDividendDistribution

noncomputable section

open Finset

variable {H : Type*}

/-- Dividend of household `h`: ownership share times profit. -/
def dividend (share : H → ℝ) (profit : ℝ) (h : H) : ℝ :=
  share h * profit

theorem dividend_eq_zero_labour_income (wageShare share : H → ℝ)
    (revenue : ℝ) (h : H) :
    AutomationOwnership.income wageShare share revenue 0 h =
      dividend share revenue h := by
  simp [AutomationOwnership.income, dividend]

theorem total_dividends [Fintype H] (share : H → ℝ) (profit : ℝ)
    (hsum : ∑ h, share h = 1) :
    ∑ h, dividend share profit h = profit := by
  simp only [dividend, ← Finset.sum_mul, hsum, one_mul]

theorem dividend_nonneg (share : H → ℝ) (profit : ℝ) (h : H)
    (hs : 0 ≤ share h) (hp : 0 ≤ profit) :
    0 ≤ dividend share profit h :=
  mul_nonneg hs hp

theorem dividend_floor (share : H → ℝ) (profit m : ℝ) (h : H)
    (hm : m ≤ share h) (hp : 0 ≤ profit) :
    m * profit ≤ dividend share profit h :=
  mul_le_mul_of_nonneg_right hm hp

/-- NEGATIVE: positive profit pays an assetless household nothing. -/
theorem assetless_no_dividend_NEGATIVE (share : H → ℝ) (profit : ℝ)
    (h : H) (hp : 0 < profit) (h0 : share h = 0) :
    dividend share profit h = 0 ∧ dividend share profit h < profit := by
  have hz : dividend share profit h = 0 := by simp [dividend, h0]
  exact ⟨hz, by rw [hz]; exact hp⟩

theorem witness_concrete :
    dividend ![1 / 4, 3 / 4] 100 0 = 25 ∧
    dividend ![1 / 4, 3 / 4] 100 1 = 75 ∧
    ∑ h, dividend ![1 / 4, 3 / 4] 100 h = 100 := by
  refine ⟨by norm_num [dividend], by norm_num [dividend], ?_⟩
  rw [Fin.sum_univ_two]
  norm_num [dividend]

end

end OwnershipDividendDistribution

#print axioms OwnershipDividendDistribution.dividend_eq_zero_labour_income
#print axioms OwnershipDividendDistribution.total_dividends
#print axioms OwnershipDividendDistribution.dividend_nonneg
#print axioms OwnershipDividendDistribution.dividend_floor
#print axioms OwnershipDividendDistribution.assetless_no_dividend_NEGATIVE
#print axioms OwnershipDividendDistribution.witness_concrete
