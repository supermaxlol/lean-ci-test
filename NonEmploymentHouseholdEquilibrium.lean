/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution

/-!
# Non-employment household equilibrium (Stage 1430)

Roadmap 1417--1466, Milestone 23 (1427--1431), Stage 1430: establish
household consumption and saving equilibrium without employment
income. The household's wealth is its ownership share of profit;
demand is the Stage 250 Cobb--Douglas form.

**Results.**

* `budget_exhausted_without_wages`: expenditure at Cobb--Douglas
  demand exhausts ownership wealth exactly.
* `demand_proportional_to_share`: demand for each good is the
  ownership share of demand at full profit.
* `expenditure_saving_split`: splitting ownership income into a saved
  fraction and the rest exhausts income, both parts non-negative at a
  saving rate in `[0, 1]` and non-negative income.
* `assetless_consumes_nothing_NEGATIVE` (NEGATIVE): zero labour income
  and zero ownership give zero demand for every good, at any prices.
* `witness_concrete`: share `1/4` of profit `80` is wealth `20`;
  equal taste weights at prices `1` and `2` demand `10` and `5`,
  expenditure `20`.

**Supplied:** taste weights, prices, ownership share, profit, saving
rate.
**Derived:** budget exhaustion, share proportionality, the
consumption/saving split, the NEGATIVE and the witness arithmetic.

**Built on.** `OwnershipDistribution.cdDemand`, `cd_budget`,
`pure_capital_consumption`, `assetless_no_labour_zero` (Stage 250),
cited as proved there.

**Status: PARTIAL.** A one-period stated-demand household equilibrium
is proved as stated. Not yet joined: optimisation deriving the demand
form, intertemporal saving motive, price formation (1431), uncertainty,
subsistence constraints.

**Not claimed.** No claim that households optimise this way, that
prices take supplied values, or that ownership income suffices for
subsistence.
-/

namespace NonEmploymentHouseholdEquilibrium

noncomputable section

open Finset

variable {S : Type*} [Fintype S]

/-- Ownership wealth of a household with no labour income. -/
def ownershipWealth (share profit : ℝ) : ℝ := share * profit

theorem budget_exhausted_without_wages (weight price : S → ℝ)
    (share profit : ℝ) (hp : ∀ s, price s ≠ 0)
    (hw : ∑ s, weight s = 1) :
    ∑ s, price s *
        OwnershipDistribution.cdDemand weight price
          (ownershipWealth share profit) s =
      ownershipWealth share profit :=
  OwnershipDistribution.cd_budget weight price
    (ownershipWealth share profit) hp hw

theorem demand_proportional_to_share (weight price : S → ℝ)
    (share profit : ℝ) (s : S) :
    OwnershipDistribution.cdDemand weight price
        (ownershipWealth share profit) s =
      share * OwnershipDistribution.cdDemand weight price profit s :=
  OwnershipDistribution.pure_capital_consumption weight price share profit s

theorem expenditure_saving_split (share profit rate : ℝ)
    (h0 : 0 ≤ rate) (h1 : rate ≤ 1)
    (hinc : 0 ≤ ownershipWealth share profit) :
    (1 - rate) * ownershipWealth share profit +
        rate * ownershipWealth share profit =
      ownershipWealth share profit ∧
    0 ≤ rate * ownershipWealth share profit ∧
    0 ≤ (1 - rate) * ownershipWealth share profit := by
  refine ⟨by ring, mul_nonneg h0 hinc, mul_nonneg (by linarith) hinc⟩

/-- NEGATIVE: no wages and no ownership means no demand at all. -/
theorem assetless_consumes_nothing_NEGATIVE {H : Type*} [Fintype H]
    (weight price : S → ℝ) (labour share : H → ℝ) (profit : ℝ) (h : H)
    (hL : labour h = 0) (h0 : share h = 0) (s : S) :
    OwnershipDistribution.cdDemand weight price
        (OwnershipDistribution.wealth labour share profit h) s = 0 :=
  OwnershipDistribution.assetless_no_labour_zero weight price labour share
    profit h hL h0 s

theorem witness_concrete :
    ownershipWealth (1 / 4) 80 = 20 ∧
    OwnershipDistribution.cdDemand ![1 / 2, 1 / 2] ![1, 2] 20 0 = 10 ∧
    OwnershipDistribution.cdDemand ![1 / 2, 1 / 2] ![1, 2] 20 1 = 5 ∧
    (1 : ℝ) * 10 + 2 * 5 = 20 := by
  refine ⟨by norm_num [ownershipWealth], ?_, ?_, by norm_num⟩ <;>
    norm_num [OwnershipDistribution.cdDemand]

end

end NonEmploymentHouseholdEquilibrium

#print axioms NonEmploymentHouseholdEquilibrium.budget_exhausted_without_wages
#print axioms NonEmploymentHouseholdEquilibrium.demand_proportional_to_share
#print axioms NonEmploymentHouseholdEquilibrium.expenditure_saving_split
#print axioms NonEmploymentHouseholdEquilibrium.assetless_consumes_nothing_NEGATIVE
#print axioms NonEmploymentHouseholdEquilibrium.witness_concrete
