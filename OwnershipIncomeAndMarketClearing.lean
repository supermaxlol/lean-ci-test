/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution

/-!
# Ownership income and market clearing (Stage 1438)

Roadmap 1417--1466, Milestone 25 (1437--1441), Stage 1438: connect
dividends, household purchasing power and goods-market clearing. Stage
1437 derived aggregate demand from non-wage income; here a price and a
physical supply enter. Households spend a stated share of dividend,
rent and transfer income at a stated price, investment demand is stated
in units, and clearing is the equality of unit demand with supply. The
derived content is the exact dividend pool that clearing requires, the
sign of excess demand away from it, and the fact that a higher price
shrinks the real value of a fixed nominal dividend pool rather than
creating purchasing power.

**Results.**

* `clearing_iff_dividend`: at positive consumption share, clearing holds
  exactly when the dividend pool equals the stated required pool --
  price times supply less investment, divided by the consumption share,
  less rent and transfers.
* `excess_demand_sign`: excess demand is positive exactly when the
  dividend pool exceeds the required pool, and negative exactly when it
  falls short, at positive price and consumption share.
* `price_erodes_fixed_pool`: doubling the price halves the real
  consumption a fixed nominal non-wage pool commands.
* `ownership_income_and_market_clearing` (headline): unit demand,
  excess demand and the clearing equivalence jointly.
* `unowned_supply_NEGATIVE` (NEGATIVE): supply `100` at price `1`,
  investment `20`, no dividend, rent or transfer pool: excess demand
  `-80`. Goods exist; claims on them do not.
* `price_rise_NEGATIVE` (NEGATIVE): a nominal pool of `80` consumed in
  full commands `80` units at price `1` and `40` at price `2`. A price
  rise is not an income policy.
* `cited_clearing_legs`: landed legs cited whole -- aggregate demand
  depends only on total wealth, and clearing is ownership-neutral under
  identical homothetic demand (`OwnershipDistribution`, Stage 250);
  total income equals revenue at every labour share
  (`AutomationOwnership`, Stage 251). The neutrality leg is exactly why
  this stage must state consumption shares explicitly: with one share,
  distribution cannot move aggregate demand (see Stage 1439).
* `witness_concrete`: price `2`, supply `50`, dividends `60`, rent `10`,
  transfers `10`, consumption share `3/4`, investment `20` units:
  consumption `30` units, unit demand `50`, excess demand `0`, required
  dividend pool `60`. The witness clears at its stated dividend pool.

**Supplied:** price, physical supply, dividend, rent and transfer
pools, consumption share and unit investment demand. No price-formation
process, supply function or firm behaviour is supplied.
**Derived:** real consumption, unit demand, excess demand, the required
dividend pool, the clearing equivalence and both NEGATIVEs.

**Built on.** `OwnershipDistribution` (Stage 250),
`AutomationOwnership` (Stage 251), cited as proved there, not
re-derived. Stage 1437 is prose-cited only; the drafts are separate.

**Status: PARTIAL.** The one-good clearing arithmetic at a stated price
is complete as stated. Not yet joined: endogenous price formation,
many goods, firm supply decisions, heterogeneous consumption shares
(1439), liquidity timing (1440) and joint equilibrium (1441).

**Not claimed.** No claim that markets clear in fact, that prices adjust
to clear them, that the required dividend pool is attainable from any
ownership structure, or about any real market.
-/

namespace OwnershipIncomeAndMarketClearing

noncomputable section

/-- One stated clearing system. Each field on its own line with its own
type. -/
structure ClearingSystem where
  price : ℝ
  supply : ℝ
  dividendPool : ℝ
  rentPool : ℝ
  transferPool : ℝ
  consumptionShare : ℝ
  investmentUnits : ℝ
#print axioms OwnershipIncomeAndMarketClearing.ClearingSystem

/-- Nominal non-wage household income. -/
def nonWageIncome (s : ClearingSystem) : ℝ :=
  s.dividendPool + s.rentPool + s.transferPool
#print axioms OwnershipIncomeAndMarketClearing.nonWageIncome

/-- Real consumption units bought out of non-wage income. -/
def consumptionUnits (s : ClearingSystem) : ℝ :=
  s.consumptionShare * nonWageIncome s / s.price
#print axioms OwnershipIncomeAndMarketClearing.consumptionUnits

/-- Total unit demand: consumption units plus investment units. -/
def unitDemand (s : ClearingSystem) : ℝ :=
  consumptionUnits s + s.investmentUnits
#print axioms OwnershipIncomeAndMarketClearing.unitDemand

/-- Excess demand in units: unit demand less supply. -/
def excessDemand (s : ClearingSystem) : ℝ :=
  unitDemand s - s.supply
#print axioms OwnershipIncomeAndMarketClearing.excessDemand

/-- The dividend pool at which the goods market clears exactly. -/
def requiredDividend (s : ClearingSystem) : ℝ :=
  s.price * (s.supply - s.investmentUnits) / s.consumptionShare -
    s.rentPool - s.transferPool
#print axioms OwnershipIncomeAndMarketClearing.requiredDividend

theorem clearing_iff_dividend (s : ClearingSystem)
    (hp : s.price ≠ 0)
    (hc : s.consumptionShare ≠ 0) :
    excessDemand s = 0 ↔ s.dividendPool = requiredDividend s := by
  simp [excessDemand, unitDemand, consumptionUnits, nonWageIncome,
    requiredDividend]
  field_simp
  constructor
  · intro h
    linarith [h]
  · intro h
    linarith [h]
#print axioms OwnershipIncomeAndMarketClearing.clearing_iff_dividend

theorem excess_demand_sign (s : ClearingSystem)
    (hp : 0 < s.price)
    (hc : 0 < s.consumptionShare) :
    (0 < excessDemand s ↔ requiredDividend s < s.dividendPool) ∧
    (excessDemand s < 0 ↔ s.dividendPool < requiredDividend s) := by
  have hform : excessDemand s =
      s.consumptionShare / s.price *
        (s.dividendPool - requiredDividend s) := by
    simp [excessDemand, unitDemand, consumptionUnits, nonWageIncome,
      requiredDividend]
    field_simp
    ring
  have hpos : 0 < s.consumptionShare / s.price := div_pos hc hp
  rw [hform]
  constructor
  · constructor
    · intro h
      have := (mul_pos_iff_of_pos_left hpos).1 h
      linarith
    · intro h
      exact mul_pos hpos (by linarith)
  · constructor
    · intro h
      have hneg : s.dividendPool - requiredDividend s < 0 := by
        by_contra hcon
        push Not at hcon
        exact not_lt.2 (mul_nonneg hpos.le hcon) h
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hpos (by linarith)
#print axioms OwnershipIncomeAndMarketClearing.excess_demand_sign

theorem price_erodes_fixed_pool (s : ClearingSystem)
    (hp : s.price ≠ 0) :
    consumptionUnits ⟨2 * s.price, s.supply, s.dividendPool, s.rentPool,
        s.transferPool, s.consumptionShare, s.investmentUnits⟩ =
      consumptionUnits s / 2 := by
  simp [consumptionUnits, nonWageIncome]
  field_simp
#print axioms OwnershipIncomeAndMarketClearing.price_erodes_fixed_pool

/-- Headline: unit demand, excess demand and clearing jointly. -/
theorem ownership_income_and_market_clearing (s : ClearingSystem)
    (hp : s.price ≠ 0)
    (hc : s.consumptionShare ≠ 0) :
    (unitDemand s = consumptionUnits s + s.investmentUnits) ∧
    (excessDemand s = unitDemand s - s.supply) ∧
    (excessDemand s = 0 ↔ s.dividendPool = requiredDividend s) := by
  exact ⟨rfl, rfl, clearing_iff_dividend s hp hc⟩
#print axioms OwnershipIncomeAndMarketClearing.ownership_income_and_market_clearing

/-- NEGATIVE: supply without any ownership, rent or transfer pool does
not clear; the shortfall is the unowned share of supply. -/
theorem unowned_supply_NEGATIVE :
    unitDemand ⟨1, 100, 0, 0, 0, 3 / 4, 20⟩ = 20 ∧
    excessDemand ⟨1, 100, 0, 0, 0, 3 / 4, 20⟩ = -80 ∧
    requiredDividend ⟨1, 100, 0, 0, 0, 3 / 4, 20⟩ = 320 / 3 := by
  norm_num [unitDemand, consumptionUnits, nonWageIncome, excessDemand,
    requiredDividend]
#print axioms OwnershipIncomeAndMarketClearing.unowned_supply_NEGATIVE

/-- NEGATIVE: doubling the price halves what a fixed nominal pool buys. -/
theorem price_rise_NEGATIVE :
    consumptionUnits ⟨1, 100, 80, 0, 0, 1, 0⟩ = 80 ∧
    consumptionUnits ⟨2, 100, 80, 0, 0, 1, 0⟩ = 40 := by
  norm_num [consumptionUnits, nonWageIncome]
#print axioms OwnershipIncomeAndMarketClearing.price_rise_NEGATIVE

/-- Landed legs, cited whole and not re-derived. -/
theorem cited_clearing_legs :
    (∀ (wsh θ : Fin 2 → ℝ) (R lam : ℝ),
      (∑ h, wsh h = 1) → (∑ h, θ h = 1) →
      ∑ h, AutomationOwnership.income wsh θ R lam h = R) ∧
    (∀ (L θ : Fin 2 → ℝ) (π : ℝ), (∑ h, θ h = 1) →
      ∑ h, OwnershipDistribution.wealth L θ π h = (∑ h, L h) + π) := by
  constructor
  · intro wsh θ R lam hw hθ
    exact AutomationOwnership.income_total wsh θ R lam hw hθ
  · intro L θ π hθ
    exact OwnershipDistribution.total_wealth L θ π hθ
#print axioms OwnershipIncomeAndMarketClearing.cited_clearing_legs

/-- Non-vacuity witness: the market clears at its stated dividend pool. -/
def witnessSystem : ClearingSystem :=
  ⟨2, 50, 60, 10, 10, 3 / 4, 20⟩
#print axioms OwnershipIncomeAndMarketClearing.witnessSystem

theorem witness_concrete :
    consumptionUnits witnessSystem = 30 ∧
    unitDemand witnessSystem = 50 ∧
    excessDemand witnessSystem = 0 ∧
    requiredDividend witnessSystem = 60 := by
  norm_num [witnessSystem, consumptionUnits, nonWageIncome, unitDemand,
    excessDemand, requiredDividend]
#print axioms OwnershipIncomeAndMarketClearing.witness_concrete

end

end OwnershipIncomeAndMarketClearing
