/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution

/-!
# Post-wage aggregate demand (Stage 1437)

Roadmap 1417--1466, Milestone 25 (1437--1441), Stage 1437: derive
aggregate consumption and investment from non-wage household income.
Wages are set to zero in this layer by construction, not by an empirical
claim: household income is dividends plus rent plus transfers, a stated
share of that income is consumed, and a stated share of output is
invested. The question answered here is purely conditional arithmetic:
given those pools and shares, what is aggregate demand, when does it
equal output, and when must it fall short? Falling wages are not assumed
to collapse demand, and positive output is not assumed to create demand;
both directions are derived from the budget identity, and the shortfall
case is exhibited as a NEGATIVE.

**Results.**

* `demand_decomposition`: aggregate demand is consumption out of
  non-wage income plus investment, with consumption itself the stated
  share of dividends, rent and transfers.
* `demand_gap_formula`: output less demand equals output less investment
  less consumption out of non-wage income, so the gap is zero exactly
  when consumption plus investment equals output.
* `positive_demand_without_wages`: a positive dividend pool consumed at
  a positive share, with non-negative rent, transfers and investment,
  gives strictly positive aggregate demand at zero wages.
* `shortfall_when_shares_small`: if consumption and investment shares
  applied to pools no larger than output sum to less than output, demand
  falls short of output.
* `post_wage_aggregate_demand` (headline): zero-wage income, its
  consumption, aggregate demand and the demand gap take their stated
  forms jointly.
* `no_ownership_pool_NEGATIVE` (NEGATIVE): output `100` with dividend,
  rent and transfer pools all zero and investment share `1/5` gives
  demand `20` and gap `80`. Positive automated output alone does not
  create household purchasing power.
* `small_pool_NEGATIVE` (NEGATIVE): a dividend pool of `10` consumed at
  share `4/5` with investment `20` against output `100` leaves gap `72`.
  Some ownership income is not enough ownership income.
* `cited_demand_legs`: landed legs cited whole -- total household income
  equals revenue at every labour share and an ownership floor gives an
  income floor (`AutomationOwnership`, Stage 251); aggregate demand
  depends only on total wealth and an assetless household with no labour
  income demands zero (`OwnershipDistribution`, Stage 250).
* `witness_concrete`: output `100`, dividends `60`, rent `10`,
  transfers `10`, consumption share `3/4`, investment share `2/5`:
  non-wage income `80`, consumption `60`, investment `40`, demand `100`,
  gap `0`. The witness clears exactly, at zero wages.

**Supplied:** output, the dividend, rent and transfer pools, and the
consumption and investment shares. No production function, price,
household heterogeneity or saving motive is supplied in this layer.
**Derived:** non-wage income, consumption, investment, aggregate demand,
the demand gap, its zero and shortfall conditions, and both NEGATIVEs.

**Built on.** `AutomationOwnership` (Stage 251),
`OwnershipDistribution` (Stage 250), cited as proved there, not
re-derived. Neighbouring stages 1427--1436 are prose-cited only, not
imported; their drafts are separate and unintegrated.

**Status: PARTIAL.** The scalar zero-wage demand arithmetic is complete
as stated. Not yet joined: heterogeneous households and consumption
shares (1439), prices and market clearing (1438), liquidity and
settlement timing (1440), joint general equilibrium (1441), and any
derivation of the dividend pool from ownership of autonomous capital.

**Not claimed.** No claim that wages will vanish, that any real economy
has these pools or shares, that demand in fact clears or collapses, or
that the consumption share is behaviourally derived. No number about
any real country, firm or household.
-/

namespace PostWageAggregateDemand

noncomputable section

/-- One stated zero-wage demand system. Each field on its own line with
its own type. -/
structure DemandSystem where
  output : ℝ
  dividendPool : ℝ
  rentPool : ℝ
  transferPool : ℝ
  consumptionShare : ℝ
  investmentShare : ℝ
#print axioms PostWageAggregateDemand.DemandSystem

/-- Household income with wages absent: dividends, rent and transfers. -/
def nonWageIncome (s : DemandSystem) : ℝ :=
  s.dividendPool + s.rentPool + s.transferPool
#print axioms PostWageAggregateDemand.nonWageIncome

/-- Consumption out of non-wage income at the stated share. -/
def consumption (s : DemandSystem) : ℝ :=
  s.consumptionShare * nonWageIncome s
#print axioms PostWageAggregateDemand.consumption

/-- Investment at the stated share of output. -/
def investment (s : DemandSystem) : ℝ :=
  s.investmentShare * s.output
#print axioms PostWageAggregateDemand.investment

/-- Aggregate demand: consumption plus investment. -/
def aggregateDemand (s : DemandSystem) : ℝ :=
  consumption s + investment s
#print axioms PostWageAggregateDemand.aggregateDemand

/-- Demand gap: output less aggregate demand. -/
def demandGap (s : DemandSystem) : ℝ :=
  s.output - aggregateDemand s
#print axioms PostWageAggregateDemand.demandGap

theorem demand_decomposition (s : DemandSystem) :
    aggregateDemand s =
      s.consumptionShare * (s.dividendPool + s.rentPool + s.transferPool) +
        s.investmentShare * s.output := by
  simp [aggregateDemand, consumption, investment, nonWageIncome]
#print axioms PostWageAggregateDemand.demand_decomposition

theorem demand_gap_formula (s : DemandSystem) :
    (demandGap s =
      s.output - s.investmentShare * s.output -
        s.consumptionShare * nonWageIncome s) ∧
    (demandGap s = 0 ↔ consumption s + investment s = s.output) := by
  constructor
  · simp [demandGap, aggregateDemand, consumption, investment]
    ring
  · simp [demandGap, aggregateDemand]
    constructor
    · intro h
      linarith
    · intro h
      linarith
#print axioms PostWageAggregateDemand.demand_gap_formula

theorem positive_demand_without_wages (s : DemandSystem)
    (hdiv : 0 < s.dividendPool)
    (hrent : 0 ≤ s.rentPool)
    (htrans : 0 ≤ s.transferPool)
    (hc : 0 < s.consumptionShare)
    (hinv : 0 ≤ investment s) :
    0 < aggregateDemand s ∧ 0 < nonWageIncome s := by
  have hinc : 0 < nonWageIncome s := by
    simp [nonWageIncome]
    linarith
  constructor
  · simp [aggregateDemand, consumption]
    have hpos : 0 < s.consumptionShare * nonWageIncome s :=
      mul_pos hc hinc
    linarith
  · exact hinc
#print axioms PostWageAggregateDemand.positive_demand_without_wages

theorem shortfall_when_shares_small (s : DemandSystem)
    (hbound : consumption s + investment s < s.output) :
    0 < demandGap s := by
  simp [demandGap, aggregateDemand]
  linarith
#print axioms PostWageAggregateDemand.shortfall_when_shares_small

/-- Headline: zero-wage income, consumption, demand and gap jointly. -/
theorem post_wage_aggregate_demand (s : DemandSystem) :
    (nonWageIncome s = s.dividendPool + s.rentPool + s.transferPool) ∧
    (aggregateDemand s = consumption s + investment s) ∧
    (demandGap s = s.output - aggregateDemand s) ∧
    (demandGap s = 0 ↔ consumption s + investment s = s.output) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact (demand_gap_formula s).2
#print axioms PostWageAggregateDemand.post_wage_aggregate_demand

/-- NEGATIVE: positive output with no ownership, rent or transfer pool
leaves most output without household demand behind it. -/
theorem no_ownership_pool_NEGATIVE :
    aggregateDemand ⟨100, 0, 0, 0, 3 / 4, 1 / 5⟩ = 20 ∧
    demandGap ⟨100, 0, 0, 0, 3 / 4, 1 / 5⟩ = 80 := by
  norm_num [aggregateDemand, consumption, investment, nonWageIncome,
    demandGap]
#print axioms PostWageAggregateDemand.no_ownership_pool_NEGATIVE

/-- NEGATIVE: a small dividend pool, even mostly consumed, does not
close the demand gap. -/
theorem small_pool_NEGATIVE :
    consumption ⟨100, 10, 0, 0, 4 / 5, 1 / 5⟩ = 8 ∧
    demandGap ⟨100, 10, 0, 0, 4 / 5, 1 / 5⟩ = 72 := by
  norm_num [aggregateDemand, consumption, investment, nonWageIncome,
    demandGap]
#print axioms PostWageAggregateDemand.small_pool_NEGATIVE

/-- Landed legs, cited whole and not re-derived. -/
theorem cited_demand_legs :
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
#print axioms PostWageAggregateDemand.cited_demand_legs

/-- Non-vacuity witness: demand clears output exactly at zero wages. -/
def witnessSystem : DemandSystem :=
  ⟨100, 60, 10, 10, 3 / 4, 2 / 5⟩
#print axioms PostWageAggregateDemand.witnessSystem

theorem witness_concrete :
    nonWageIncome witnessSystem = 80 ∧
    consumption witnessSystem = 60 ∧
    investment witnessSystem = 40 ∧
    aggregateDemand witnessSystem = 100 ∧
    demandGap witnessSystem = 0 := by
  norm_num [witnessSystem, nonWageIncome, consumption, investment,
    aggregateDemand, demandGap]
#print axioms PostWageAggregateDemand.witness_concrete

end

end PostWageAggregateDemand
