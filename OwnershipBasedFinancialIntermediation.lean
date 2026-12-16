/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FinancingClaims
import Pooling
import PriorityWaterfall
import ReserveExit
/-!
# Ownership-based financial intermediation (Stage 1385)
Roadmap 1367--1416, Milestone 14 (1382--1386), Stage 1385: funds, investment pools,
protection mechanisms, liquidity provision and enterprise resolution. The landed base
already settles claims against a pool that never pays more than it holds
(`FinancingClaims.par_trilemma`, `FinancingClaims.nav_total`,
`FinancingClaims.waterfall_sum`, `FinancingClaims.loss_conservation`), prices pooling risk
under common correlation (`Pooling.var_floor`, `Pooling.mean_floor`,
`Pooling.cov_sum_equi`), pays creditor classes by absolute priority or pro rata for the same
total (`PriorityWaterfall.total_priority`, `PriorityWaterfall.same_total`), and derives the
least reserve honouring losses plus exits at net asset value, with the run that follows when
the reserve is short (`ReserveExit.guarantee`, `ReserveExit.sharp`,
`ReserveExit.run_incentive`, `ReserveExit.full_run_fails`). No landed stage states the
intermediary itself as one object: a pooled fund of projects issuing units at net asset
value, holding a liquid reserve against illiquid productive assets, charging fees, promising
redemption, buffering protection claims, and resolving through a loss waterfall when assets
fall short. This stage builds that object and proves where its promises hold and where they
cannot.
An `OwnershipFund` has a liquid reserve, illiquid assets at book value, units outstanding
and one holder's units, a new contribution, a project count with per-project variance and
common correlation, a common-shock loss per project, a protection buffer, redemption demand,
a fire-sale price per unit of book value, management fee and operating cost, senior / junior
/ unit-holder claims in resolution, a fixed par claim, and low / high asset values with the
low state's probability. Every payoff is a function of realised assets, so state contingency
is in the formulas, not asserted around them.
**Results.**
* `nav_issuance_fairness`: units issued for a contribution at net asset value per unit leave
  the post-issue net asset value exactly unchanged; existing holders' aggregate value is
  unchanged and the new holder's units are worth exactly the contribution. Issuance at NAV
  neither dilutes nor subsidises.
* `below_nav_issuance_dilutes`: issuing the same contribution below net asset value issues
  strictly more units, pushes post-issue net asset value strictly below the old value, and
  existing holders lose aggregate value. The issue price, not the label "unit", decides
  dilution.
* `redemption_at_nav_neutral`: redeeming units at net asset value pays exactly their share
  of assets and leaves the remaining holders' net asset value exactly unchanged, when the
  reserve can pay. Exit at NAV moves no value.
* `diversification_arithmetic`: in the restricted equicorrelated model the pooled variance
  per project is `rho * v + (1 - rho) * v / n`: at least the common floor `rho * v`, at most
  the single-project variance `v`, strictly below `v` for interior correlation and more than
  one project, falling as the pool grows, equal to `v / n` at zero correlation and to `v` at
  full correlation or a single project.
* `reserve_adequacy_threshold`: the reserve covers a loss plus redemption demand exactly
  when it reaches the threshold loss plus demand; the surplus or shortfall is the signed
  distance to that threshold, the threshold rises in both loss and demand, and below it the
  shortfall is strictly positive. The threshold is sharp.
* `liquidity_provision_and_capacity`: redemption within the reserve needs no asset sale and
  coverage is at least one exactly then; demand beyond the reserve up to reserve plus
  fire-sale proceeds is met by selling the stated book amount at the stated haircut loss;
  demand beyond liquidation capacity cannot be paid in cash.
* `fees_and_costs`: management fee plus operating cost reduce net assets and net asset value
  per unit by exactly the cost share, a holder bears exactly their unit share of costs, and
  asset growth equal to costs is exactly the break-even growth restoring net asset value.
* `resolution_waterfall_exhaustion`: senior, junior and unit-holder payments in resolution
  are each between zero and their claim and together pay exactly the smaller of assets and
  total claims; each tier is paid in full once assets reach its cumulative claim, and junior
  and unit tiers receive nothing until senior is covered.
* `loss_allocation_order`: total resolution loss is exactly claims minus assets when assets
  fall short and zero otherwise; a senior loss implies junior and unit tiers receive
  nothing, a junior loss implies the unit tier receives nothing, and in the band between
  cumulative senior-plus-junior claims and total claims the unit tier absorbs the whole loss
  while senior and junior are whole. Loss incidence follows the waterfall order.
* `state_contingent_payoff_vs_fixed`: a holder's payoff is their unit share of realised
  assets in each state, the holder and the rest exhaust assets exactly, expected payoff is
  the share of expected assets, the payoff spread is the share of the asset spread, and the
  fixed par claim actually paid is capped by assets, short exactly below par and flat above
  it. The ownership holder's payoff moves with the pool; the fixed claim's does not, until
  it cannot be paid.
* `ownership_based_financial_intermediation`: the headline package -- NAV issuance and
  redemption neutrality, diversification below single-project variance above the common
  floor, reserve adequacy at the threshold, liquidation capacity, fee drag, waterfall
  exhaustion, and the impossibility of paying par claims above assets.
* `run_NEGATIVE` (NEGATIVE): with redemption demand beyond the reserve and illiquid assets
  fetching less than book value, an early redeemer within the reserve is paid in full while
  a later redeemer faces strictly less than their demand, with strictly positive shortfall;
  the two demands together exceed liquidation capacity. A liquidity promise against illiquid
  assets creates the first-mover advantage it needs holders not to use.
* `common_shock_NEGATIVE` (NEGATIVE): at full correlation pooled variance equals
  single-project variance at every pool size; no pool size brings variance at or below a
  target under the common floor; a protection buffer below the correlated loss total pays
  the buffer and leaves a strictly positive shortfall, and any fixed buffer is exceeded by
  the correlated loss of a large enough pool. Diversification and a fixed protection fund
  both fail against the common component.
* `par_and_liquidity_promise_NEGATIVE` (NEGATIVE): par claims above assets cannot all be
  paid from the pool, redemption demand above liquidation capacity cannot all be paid in
  cash, and the fixed claim in a state below par pays the state's assets, not par, with
  strictly positive shortfall. Promises above resources are state-contingent whether or not
  they are written that way.
* `cited_intermediation_legs`: landed legs cited whole -- `FinancingClaims.waterfall_sum` /
  `loss_conservation` / `par_trilemma` / `nav_total` / `reserved_par`, `Pooling.mean_floor`
  / `var_floor` / `cov_sum_equi`, `PriorityWaterfall.total_priority` / `same_total`,
  `ReserveExit.honoured_iff` / `guarantee` / `sharp` / `run_incentive` / `full_run_fails`.
* `witness_concrete`: reserve `120`, illiquid assets `480`, units `300`, holder `30`,
  contribution `100`, `25` projects of variance `100` at correlation `1 / 4`, common loss
  `8` per project, protection buffer `90`, redemption demand `60`, fire-sale price `1 / 2`,
  fee `18` plus cost `12`, senior `200`, junior `150`, unit claim `400`, par claim `750`,
  asset states `320` and `900` with low probability `1 / 3`: net asset value `2`, `50` new
  units, post-issue value still `2`, pooled variance `28` against single-project `100` and
  floor `25`, reserve threshold `100` for loss `40` plus demand `60`, liquidation capacity
  `360`, net value after costs `19 / 10`, resolution at `320` paying `200 / 120 / 0` with
  losses `0 / 30 / 400`, holder payoffs `32` and `90` with expectation `212 / 3`, correlated
  loss `200` against buffer `90`, early redemption `100` in full against late capacity `260`
  for demand `300`.
**Supplied:** reserve and illiquid assets, units and the holder's units, contribution,
project count, variance and correlation, common loss and protection buffer, redemption
demand, fire-sale price, fee and operating cost, the three resolution claims, par claim,
asset states and probability.
**Derived:** NAV issuance fairness and dilution below NAV, redemption neutrality,
diversification arithmetic with its floor, the reserve adequacy threshold, liquidity
capacity and haircut, fee drag and break-even growth, waterfall exhaustion and loss order,
state-contingent versus fixed payoff, and all three NEGATIVEs.
**Built on.** `FinancingClaims` (`waterfall_sum`, `loss_conservation`, `par_trilemma`,
`nav_total`, `reserved_par`), `Pooling` (`mean_floor`, `var_floor`, `cov_sum_equi`),
`PriorityWaterfall` (`total_priority`, `same_total`), `ReserveExit` (`honoured_iff`,
`guarantee`, `sharp`, `run_incentive`, `full_run_fails`), cited as proved there, not
re-derived. Neighbouring Milestone 14 stages are drafted in parallel, prose-cited only, not
imported.
**Status: PARTIAL.** The scalar fund is complete as stated: one pool, equicorrelated
projects, one holder, two asset states, three resolution tiers. Not yet joined: project
selection, screening and monitoring inside the pool, manager incentives and fee competition,
redemption gates, swing pricing and suspension rules, dynamic reserve replenishment, many
holders with strategic redemption timing as an equilibrium, correlated asset states beyond
the equicorrelated variance formula, protection-fund contribution equilibrium, join to
landed GE.
**Not claimed.** No fee, reserve level, buffer size or waterfall order is claimed optimal,
fair or preferable -- that depends on preferences, information and alternatives not modelled
here; NAV is book assets over units, not a market price; the fire-sale price and correlation
are primitives, not derived; diversification is a variance statement in the restricted
model, not a ruin probability; no number about any real fund or economy.
-/

namespace OwnershipBasedFinancialIntermediation
open scoped BigOperators
/-- A pooled ownership fund: liquid reserve against illiquid productive assets, units issued at net asset value, protection buffer, redemption promise, fees, and resolution claims. Each field on its own line with its own type.
-/
structure OwnershipFund where
  liquidReserve : ℝ
  illiquidAssets : ℝ
  unitsOutstanding : ℝ
  holdingUnits : ℝ
  newContribution : ℝ
  projectCount : ℝ
  projectVariance : ℝ
  correlation : ℝ
  commonLossPerProject : ℝ
  protectionBuffer : ℝ
  redemptionDemand : ℝ
  fireSalePrice : ℝ
  managementFee : ℝ
  operatingCost : ℝ
  seniorClaim : ℝ
  juniorClaim : ℝ
  unitClaim : ℝ
  fixedClaim : ℝ
  lowAssetValue : ℝ
  highAssetValue : ℝ
  lowProb : ℝ
#print axioms OwnershipBasedFinancialIntermediation.OwnershipFund
/-- Total book assets of the pool. -/
def totalAssets (f : OwnershipFund) : ℝ := f.liquidReserve + f.illiquidAssets
#print axioms OwnershipBasedFinancialIntermediation.totalAssets
/-- Net asset value per unit. -/
noncomputable def navPerUnit (f : OwnershipFund) : ℝ := totalAssets f / f.unitsOutstanding
#print axioms OwnershipBasedFinancialIntermediation.navPerUnit
/-- Units issued for the new contribution at NAV. -/
noncomputable def unitsIssuedAtNav (f : OwnershipFund) : ℝ := f.newContribution / navPerUnit f
#print axioms OwnershipBasedFinancialIntermediation.unitsIssuedAtNav
/-- Assets after the contribution is paid in. -/
def postIssueAssets (f : OwnershipFund) : ℝ := totalAssets f + f.newContribution
#print axioms OwnershipBasedFinancialIntermediation.postIssueAssets
/-- Units after issuance at NAV. -/
noncomputable def postIssueUnits (f : OwnershipFund) : ℝ := f.unitsOutstanding + unitsIssuedAtNav f
#print axioms OwnershipBasedFinancialIntermediation.postIssueUnits
/-- Net asset value per unit after issuance at NAV. -/
noncomputable def postIssueNav (f : OwnershipFund) : ℝ := postIssueAssets f / postIssueUnits f
#print axioms OwnershipBasedFinancialIntermediation.postIssueNav
/-- Units issued for the contribution at a stated price. -/
noncomputable def unitsIssuedAtPrice (f : OwnershipFund) (price : ℝ) : ℝ := f.newContribution / price
#print axioms OwnershipBasedFinancialIntermediation.unitsIssuedAtPrice
/-- Net asset value per unit after issuance at a stated price. -/
noncomputable def postIssueNavAtPrice (f : OwnershipFund) (price : ℝ) : ℝ := postIssueAssets f
    / (f.unitsOutstanding + unitsIssuedAtPrice f price)
#print axioms OwnershipBasedFinancialIntermediation.postIssueNavAtPrice
/-- Cash paid redeeming `u` units at NAV. -/
noncomputable def redemptionPayment (f : OwnershipFund) (u : ℝ) : ℝ := u * navPerUnit f
#print axioms OwnershipBasedFinancialIntermediation.redemptionPayment
/-- Assets remaining after redeeming `u` units at NAV. -/
noncomputable def remainingAssets (f : OwnershipFund) (u : ℝ) : ℝ := totalAssets f - redemptionPayment f u
#print axioms OwnershipBasedFinancialIntermediation.remainingAssets
/-- Units remaining after redeeming `u` units. -/
def remainingUnits (f : OwnershipFund) (u : ℝ) : ℝ := f.unitsOutstanding - u
#print axioms OwnershipBasedFinancialIntermediation.remainingUnits
/-- Pooled variance per project for `k` equicorrelated projects at correlation `rho`. -/
noncomputable def pooledVarianceAt (f : OwnershipFund) (k : ℝ)
    (rho : ℝ) : ℝ := rho * f.projectVariance
    + (1 - rho) * f.projectVariance / k
#print axioms OwnershipBasedFinancialIntermediation.pooledVarianceAt
/-- Pooled variance per project at the fund's own project count and correlation. -/
noncomputable def pooledVariance (f : OwnershipFund) : ℝ := pooledVarianceAt f f.projectCount f.correlation
#print axioms OwnershipBasedFinancialIntermediation.pooledVariance
/-- Total loss when the common shock hits every project. -/
def correlatedLossTotal (f : OwnershipFund) : ℝ := f.projectCount * f.commonLossPerProject
#print axioms OwnershipBasedFinancialIntermediation.correlatedLossTotal
/-- Reserve needed to cover a loss plus redemption demand. -/
def requiredReserve (loss : ℝ) (demand : ℝ) : ℝ := loss + demand
#print axioms OwnershipBasedFinancialIntermediation.requiredReserve
/-- Signed reserve surplus against a loss plus demand. -/
def reserveSurplus (f : OwnershipFund) (loss : ℝ)
    (demand : ℝ) : ℝ := f.liquidReserve - requiredReserve loss demand
#print axioms OwnershipBasedFinancialIntermediation.reserveSurplus
/-- Reserve coverage of a redemption demand. -/
noncomputable def liquidityCoverage (f : OwnershipFund) (demand : ℝ) : ℝ := f.liquidReserve / demand
#print axioms OwnershipBasedFinancialIntermediation.liquidityCoverage
/-- Cash raisable at once: reserve plus fire-sale proceeds of all illiquid assets. -/
def liquidationCapacity (f : OwnershipFund) : ℝ :=
  f.liquidReserve + f.fireSalePrice * f.illiquidAssets
#print axioms OwnershipBasedFinancialIntermediation.liquidationCapacity
/-- Book amount that must be sold to meet demand beyond the reserve. -/
noncomputable def fireSaleBookAmount (f : OwnershipFund) (demand : ℝ) : ℝ :=
  (demand - f.liquidReserve) / f.fireSalePrice
#print axioms OwnershipBasedFinancialIntermediation.fireSaleBookAmount
/-- Haircut loss on selling that book amount. -/
noncomputable def fireSaleLoss (f : OwnershipFund) (demand : ℝ) : ℝ :=
  (1 - f.fireSalePrice) * fireSaleBookAmount f demand
#print axioms OwnershipBasedFinancialIntermediation.fireSaleLoss
/-- Early redeemer paid from the reserve, up to demand. -/
def earlyRedemptionPayoff (f : OwnershipFund) (a : ℝ) : ℝ := min a f.liquidReserve
#print axioms OwnershipBasedFinancialIntermediation.earlyRedemptionPayoff
/-- Cash capacity left for a later redeemer after an early redemption of `a`. -/
def lateRedemptionCapacity (f : OwnershipFund) (a : ℝ) : ℝ :=
  (f.liquidReserve - earlyRedemptionPayoff f a)
    + f.fireSalePrice * f.illiquidAssets
#print axioms OwnershipBasedFinancialIntermediation.lateRedemptionCapacity
/-- Later redeemer paid up to remaining capacity. -/
def lateRedemptionPayoff (f : OwnershipFund) (a : ℝ)
    (b : ℝ) : ℝ := min b (lateRedemptionCapacity f a)
#print axioms OwnershipBasedFinancialIntermediation.lateRedemptionPayoff
/-- Total fees and operating costs charged to the pool. -/
def totalCosts (f : OwnershipFund) : ℝ := f.managementFee + f.operatingCost
#print axioms OwnershipBasedFinancialIntermediation.totalCosts
/-- Assets net of fees and costs. -/
def netAssetsAfterCosts (f : OwnershipFund) (assets : ℝ) : ℝ := assets - totalCosts f
#print axioms OwnershipBasedFinancialIntermediation.netAssetsAfterCosts
/-- Net asset value per unit after fees and costs. -/
noncomputable def netNavAfterCosts (f : OwnershipFund) (assets : ℝ) : ℝ :=
  netAssetsAfterCosts f assets / f.unitsOutstanding
#print axioms OwnershipBasedFinancialIntermediation.netNavAfterCosts
/-- Holder's payoff at realised assets: their unit share of the pool. -/
noncomputable def holdingPayoff (f : OwnershipFund) (assets : ℝ) : ℝ :=
  f.holdingUnits / f.unitsOutstanding * assets
#print axioms OwnershipBasedFinancialIntermediation.holdingPayoff
/-- Rest of the holders' payoff at realised assets. -/
noncomputable def restPayoff (f : OwnershipFund) (assets : ℝ) : ℝ := (f.unitsOutstanding - f.holdingUnits)
    / f.unitsOutstanding * assets
#print axioms OwnershipBasedFinancialIntermediation.restPayoff
/-- Fixed par claim actually paid at realised assets. -/
def fixedPayoff (f : OwnershipFund) (assets : ℝ) : ℝ := min f.fixedClaim assets
#print axioms OwnershipBasedFinancialIntermediation.fixedPayoff
/-- Expected assets across the two states. -/
def expectedAssets (f : OwnershipFund) : ℝ := f.lowProb * f.lowAssetValue
    + (1 - f.lowProb) * f.highAssetValue
#print axioms OwnershipBasedFinancialIntermediation.expectedAssets
/-- Holder's expected payoff across the two states. -/
noncomputable def expectedHoldingPayoff (f : OwnershipFund) : ℝ := f.lowProb * holdingPayoff f f.lowAssetValue
    + (1 - f.lowProb) * holdingPayoff f f.highAssetValue
#print axioms OwnershipBasedFinancialIntermediation.expectedHoldingPayoff
/-- Senior tier payment in resolution at realised assets. -/
def seniorPay (f : OwnershipFund) (assets : ℝ) : ℝ := min f.seniorClaim assets
#print axioms OwnershipBasedFinancialIntermediation.seniorPay
/-- Junior tier payment in resolution: what is left after senior, up to the junior claim. -/
def juniorPay (f : OwnershipFund) (assets : ℝ) : ℝ :=
  min f.juniorClaim (max (assets - f.seniorClaim) 0)
#print axioms OwnershipBasedFinancialIntermediation.juniorPay
/-- Unit-holder tier payment in resolution: what is left after senior and junior, up to the unit claim.
-/
def unitPay (f : OwnershipFund) (assets : ℝ) : ℝ := min f.unitClaim
    (max (assets - f.seniorClaim - f.juniorClaim) 0)
#print axioms OwnershipBasedFinancialIntermediation.unitPay
/-- Total resolution payments across the three tiers. -/
def resolutionTotal (f : OwnershipFund) (assets : ℝ) : ℝ := seniorPay f assets + juniorPay f assets
    + unitPay f assets
#print axioms OwnershipBasedFinancialIntermediation.resolutionTotal
/-- Total claims in resolution. -/
def totalClaims (f : OwnershipFund) : ℝ := f.seniorClaim + f.juniorClaim + f.unitClaim
#print axioms OwnershipBasedFinancialIntermediation.totalClaims
/-- Senior tier loss in resolution. -/
def seniorLoss (f : OwnershipFund) (assets : ℝ) : ℝ := f.seniorClaim - seniorPay f assets
#print axioms OwnershipBasedFinancialIntermediation.seniorLoss
/-- Junior tier loss in resolution. -/
def juniorLoss (f : OwnershipFund) (assets : ℝ) : ℝ := f.juniorClaim - juniorPay f assets
#print axioms OwnershipBasedFinancialIntermediation.juniorLoss
/-- Unit-holder tier loss in resolution. -/
def unitLoss (f : OwnershipFund) (assets : ℝ) : ℝ := f.unitClaim - unitPay f assets
#print axioms OwnershipBasedFinancialIntermediation.unitLoss
/-- **Issuance at NAV is fair.** Units issued for a contribution at net asset value per unit leave post-issue net asset value unchanged, existing holders' aggregate value unchanged, and the new units worth exactly the contribution.
-/

theorem nav_issuance_fairness {f : OwnershipFund}
    (hT : 0 < totalAssets f) (hU : 0 < f.unitsOutstanding)
    (hC : 0 ≤ f.newContribution) :
    0 < navPerUnit f ∧ unitsIssuedAtNav f * navPerUnit f = f.newContribution ∧
    postIssueNav f = navPerUnit f ∧ f.unitsOutstanding * postIssueNav f = totalAssets f ∧
    unitsIssuedAtNav f * postIssueNav f
      = f.newContribution ∧ postIssueUnits f * postIssueNav f = postIssueAssets f := by
  have hnav : 0 < navPerUnit f := by
    unfold navPerUnit
    exact div_pos hT hU
  have hnew : unitsIssuedAtNav f * navPerUnit f
      = f.newContribution := by
    unfold unitsIssuedAtNav
    exact div_mul_cancel₀ _ hnav.ne'
  have hold : f.unitsOutstanding * navPerUnit f
      = totalAssets f := by
    unfold navPerUnit
    exact mul_div_cancel₀ _ hU.ne'
  have hpost : postIssueNav f = navPerUnit f := by
    have hden : postIssueUnits f ≠ 0 := by
      unfold postIssueUnits unitsIssuedAtNav
      have h1 : 0 ≤ f.newContribution / navPerUnit f := div_nonneg hC hnav.le
      exact ne_of_gt (by linarith [hU, h1])
    unfold postIssueNav
    rw [div_eq_iff hden]
    unfold postIssueAssets postIssueUnits
    have h2 : navPerUnit f * unitsIssuedAtNav f
        = f.newContribution := by
      rw [mul_comm]
      exact hnew
    linarith [hold, h2]
  refine ⟨hnav, hnew, hpost, ?_, ?_, ?_⟩
  · rw [hpost]
    exact hold
  · rw [hpost]
    exact hnew
  · unfold postIssueUnits postIssueAssets
    rw [hpost]
    have h2 : unitsIssuedAtNav f * navPerUnit f
        = f.newContribution := hnew
    have h3 : (f.unitsOutstanding + unitsIssuedAtNav f)
        * navPerUnit f
        = f.unitsOutstanding * navPerUnit f
          + unitsIssuedAtNav f * navPerUnit f := by ring
    rw [h3, hold, h2]
#print axioms OwnershipBasedFinancialIntermediation.nav_issuance_fairness
/-- **Issuance below NAV dilutes.** The same contribution at a price below net asset value issues strictly more units than at NAV, pushes post-issue net asset value strictly below the old value, and existing holders lose aggregate value.
-/

theorem below_nav_issuance_dilutes {f : OwnershipFund}
    (hT : 0 < totalAssets f) (hU : 0 < f.unitsOutstanding)
    (hC : 0 < f.newContribution) {price : ℝ}
    (hp0 : 0 < price) (hpnav : price < navPerUnit f) :
    unitsIssuedAtNav f < unitsIssuedAtPrice f price ∧ postIssueNavAtPrice f price < navPerUnit f ∧
    f.unitsOutstanding * postIssueNavAtPrice f price
      < totalAssets f := by
  have hnav : 0 < navPerUnit f := by
    unfold navPerUnit
    exact div_pos hT hU
  have hold : f.unitsOutstanding * navPerUnit f
      = totalAssets f := by
    unfold navPerUnit
    exact mul_div_cancel₀ _ hU.ne'
  have hunits : unitsIssuedAtNav f
      < unitsIssuedAtPrice f price := by
    unfold unitsIssuedAtNav unitsIssuedAtPrice
    exact div_lt_div_of_pos_left hC hp0 hpnav
  have hden : 0 < f.unitsOutstanding
      + unitsIssuedAtPrice f price := by
    unfold unitsIssuedAtPrice
    have h1 : 0 < f.newContribution / price := div_pos hC hp0
    linarith
  have hpost : postIssueNavAtPrice f price
      < navPerUnit f := by
    unfold postIssueNavAtPrice postIssueAssets
    rw [div_lt_iff₀ hden]
    have hkey : f.newContribution
        < navPerUnit f * unitsIssuedAtPrice f price := by
      unfold unitsIssuedAtPrice
      rw [mul_div_assoc', lt_div_iff₀ hp0,
        mul_comm (navPerUnit f) f.newContribution]
      exact mul_lt_mul_of_pos_left hpnav hC
    have hexp : navPerUnit f
        * (f.unitsOutstanding + unitsIssuedAtPrice f price)
        = f.unitsOutstanding * navPerUnit f
          + navPerUnit f * unitsIssuedAtPrice f price := by
      ring
    rw [hexp, hold]
    linarith [hkey]
  refine ⟨hunits, hpost, ?_⟩
  have h := mul_lt_mul_of_pos_left hpost hU
  rw [hold] at h
  exact h
#print axioms OwnershipBasedFinancialIntermediation.below_nav_issuance_dilutes
/-- **Redemption at NAV is neutral.** Redeeming fewer units than outstanding at net asset value pays exactly their share of assets and leaves remaining holders' net asset value unchanged; the payment is within the reserve exactly when it does not exceed it.
-/

theorem redemption_at_nav_neutral {f : OwnershipFund}
    (hT : 0 < totalAssets f) (hU : 0 < f.unitsOutstanding)
    {u : ℝ} (_hu0 : 0 ≤ u) (huU : u < f.unitsOutstanding) :
    redemptionPayment f u = u / f.unitsOutstanding
        * totalAssets f ∧
    remainingAssets f u / remainingUnits f u
      = navPerUnit f ∧ remainingUnits f u * navPerUnit f
      = remainingAssets f u ∧ redemptionPayment f u + remainingAssets f u
      = totalAssets f ∧ (redemptionPayment f u ≤ f.liquidReserve
      ↔ u * navPerUnit f ≤ f.liquidReserve) := by
  have hnav : 0 < navPerUnit f := by
    unfold navPerUnit
    exact div_pos hT hU
  have hold : f.unitsOutstanding * navPerUnit f
      = totalAssets f := by
    unfold navPerUnit
    exact mul_div_cancel₀ _ hU.ne'
  have hpay : redemptionPayment f u
      = u / f.unitsOutstanding * totalAssets f := by
    unfold redemptionPayment navPerUnit
    rw [← mul_div_assoc, div_mul_eq_mul_div]
  have hrem : remainingUnits f u * navPerUnit f
      = remainingAssets f u := by
    unfold remainingUnits remainingAssets redemptionPayment
    have hexp : (f.unitsOutstanding - u) * navPerUnit f
        = f.unitsOutstanding * navPerUnit f
          - u * navPerUnit f := by ring
    rw [hexp, hold]
  have hnavrem : remainingAssets f u / remainingUnits f u
      = navPerUnit f := by
    have hden : remainingUnits f u ≠ 0 := by
      unfold remainingUnits
      linarith [huU]
    rw [div_eq_iff hden, mul_comm]
    exact hrem.symm
  refine ⟨hpay, hnavrem, hrem, ?_, ?_⟩
  · unfold remainingAssets
    ring
  · unfold redemptionPayment
    exact Iff.rfl
#print axioms OwnershipBasedFinancialIntermediation.redemption_at_nav_neutral
/-- **Diversification arithmetic.** In the equicorrelated restricted model pooled variance per project is `rho * v + (1 - rho) * v / n`: above the common floor, at most single-project variance, strictly below it at interior correlation with more than one project, falling in pool size, and recovering `v / n`, `v` and `v` at zero correlation, full correlation and one project.
-/

theorem diversification_arithmetic {f : OwnershipFund}
    (hv : 0 ≤ f.projectVariance)
    (_hrho0 : 0 ≤ f.correlation) (hrho1 : f.correlation ≤ 1)
    (hn : 1 ≤ f.projectCount) :
    pooledVariance f
      = f.correlation * f.projectVariance
        + (1 - f.correlation) * f.projectVariance
          / f.projectCount ∧ f.correlation * f.projectVariance ≤ pooledVariance f ∧
    pooledVariance f ≤ f.projectVariance ∧ (f.correlation < 1 → 0 < f.projectVariance →
      1 < f.projectCount → pooledVariance f < f.projectVariance) ∧
    (∀ k : ℝ, ∀ m : ℝ, 0 < k → k ≤ m → pooledVarianceAt f m f.correlation
        ≤ pooledVarianceAt f k f.correlation) ∧ pooledVarianceAt f f.projectCount 0
      = f.projectVariance / f.projectCount ∧ pooledVarianceAt f f.projectCount 1
      = f.projectVariance ∧ pooledVarianceAt f 1 f.correlation
      = f.projectVariance := by
  have hn0 : 0 < f.projectCount := by linarith
  have hidio : 0 ≤ (1 - f.correlation)
      * f.projectVariance :=
    mul_nonneg (by linarith) hv
  have hdivle : (1 - f.correlation) * f.projectVariance
        / f.projectCount
      ≤ (1 - f.correlation) * f.projectVariance := by
    rw [div_le_iff₀ hn0]
    nlinarith [hidio, hn]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pooledVariance pooledVarianceAt
    have h1 : 0 ≤ (1 - f.correlation)
        * f.projectVariance / f.projectCount :=
      div_nonneg hidio hn0.le
    linarith
  · unfold pooledVariance pooledVarianceAt
    have hexp : f.correlation * f.projectVariance
        + (1 - f.correlation) * f.projectVariance
        = f.projectVariance := by ring
    linarith [hdivle, hexp]
  · intro hr hvpos hn1
    unfold pooledVariance pooledVarianceAt
    have hpos : 0 < (1 - f.correlation)
        * f.projectVariance :=
      mul_pos (by linarith) hvpos
    have hlt : (1 - f.correlation) * f.projectVariance
          / f.projectCount
        < (1 - f.correlation) * f.projectVariance := div_lt_self hpos hn1
    have hexp : f.correlation * f.projectVariance
        + (1 - f.correlation) * f.projectVariance
        = f.projectVariance := by ring
    linarith [hlt, hexp]
  · intro k m hk hkm
    unfold pooledVarianceAt
    have h := div_le_div_of_nonneg_left hidio hk hkm
    linarith [h]
  · unfold pooledVarianceAt
    ring
  · unfold pooledVarianceAt
    ring
  · unfold pooledVarianceAt
    rw [div_one]
    ring
#print axioms OwnershipBasedFinancialIntermediation.diversification_arithmetic
/-- **Reserve adequacy threshold.** The reserve covers a loss plus redemption demand exactly at or above the threshold loss plus demand; surplus is the signed distance to the threshold, the threshold rises in loss and in demand, and below it the shortfall is strictly positive and the post-payment reserve would be negative.
-/

theorem reserve_adequacy_threshold {f : OwnershipFund}
    (loss : ℝ) (demand : ℝ) :
    requiredReserve loss demand = loss + demand ∧ (requiredReserve loss demand ≤ f.liquidReserve
      ↔ 0 ≤ reserveSurplus f loss demand) ∧ (f.liquidReserve < requiredReserve loss demand
      ↔ reserveSurplus f loss demand < 0) ∧ reserveSurplus f loss demand
      = f.liquidReserve - loss - demand ∧ (∀ loss' : ℝ, loss ≤ loss' → requiredReserve loss demand
        ≤ requiredReserve loss' demand) ∧ (∀ demand' : ℝ, demand ≤ demand' →
      requiredReserve loss demand
        ≤ requiredReserve loss demand') ∧ (f.liquidReserve < requiredReserve loss demand →
      0 < requiredReserve loss demand - f.liquidReserve ∧ f.liquidReserve - loss - demand < 0) ∧
    (requiredReserve loss demand ≤ f.liquidReserve → 0 ≤ f.liquidReserve - loss - demand) := by
  unfold reserveSurplus requiredReserve
  refine ⟨rfl, by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith,
    by ring, ?_, ?_, ?_, ?_⟩
  · intro loss' h
    linarith
  · intro demand' h
    linarith
  · intro h
    exact ⟨by linarith, by linarith⟩
  · intro h
    linarith
#print axioms OwnershipBasedFinancialIntermediation.reserve_adequacy_threshold
/-- **Liquidity provision and capacity.** Coverage is at least one exactly when demand is within the reserve; demand beyond the reserve up to liquidation capacity is met by selling the stated book amount, no more than the illiquid assets, at the stated haircut loss; capacity is at most book assets, strictly below when the fire-sale price is below one and illiquid assets are positive.
-/

theorem liquidity_provision_and_capacity
    {f : OwnershipFund}
    (_hR : 0 ≤ f.liquidReserve) (hA : 0 ≤ f.illiquidAssets)
    (hphi0 : 0 < f.fireSalePrice)
    (hphi1 : f.fireSalePrice ≤ 1) :
    (∀ demand : ℝ, 0 < demand → (1 ≤ liquidityCoverage f demand ↔ demand ≤ f.liquidReserve)) ∧
    (∀ demand : ℝ, f.liquidReserve ≤ demand → demand ≤ liquidationCapacity f →
      fireSaleBookAmount f demand ≤ f.illiquidAssets ∧ f.liquidReserve
        + f.fireSalePrice * fireSaleBookAmount f demand
        = demand ∧ fireSaleLoss f demand
        = fireSaleBookAmount f demand
          - (demand - f.liquidReserve) ∧ 0 ≤ fireSaleLoss f demand) ∧
    liquidationCapacity f ≤ totalAssets f ∧ (f.fireSalePrice < 1 → 0 < f.illiquidAssets →
      liquidationCapacity f < totalAssets f) ∧ (∀ demand : ℝ, liquidationCapacity f < demand →
      0 < demand - liquidationCapacity f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro demand hd
    unfold liquidityCoverage
    rw [le_div_iff₀ hd]
    constructor <;> intro h <;> linarith [h]
  · intro demand hRd hcap
    have hbook : fireSaleBookAmount f demand
        ≤ f.illiquidAssets := by
      unfold fireSaleBookAmount
      have hcap' : demand ≤ f.liquidReserve + f.fireSalePrice * f.illiquidAssets := hcap
      rw [div_le_iff₀ hphi0]
      nlinarith [hcap']
    have hproceeds : f.fireSalePrice
        * fireSaleBookAmount f demand
        = demand - f.liquidReserve := by
      unfold fireSaleBookAmount
      exact mul_div_cancel₀ _ hphi0.ne'
    refine ⟨hbook, by linarith [hproceeds], ?_, ?_⟩
    · unfold fireSaleLoss
      have h2 : (1 - f.fireSalePrice) * fireSaleBookAmount f demand
          = fireSaleBookAmount f demand
            - f.fireSalePrice * fireSaleBookAmount f demand := by ring
      rw [h2, hproceeds]
    · unfold fireSaleLoss fireSaleBookAmount
      have h1 : 0 ≤ (demand - f.liquidReserve)
          / f.fireSalePrice := div_nonneg (by linarith) hphi0.le
      exact mul_nonneg (by linarith) h1
  · unfold liquidationCapacity totalAssets
    nlinarith [mul_le_mul_of_nonneg_right hphi1 hA]
  · intro hphi hApos
    unfold liquidationCapacity totalAssets
    have h := mul_lt_mul_of_pos_right hphi hApos
    linarith [h]
  · intro demand h
    linarith
#print axioms OwnershipBasedFinancialIntermediation.liquidity_provision_and_capacity
/-- **Fees and costs.** Total costs reduce net assets and net asset value per unit by exactly the cost share, the holder bears their unit share of costs, and growth equal to costs is exactly break-even growth for net asset value.
-/

theorem fees_and_costs {f : OwnershipFund}
    (hU : 0 < f.unitsOutstanding)
    (hfee : 0 ≤ f.managementFee)
    (hcost : 0 ≤ f.operatingCost) :
    totalCosts f = f.managementFee + f.operatingCost ∧ 0 ≤ totalCosts f ∧
    netAssetsAfterCosts f (totalAssets f)
      = totalAssets f - totalCosts f ∧ netNavAfterCosts f (totalAssets f)
      = navPerUnit f - totalCosts f / f.unitsOutstanding ∧ (0 < totalCosts f →
      netNavAfterCosts f (totalAssets f) < navPerUnit f) ∧ holdingPayoff f (totalAssets f)
        - holdingPayoff f (netAssetsAfterCosts f
            (totalAssets f))
      = f.holdingUnits / f.unitsOutstanding * totalCosts f ∧ (∀ growth : ℝ,
      netAssetsAfterCosts f (totalAssets f + growth)
          / f.unitsOutstanding = navPerUnit f ↔ growth = totalCosts f) := by
  have hcosts : 0 ≤ totalCosts f := by
    unfold totalCosts
    linarith
  refine ⟨rfl, hcosts, rfl, ?_, ?_, ?_, ?_⟩
  · unfold netNavAfterCosts netAssetsAfterCosts navPerUnit
    rw [sub_div]
  · intro hpos
    have h1 : 0 < totalCosts f / f.unitsOutstanding := div_pos hpos hU
    have h2 : netNavAfterCosts f (totalAssets f)
        = navPerUnit f
          - totalCosts f / f.unitsOutstanding := by
      unfold netNavAfterCosts netAssetsAfterCosts navPerUnit
      rw [sub_div]
    linarith [h1, h2]
  · unfold holdingPayoff netAssetsAfterCosts
    ring
  · intro growth
    unfold netAssetsAfterCosts navPerUnit
    constructor
    · intro h
      have h2 : totalAssets f + growth - totalCosts f
          = totalAssets f := by
        have h3 := (div_eq_iff hU.ne').mp h
        have h4 : totalAssets f / f.unitsOutstanding
            * f.unitsOutstanding = totalAssets f :=
          div_mul_cancel₀ _ hU.ne'
        linarith [h3, h4]
      linarith [h2]
    · intro h
      rw [h]
      have h2 : totalAssets f + totalCosts f - totalCosts f
          = totalAssets f := by ring
      rw [h2]
#print axioms OwnershipBasedFinancialIntermediation.fees_and_costs
/-- **Resolution waterfall exhaustion.** Each tier is paid between zero and its claim, together exactly the smaller of assets and total claims; tiers fill in order.
-/

theorem resolution_waterfall_exhaustion {f : OwnershipFund}
    (hS : 0 ≤ f.seniorClaim) (hJ : 0 ≤ f.juniorClaim)
    (hQ : 0 ≤ f.unitClaim) :
    ∀ assets : ℝ, 0 ≤ assets → 0 ≤ seniorPay f assets ∧ seniorPay f assets ≤ f.seniorClaim ∧
      0 ≤ juniorPay f assets ∧ juniorPay f assets ≤ f.juniorClaim ∧
      0 ≤ unitPay f assets ∧ unitPay f assets ≤ f.unitClaim ∧
      resolutionTotal f assets = min assets (totalClaims f) ∧
      (f.seniorClaim ≤ assets → seniorPay f assets = f.seniorClaim) ∧
      (assets ≤ f.seniorClaim → juniorPay f assets = 0 ∧ unitPay f assets = 0) ∧
      (f.seniorClaim + f.juniorClaim ≤ assets → juniorPay f assets = f.juniorClaim) ∧
      (assets ≤ f.seniorClaim + f.juniorClaim → unitPay f assets = 0) ∧
      (totalClaims f ≤ assets → resolutionTotal f assets
        = totalClaims f ∧ unitPay f assets = f.unitClaim) := by
  intro assets hx
  have hsenior : seniorPay f assets = min f.seniorClaim assets := rfl
  have hjunior0 : 0 ≤ juniorPay f assets := le_min hJ (le_max_right _ _)
  have hunit0 : 0 ≤ unitPay f assets := le_min hQ (le_max_right _ _)
  have htotal : resolutionTotal f assets
      = min assets (totalClaims f) := by
    unfold resolutionTotal seniorPay juniorPay unitPay totalClaims
    by_cases h1 : assets ≤ f.seniorClaim
    · rw [min_eq_right h1, max_eq_right (by linarith), min_eq_right hJ, max_eq_right (by linarith),
        min_eq_right hQ, min_eq_left (by linarith)]
      ring
    · by_cases h2 : assets ≤ f.seniorClaim + f.juniorClaim
      · rw [min_eq_left (by linarith), max_eq_left (by linarith),
          min_eq_right (by linarith), max_eq_right (by linarith),
          min_eq_right hQ, min_eq_left (by linarith)]
        ring
      · by_cases h3 : assets
            ≤ f.seniorClaim + f.juniorClaim + f.unitClaim
        · rw [min_eq_left (by linarith), max_eq_left (by linarith),
            min_eq_left (by linarith), max_eq_left (by linarith),
            min_eq_right (by linarith), min_eq_left h3]
          ring
        · rw [min_eq_left (by linarith), max_eq_left (by linarith),
            min_eq_left (by linarith), max_eq_left (by linarith),
            min_eq_left (by linarith), min_eq_right (by linarith)]
  refine ⟨le_min hS hx, min_le_left _ _, hjunior0, min_le_left _ _,
    hunit0, min_le_left _ _, htotal, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    unfold seniorPay
    exact min_eq_left h
  · intro h
    unfold juniorPay unitPay
    rw [max_eq_right (by linarith), min_eq_right hJ, max_eq_right (by linarith), min_eq_right hQ]
    exact ⟨rfl, rfl⟩
  · intro h
    unfold juniorPay
    rw [max_eq_left (by linarith)]
    exact min_eq_left (by linarith)
  · intro h
    unfold unitPay
    rw [max_eq_right (by linarith), min_eq_right hQ]
  · intro h
    have hunit : unitPay f assets = f.unitClaim := by
      have h' : f.seniorClaim + f.juniorClaim + f.unitClaim ≤ assets := h
      unfold unitPay
      rw [max_eq_left (by linarith [h'])]
      exact min_eq_left (by linarith [h'])
    refine ⟨?_, hunit⟩
    rw [htotal, min_eq_right h]
#print axioms OwnershipBasedFinancialIntermediation.resolution_waterfall_exhaustion
/-- **Loss allocation follows the waterfall order.** Total loss is claims minus assets when short, zero otherwise; a senior loss leaves junior and unit tiers nothing, a junior loss leaves the unit tier nothing, and between cumulative senior-plus-junior and total claims the unit tier absorbs the whole loss.
-/

theorem loss_allocation_order {f : OwnershipFund}
    (hS : 0 ≤ f.seniorClaim) (hJ : 0 ≤ f.juniorClaim)
    (hQ : 0 ≤ f.unitClaim) :
    ∀ assets : ℝ, 0 ≤ assets → seniorLoss f assets + juniorLoss f assets
          + unitLoss f assets
        = max (totalClaims f - assets) 0 ∧ (0 < seniorLoss f assets → juniorPay f assets = 0 ∧
        unitPay f assets = 0 ∧ juniorLoss f assets = f.juniorClaim ∧
        unitLoss f assets = f.unitClaim) ∧ (0 < juniorLoss f assets → unitPay f assets = 0 ∧
        unitLoss f assets = f.unitClaim) ∧ (f.seniorClaim + f.juniorClaim ≤ assets →
        assets < totalClaims f → seniorLoss f assets = 0 ∧ juniorLoss f assets = 0 ∧
        unitLoss f assets = totalClaims f - assets ∧ 0 < unitLoss f assets) := by
  intro assets hx
  have hw := resolution_waterfall_exhaustion (f := f) hS hJ hQ
    assets hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htot := hw.2.2.2.2.2.2.1
    unfold resolutionTotal totalClaims at htot
    unfold seniorLoss juniorLoss unitLoss totalClaims
    by_cases h : assets ≤ f.seniorClaim + f.juniorClaim
        + f.unitClaim
    · rw [max_eq_left (by linarith)]
      rw [min_eq_left h] at htot
      linarith [htot]
    · rw [max_eq_right (by linarith)]
      rw [min_eq_right (by linarith)] at htot
      linarith [htot]
  · intro hloss
    have hlt : assets < f.seniorClaim := by
      unfold seniorLoss seniorPay at hloss
      by_contra hcon
      rw [min_eq_left (by linarith)] at hloss
      linarith [hloss]
    have hzero := hw.2.2.2.2.2.2.2.2.1 hlt.le
    refine ⟨hzero.1, hzero.2, ?_, ?_⟩
    · unfold juniorLoss
      rw [hzero.1, sub_zero]
    · unfold unitLoss
      rw [hzero.2, sub_zero]
  · intro hloss
    have hlt : assets < f.seniorClaim + f.juniorClaim := by
      unfold juniorLoss juniorPay at hloss
      by_contra hcon
      rw [max_eq_left (by linarith), min_eq_left (by linarith)]
        at hloss
      linarith [hloss]
    have hzero := hw.2.2.2.2.2.2.2.2.2.2.1 hlt.le
    refine ⟨hzero, ?_⟩
    unfold unitLoss
    rw [hzero, sub_zero]
  · intro hSJ htot
    have hsenior : seniorPay f assets = f.seniorClaim := hw.2.2.2.2.2.2.2.1 (by linarith)
    have hjunior : juniorPay f assets = f.juniorClaim := hw.2.2.2.2.2.2.2.2.2.1 hSJ
    have hunit : unitPay f assets
        = assets - f.seniorClaim - f.juniorClaim := by
      unfold unitPay
      have htot' : assets < f.seniorClaim + f.juniorClaim + f.unitClaim := htot
      rw [max_eq_left (by linarith), min_eq_right (by linarith [htot'])]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold seniorLoss
      rw [hsenior, sub_self]
    · unfold juniorLoss
      rw [hjunior, sub_self]
    · unfold unitLoss
      rw [hunit]
      unfold totalClaims
      ring
    · unfold unitLoss
      rw [hunit]
      unfold totalClaims at htot
      linarith
#print axioms OwnershipBasedFinancialIntermediation.loss_allocation_order
/-- **State-contingent ownership payoff versus fixed claim.** The holder receives their unit share of realised assets, holder and rest exhaust assets, expectation and spread are the share of expected assets and asset spread; the fixed claim is capped by assets, short below par, flat above it.
-/

theorem state_contingent_payoff_vs_fixed {f : OwnershipFund}
    (hU : 0 < f.unitsOutstanding)
    (hLH : f.lowAssetValue < f.highAssetValue)
    (hh : 0 < f.holdingUnits) :
    (∀ assets : ℝ, holdingPayoff f assets
        + restPayoff f assets = assets) ∧ expectedHoldingPayoff f
      = f.holdingUnits / f.unitsOutstanding * expectedAssets f ∧ holdingPayoff f f.highAssetValue
        - holdingPayoff f f.lowAssetValue
      = f.holdingUnits / f.unitsOutstanding
        * (f.highAssetValue - f.lowAssetValue) ∧
    holdingPayoff f f.lowAssetValue
      < holdingPayoff f f.highAssetValue ∧ (∀ assets : ℝ, fixedPayoff f assets ≤ assets ∧
      fixedPayoff f assets ≤ f.fixedClaim) ∧ (∀ assets : ℝ, assets < f.fixedClaim →
      fixedPayoff f assets = assets ∧ 0 < f.fixedClaim - fixedPayoff f assets) ∧
    (∀ assets : ℝ, ∀ other : ℝ, f.fixedClaim ≤ assets → f.fixedClaim ≤ other → assets < other →
      fixedPayoff f assets = fixedPayoff f other) := by
  have hshare : 0 < f.holdingUnits / f.unitsOutstanding := div_pos hh hU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro assets
    have hexp : holdingPayoff f assets + restPayoff f assets
        = (f.unitsOutstanding / f.unitsOutstanding) * assets := by
      unfold holdingPayoff restPayoff
      ring
    rw [hexp, div_self hU.ne', one_mul]
  · unfold expectedHoldingPayoff expectedAssets holdingPayoff
    ring
  · unfold holdingPayoff
    ring
  · unfold holdingPayoff
    exact mul_lt_mul_of_pos_left hLH hshare
  · intro assets
    unfold fixedPayoff
    exact ⟨min_le_right _ _, min_le_left _ _⟩
  · intro assets h
    unfold fixedPayoff
    rw [min_eq_right h.le]
    exact ⟨rfl, by linarith⟩
  · intro assets other h1 h2 _
    unfold fixedPayoff
    rw [min_eq_left h1, min_eq_left h2]
#print axioms OwnershipBasedFinancialIntermediation.state_contingent_payoff_vs_fixed
/-- **NEGATIVE: liquidity promise against illiquid assets creates a run.** An early redeemer within the reserve is paid in full; a later demand beyond remaining capacity is paid strictly less than demanded, with positive shortfall, and the two demands together exceed liquidation capacity.
-/

theorem run_NEGATIVE {f : OwnershipFund}
    (_hA : 0 ≤ f.illiquidAssets)
    (_hphi0 : 0 ≤ f.fireSalePrice) (_hphi1 : f.fireSalePrice < 1)
    {a : ℝ} {b : ℝ} (_ha0 : 0 ≤ a)
    (haR : a ≤ f.liquidReserve)
    (hb : lateRedemptionCapacity f a < b) :
    earlyRedemptionPayoff f a = a ∧ lateRedemptionPayoff f a b = lateRedemptionCapacity f a ∧
    lateRedemptionPayoff f a b < b ∧ 0 < b - lateRedemptionPayoff f a b ∧
    liquidationCapacity f < a + b ∧ b - lateRedemptionPayoff f a b
      = a + b - liquidationCapacity f := by
  have hearly : earlyRedemptionPayoff f a = a := by
    unfold earlyRedemptionPayoff
    exact min_eq_left haR
  have hlate : lateRedemptionPayoff f a b
      = lateRedemptionCapacity f a := by
    unfold lateRedemptionPayoff
    exact min_eq_right hb.le
  have hcap : lateRedemptionCapacity f a
      = liquidationCapacity f - a := by
    unfold lateRedemptionCapacity liquidationCapacity
    rw [hearly]
    ring
  refine ⟨hearly, hlate, by rw [hlate]; exact hb,
    by rw [hlate]; linarith [hb], by linarith [hb, hcap], by rw [hlate]; linarith [hcap]⟩
#print axioms OwnershipBasedFinancialIntermediation.run_NEGATIVE
/-- **NEGATIVE: diversification and a fixed protection fund fail against the common component.** At full correlation pooled variance is single-project variance at every pool size; no pool size reaches a target below the common floor; a buffer below the correlated loss total leaves a positive shortfall, and some pool size makes the correlated loss exceed any fixed buffer.
-/

theorem common_shock_NEGATIVE {f : OwnershipFund}
    (hv : 0 ≤ f.projectVariance)
    (hrho1 : f.correlation ≤ 1) :
    (∀ k : ℝ, pooledVarianceAt f k 1 = f.projectVariance) ∧ (∀ k : ℝ, 0 < k → ∀ target : ℝ,
      target < f.correlation * f.projectVariance → target < pooledVarianceAt f k f.correlation) ∧
    (f.protectionBuffer < correlatedLossTotal f → min f.protectionBuffer (correlatedLossTotal f)
        = f.protectionBuffer ∧ 0 < correlatedLossTotal f - f.protectionBuffer) ∧
    (0 < f.commonLossPerProject → ∀ buffer : ℝ, ∃ k : ℝ, buffer < k * f.commonLossPerProject) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    unfold pooledVarianceAt
    ring
  · intro k hk target htarget
    unfold pooledVarianceAt
    have hidio : 0 ≤ (1 - f.correlation)
        * f.projectVariance / k :=
      div_nonneg (mul_nonneg (by linarith) hv) hk.le
    linarith [htarget, hidio]
  · intro h
    exact ⟨min_eq_left h.le, by linarith [h]⟩
  · intro hloss buffer
    refine ⟨(buffer + 1) / f.commonLossPerProject, ?_⟩
    rw [div_mul_cancel₀ _ hloss.ne']
    linarith
#print axioms OwnershipBasedFinancialIntermediation.common_shock_NEGATIVE
/-- **NEGATIVE: par and liquidity promises above resources cannot all be paid.** Payments bounded by assets fall strictly below par claims above assets; cash payments bounded by liquidation capacity fall strictly below demand above capacity; the fixed claim below par pays assets, not par.
-/

theorem par_and_liquidity_promise_NEGATIVE {f : OwnershipFund}
    (hpar : totalAssets f < f.fixedClaim)
    (hdemand : liquidationCapacity f < f.redemptionDemand) :
    (∀ paid : ℝ, paid ≤ totalAssets f → paid < f.fixedClaim ∧ 0 < f.fixedClaim - paid) ∧
    (∀ paid : ℝ, paid ≤ liquidationCapacity f → paid < f.redemptionDemand ∧
      0 < f.redemptionDemand - paid) ∧ (∀ assets : ℝ, assets < f.fixedClaim →
      fixedPayoff f assets = assets ∧ fixedPayoff f assets < f.fixedClaim) ∧
    0 < f.fixedClaim - totalAssets f ∧ 0 < f.redemptionDemand - liquidationCapacity f := by
  refine ⟨?_, ?_, ?_, by linarith, by linarith⟩
  · intro paid h
    exact ⟨by linarith, by linarith⟩
  · intro paid h
    exact ⟨by linarith, by linarith⟩
  · intro assets h
    unfold fixedPayoff
    rw [min_eq_right h.le]
    exact ⟨rfl, h⟩
#print axioms OwnershipBasedFinancialIntermediation.par_and_liquidity_promise_NEGATIVE
/-- **Headline package.** NAV issuance and redemption neutrality, diversification strictly below single-project variance and above the common floor, reserve adequacy, liquidation capacity below book assets, fee drag, waterfall exhaustion, and par above assets unpayable.
-/

theorem ownership_based_financial_intermediation
    {f : OwnershipFund} (hT : 0 < totalAssets f)
    (hU : 0 < f.unitsOutstanding) (hC : 0 ≤ f.newContribution)
    (hv : 0 < f.projectVariance) (hrho0 : 0 ≤ f.correlation)
    (hrho1 : f.correlation < 1) (hn : 1 < f.projectCount)
    (hR : 0 ≤ f.liquidReserve) (hA : 0 < f.illiquidAssets)
    (hphi0 : 0 < f.fireSalePrice) (hphi1 : f.fireSalePrice < 1)
    (hfee : 0 ≤ f.managementFee) (hcost : 0 ≤ f.operatingCost)
    (hS : 0 ≤ f.seniorClaim) (hJ : 0 ≤ f.juniorClaim)
    (hQ : 0 ≤ f.unitClaim) (hh0 : 0 ≤ f.holdingUnits)
    (hhU : f.holdingUnits < f.unitsOutstanding)
    (hpar : totalAssets f < f.fixedClaim)
    (loss : ℝ) (demand : ℝ)
    (hcover : requiredReserve loss demand ≤ f.liquidReserve) :
    postIssueNav f = navPerUnit f ∧ unitsIssuedAtNav f * postIssueNav f = f.newContribution ∧
    remainingAssets f f.holdingUnits
        / remainingUnits f f.holdingUnits = navPerUnit f ∧
    f.correlation * f.projectVariance ≤ pooledVariance f ∧ pooledVariance f < f.projectVariance ∧
    0 ≤ reserveSurplus f loss demand ∧ liquidationCapacity f < totalAssets f ∧
    netNavAfterCosts f (totalAssets f)
      = navPerUnit f - totalCosts f / f.unitsOutstanding ∧
    (resolutionTotal f f.lowAssetValue
      = min f.lowAssetValue (totalClaims f) ∨ f.lowAssetValue < 0) ∧
    (∀ paid : ℝ, paid ≤ totalAssets f → paid < f.fixedClaim) := by
  have hnav := nav_issuance_fairness (f := f) hT hU hC
  have hred := redemption_at_nav_neutral (f := f) hT hU hh0 hhU
  have hdiv := diversification_arithmetic (f := f) hv.le
    hrho0 hrho1.le hn.le
  have hres := reserve_adequacy_threshold (f := f) loss demand
  have hliq := liquidity_provision_and_capacity (f := f) hR
    hA.le hphi0 hphi1.le
  have hfee' := fees_and_costs (f := f) hU hfee hcost
  refine ⟨hnav.2.2.1, hnav.2.2.2.2.1, hred.2.1, hdiv.2.1,
    hdiv.2.2.2.1 hrho1 hv hn, hres.2.1.mp hcover, hliq.2.2.2.1 hphi1 hA, hfee'.2.2.2.1, ?_, ?_⟩
  · by_cases hx : 0 ≤ f.lowAssetValue
    · exact Or.inl (resolution_waterfall_exhaustion (f := f)
        hS hJ hQ f.lowAssetValue hx).2.2.2.2.2.2.1
    · exact Or.inr (by linarith [hx])
  · intro paid hpaid
    linarith [hpaid, hpar]
#print axioms OwnershipBasedFinancialIntermediation.ownership_based_financial_intermediation
/-- **Landed legs, cited whole.** Pool waterfall, loss conservation, par trilemma, NAV total and reserved par; pooling mean floor, variance floor and equicorrelated covariance sum; priority and pro-rata totals; reserve honouring, least reserve, sharpness, run incentive and full-run failure.
-/

theorem cited_intermediation_legs {ι Ω : Type*}
    [Fintype ι] [Fintype Ω] [DecidableEq ι]
    (P : ℕ) (cs caps : List ℕ) (Lnat : ℕ)
    (s : Finset ι) (D pay : ι → ℝ) (A : ℝ)
    (hpay : ∑ i ∈ s, pay i ≤ A) (hshort : A < ∑ i ∈ s, D i)
    (hD : 0 < ∑ i ∈ s, D i) (R : ℝ) (hR : ∑ i ∈ s, D i ≤ R)
    (π : Ω → ℝ) (hπ : ∀ ω : Ω, 0 ≤ π ω) (hπ1 : ∑ ω, π ω = 1)
    (losses : ι → Ω → ℝ) (bound : ℝ)
    (hcover : ∀ ω : Ω, 0 < π ω → Pooling.avg losses ω ≤ bound)
    (v rho N : ℝ) (hv : 0 ≤ v) (hrho : rho ≤ 1) (hN : 0 < N)
    (hcov : ∀ i : ι, ∀ j : ι, Pooling.cov π losses i j = if i = j then v else rho * v)
    (Ps : List ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hPs : ∀ Q ∈ Ps, 0 ≤ Q) (hpos : 0 < Ps.sum)
    (rhoR eb lb e l phi : ℝ) (he : 0 ≤ e) (hl : l ≤ 1)
    (heb1 : eb ≤ 1) (hlb1 : lb ≤ 1)
    (hguarantee : ReserveExit.rstar eb lb ≤ rhoR)
    (heb0 : 0 ≤ eb) (hsharp : rhoR < ReserveExit.rstar eb lb)
    (hrun : rhoR - l < e * (1 - l)) (hphi0 : 0 < phi)
    (hphi1 : phi < 1) (he1 : e < 1) (hrhoR : rhoR < 1) :
    (FinancingClaims.waterfall P cs).sum = min P cs.sum ∧ (FinancingClaims.waterfall Lnat caps).sum
        + (Lnat - caps.sum) = Lnat ∧ (∃ i ∈ s, pay i < D i) ∧ ∑ i ∈ s, A * D i / ∑ j ∈ s, D j = A ∧
    (∃ paid : ι → ℝ, (∀ i ∈ s, paid i = D i) ∧ ∑ i ∈ s, paid i ≤ R) ∧
    Pooling.mbar π losses ≤ bound ∧ rho * v ≤ rho * v + (1 - rho) * v / N ∧
    ∑ i, ∑ j, Pooling.cov π losses i j
      = (Fintype.card ι : ℝ)
        * ((Fintype.card ι : ℝ) * (rho * v) + (1 - rho) * v) ∧
    (PriorityWaterfall.pay Ps r).sum = min r Ps.sum ∧ (PriorityWaterfall.pay Ps r).sum
      = (PriorityWaterfall.prorata Ps r).sum ∧ (ReserveExit.Honoured rhoR l e
      ↔ e + (1 - e) * l ≤ rhoR) ∧ (∀ e' : ℝ, ∀ l' : ℝ, 0 ≤ e' → e' ≤ eb → l' ≤ lb →
      ReserveExit.Honoured rhoR l' e') ∧ ¬ ReserveExit.Honoured rhoR lb eb ∧
    ReserveExit.fireStay rhoR l e phi < 1 - l ∧ rhoR - l + phi * (1 - rhoR) < 1 * (1 - l) := by
  refine ⟨FinancingClaims.waterfall_sum P cs, FinancingClaims.loss_conservation Lnat caps,
    FinancingClaims.par_trilemma (s := s) (D := D) (pay := pay)
      (A := A) hpay hshort, FinancingClaims.nav_total (s := s) (D := D) (A := A) hD,
    FinancingClaims.reserved_par (s := s) (D := D) (R := R) hR,
    Pooling.mean_floor (Ω := Ω) (ι := ι) π hπ hπ1 losses
      bound hcover, Pooling.var_floor v rho N hv hrho hN,
    Pooling.cov_sum_equi (Ω := Ω) (ι := ι) π losses v rho hcov,
    PriorityWaterfall.total_priority Ps r hr hPs, PriorityWaterfall.same_total Ps r hr hPs hpos,
    ReserveExit.honoured_iff (ρ := rhoR) (ℓ := l) (e := e) he hl,
    ReserveExit.guarantee (ρ := rhoR) (eb := eb) (ℓb := lb)
      heb1 hlb1 hguarantee, ReserveExit.sharp (ρ := rhoR) (eb := eb) (ℓb := lb)
      heb0 hlb1 hsharp, ReserveExit.run_incentive (ρ := rhoR) (ℓ := l) (e := e)
      (φ := phi) hrun hphi0 hphi1 he1, ReserveExit.full_run_fails (ρ := rhoR) (ℓ := l) (φ := phi)
      hrhoR hphi1⟩
#print axioms OwnershipBasedFinancialIntermediation.cited_intermediation_legs
/-- Concrete witness fund: reserve `120`, illiquid `480`, units `300`, holder `30`, contribution `100`, `25` projects, variance `100`, correlation `1 / 4`, common loss `8`, buffer `90`, demand `60`, fire-sale price `1 / 2`, fee `18`, cost `12`, senior `200`, junior `150`, unit claim `400`, par `750`, states `320`/`900`, low probability `1 / 3`.
-/
noncomputable def witnessFund : OwnershipFund where
  liquidReserve := 120
  illiquidAssets := 480
  unitsOutstanding := 300
  holdingUnits := 30
  newContribution := 100
  projectCount := 25
  projectVariance := 100
  correlation := 1 / 4
  commonLossPerProject := 8
  protectionBuffer := 90
  redemptionDemand := 60
  fireSalePrice := 1 / 2
  managementFee := 18
  operatingCost := 12
  seniorClaim := 200
  juniorClaim := 150
  unitClaim := 400
  fixedClaim := 750
  lowAssetValue := 320
  highAssetValue := 900
  lowProb := 1 / 3
#print axioms OwnershipBasedFinancialIntermediation.witnessFund
/-- **Non-vacuity witness.** Every headline quantity at the witness numbers, headline hypotheses discharged in the statement itself.
-/

theorem witness_concrete :
    0 < totalAssets witnessFund ∧ 0 < witnessFund.unitsOutstanding ∧
    0 ≤ witnessFund.newContribution ∧ 0 < witnessFund.projectVariance ∧
    0 ≤ witnessFund.correlation ∧ witnessFund.correlation < 1 ∧
    1 < witnessFund.projectCount ∧ 0 ≤ witnessFund.liquidReserve ∧
    0 < witnessFund.illiquidAssets ∧ 0 < witnessFund.fireSalePrice ∧
    witnessFund.fireSalePrice < 1 ∧ 0 ≤ witnessFund.managementFee ∧
    0 ≤ witnessFund.operatingCost ∧ 0 ≤ witnessFund.seniorClaim ∧
    0 ≤ witnessFund.juniorClaim ∧ 0 ≤ witnessFund.unitClaim ∧ 0 ≤ witnessFund.holdingUnits ∧
    witnessFund.holdingUnits < witnessFund.unitsOutstanding ∧
    totalAssets witnessFund < witnessFund.fixedClaim ∧
    requiredReserve 40 60 ≤ witnessFund.liquidReserve ∧
    totalAssets witnessFund = 600 ∧ navPerUnit witnessFund = 2 ∧ unitsIssuedAtNav witnessFund = 50 ∧
    postIssueAssets witnessFund = 700 ∧
    postIssueUnits witnessFund = 350 ∧ postIssueNav witnessFund = 2 ∧
    unitsIssuedAtPrice witnessFund 1 = 100 ∧ postIssueNavAtPrice witnessFund 1 = 7 / 4 ∧
    redemptionPayment witnessFund 50 = 100 ∧ remainingAssets witnessFund 50 = 500 ∧
    remainingUnits witnessFund 50 = 250 ∧ pooledVariance witnessFund = 28 ∧
    witnessFund.correlation * witnessFund.projectVariance = 25 ∧
    pooledVarianceAt witnessFund 25 0 = 4 ∧ pooledVarianceAt witnessFund 25 1 = 100 ∧
    requiredReserve 40 60 = 100 ∧ reserveSurplus witnessFund 40 60 = 20 ∧
    liquidityCoverage witnessFund 60 = 2 ∧ liquidationCapacity witnessFund = 360 ∧
    fireSaleBookAmount witnessFund 300 = 360 ∧ fireSaleLoss witnessFund 300 = 180 ∧
    totalCosts witnessFund = 30 ∧ netAssetsAfterCosts witnessFund 600 = 570 ∧
    netNavAfterCosts witnessFund 600 = 19 / 10 ∧ holdingPayoff witnessFund 320 = 32 ∧
    holdingPayoff witnessFund 900 = 90 ∧ restPayoff witnessFund 320 = 288 ∧
    expectedAssets witnessFund = 2120 / 3 ∧ expectedHoldingPayoff witnessFund = 212 / 3 ∧
    fixedPayoff witnessFund 320 = 320 ∧ fixedPayoff witnessFund 900 = 750 ∧
    totalClaims witnessFund = 750 ∧ seniorPay witnessFund 320 = 200 ∧
    juniorPay witnessFund 320 = 120 ∧ unitPay witnessFund 320 = 0 ∧
    resolutionTotal witnessFund 320 = 320 ∧ seniorLoss witnessFund 320 = 0 ∧
    juniorLoss witnessFund 320 = 30 ∧ unitLoss witnessFund 320 = 400 ∧
    seniorPay witnessFund 900 = 200 ∧ juniorPay witnessFund 900 = 150 ∧
    unitPay witnessFund 900 = 400 ∧ resolutionTotal witnessFund 900 = 750 ∧
    correlatedLossTotal witnessFund = 200 ∧ earlyRedemptionPayoff witnessFund 100 = 100 ∧
    lateRedemptionCapacity witnessFund 100 = 260 ∧ lateRedemptionPayoff witnessFund 100 300 = 260 ∧
    300 - lateRedemptionPayoff witnessFund 100 300 = 40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [witnessFund, totalAssets, navPerUnit,
      unitsIssuedAtNav, postIssueAssets, postIssueUnits,
      postIssueNav, unitsIssuedAtPrice, postIssueNavAtPrice,
      redemptionPayment, remainingAssets, remainingUnits,
      pooledVariance, pooledVarianceAt, requiredReserve,
      reserveSurplus, liquidityCoverage, liquidationCapacity,
      fireSaleBookAmount, fireSaleLoss, totalCosts,
      netAssetsAfterCosts, netNavAfterCosts, holdingPayoff,
      restPayoff, expectedAssets, expectedHoldingPayoff,
      fixedPayoff, totalClaims, seniorPay, juniorPay, unitPay,
      resolutionTotal, seniorLoss, juniorLoss, unitLoss, correlatedLossTotal, earlyRedemptionPayoff,
      lateRedemptionCapacity, lateRedemptionPayoff]
#print axioms OwnershipBasedFinancialIntermediation.witness_concrete

/-- **Headline witness.** The witness fund satisfies every
hypothesis of `ownership_based_financial_intermediation`.
Issuance at net asset value is fair. Pooled variance is
below single project variance.
PARTIAL. OPEN derivation: fund size and fees chosen under
competition and runs. -/
theorem headline_witness :
    postIssueNav witnessFund = navPerUnit witnessFund ∧
    pooledVariance witnessFund
      < witnessFund.projectVariance ∧
    (∀ paid : ℝ, paid ≤ totalAssets witnessFund →
      paid < witnessFund.fixedClaim) := by
  have h := ownership_based_financial_intermediation
    (f := witnessFund)
    (by norm_num [totalAssets, witnessFund])
    (by norm_num [witnessFund]) (by norm_num [witnessFund])
    (by norm_num [witnessFund]) (by norm_num [witnessFund])
    (by norm_num [witnessFund]) (by norm_num [witnessFund])
    (by norm_num [witnessFund]) (by norm_num [witnessFund])
    (by norm_num [witnessFund]) (by norm_num [witnessFund])
    (by norm_num [witnessFund]) (by norm_num [witnessFund])
    (by norm_num [witnessFund]) (by norm_num [witnessFund])
    (by norm_num [witnessFund]) (by norm_num [witnessFund])
    (by norm_num [witnessFund])
    (by norm_num [totalAssets, witnessFund]) 10 20
    (by norm_num [requiredReserve, witnessFund])
  exact ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

#print axioms OwnershipBasedFinancialIntermediation.headline_witness

/-- **NEGATIVE.** Drop total assets below the fixed claim.
With a low fixed claim payment at total assets is not below
the claim. -/
theorem headline_NEGATIVE :
    ¬ ∀ paid : ℝ, paid ≤ totalAssets witnessFund →
      paid < ({ witnessFund with fixedClaim := 500 }).fixedClaim := by
  intro h
  have h600 := h 600 (by norm_num [totalAssets, witnessFund])
  norm_num [witnessFund] at h600

#print axioms OwnershipBasedFinancialIntermediation.headline_NEGATIVE

end OwnershipBasedFinancialIntermediation
