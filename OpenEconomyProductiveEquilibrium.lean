/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ImportedCapital
import EndogenousMoney
import FinancingClaims

/-!
# Open-economy productive equilibrium (Stage 1406)

Roadmap 1367--1416, Milestone 18 (1402--1406), Stage 1406, the milestone
capstone: joint equilibrium across multiple economies with trade, ownership
and cross-border financial claims. The landed base already has the pieces
separately: imported hardware leaves a foreign-exchange surplus whose least
foreign repayment share and home-retained remainder are stated exactly, with
net foreign exchange positive exactly at the stated bound
(`ImportedCapital.share_star`, `home_retained`, `nfx_pos_iff`, Stage 814);
money's price return and the real wealth identity are derived, not assumed
(`EndogenousMoney.price_return`, `cons_id`); and units issued at a stated
value recover exactly the amount raised, while claims above the assets
cannot all be paid at par (`FinancingClaims.units_value`, `par_trilemma`).
The neighbouring Milestone 18 stages state the parts in prose for this
capstone: trade and specialisation (1402), exchange-rate formation (1403),
cross-border ownership and settlement (1404), and sovereign and currency
risk (1405). What no landed stage joins is the joint question for two
productive economies at once: whether each goods market clears with its own
net exports, whether the two trade balances mirror each other, whether
capital and income flows mirror, whether the two overall balances can both
be positive, what cross-ownership entitles each side to and what profit
each side retains, at what rate the two price levels buy the same basket,
whether saving funds investment plus net lending in each economy, what
happens to the two reserves together, and where the boundaries lie -- both
economies in trade surplus at once, a goods gap in one economy, both
reserves rising from each other, and an income payment beyond the profit
share that funds it. This stage builds that join.

The restricted layer is two economies and one period. Home output,
consumption, investment, saving, asset value and profit are stated in home
currency; foreign output, consumption, investment, saving, asset value,
profit and all trade, capital, income and reserve flows are stated in
foreign currency; the nominal rate is home currency per unit of foreign
currency. Ownership is a share of asset value and of distributable profit
in each economy; there is no interest-bearing claim in the layer, only
productive output, ownership shares, profit entitlements, flows, reserves
and conversion at the stated rate. Equilibrium here means the stated
clearing and mirror conditions hold at the supplied numbers; it is checked,
not solved for.

**Results.**

* `two_economy_goods_clearing`: the home goods gap is output less
  consumption less investment less the home-currency value of net exports,
  and the foreign gap is output less consumption less investment less net
  exports in foreign currency; each gap is zero exactly when output equals
  the stated absorption, and extra output raises its gap by exactly the extra amount.
* `mirrored_trade_balances`: each trade balance is exports less imports;
  when foreign exports are home imports and foreign imports are home
  exports, the foreign balance is the negative of the home balance and the
  two sum to zero; a home surplus is then exactly a foreign deficit.
* `capital_and_income_mirror`: the home capital balance is inflow less
  outflow and the foreign capital component is its negative; net income
  receipts at home and abroad are negatives of each other; the capital and
  income components of the two overall balances sum to zero.
* `overall_balances_sum`: each overall balance is trade plus capital plus
  net income in foreign currency; the two overall balances sum to the two
  trade balances together, so under mirrored trade they sum to zero and a
  positive home overall balance is exactly a negative foreign one.
* `ownership_across_economies`: foreign-owned and domestic-owned values in
  the home asset sum to its value, and home-owned and foreign-owned values
  in the foreign asset sum to its value; each cross entitlement is the
  cross share times the other economy's profit; the net ownership position
  is home-owned value abroad less the foreign value of the foreign-owned
  home stake, zero at equal stakes.
* `parity_and_real_rate`: the parity rate is the home price level over the
  foreign price level and the real rate is the nominal rate times the
  foreign price level over the home price level; the real rate is one
  exactly when the nominal rate equals parity, above one exactly when the
  nominal rate is above parity, and below one exactly when it is below, at
  positive price levels.
* `savings_investment_and_net_lending`: home saving less investment less
  the home value of the trade balance is zero exactly when saving equals
  investment plus that value; foreign saving less investment less the
  foreign trade balance is zero exactly at the stated equality; extra
  saving raises each surplus by exactly the extra amount.
* `reserves_across_economies`: each next reserve is its reserve plus its
  overall balance; the two next reserves together are the two reserves
  together plus the two overall balances together, so under mirrored trade
  the combined reserve is unchanged; each next reserve is non-negative
  exactly when its deficit is within its reserve.
* `productive_ownership_reproduction`: retained profit in each economy is
  profit less the cross entitlement, which is exactly the domestic share of
  profit when the full entitlement is paid abroad; retained plus
  entitlement is profit in each economy; a higher cross share raises the
  entitlement at non-negative profit.
* `joint_equilibrium_conditions`: under zero goods gaps in both economies,
  mirrored trade and a nominal rate at parity, output equals absorption in
  both economies, the overall balances sum to zero, the real rate is one,
  and the combined reserve is unchanged.
* `scale_and_currency_units`: scaling both price levels by the same
  positive factor leaves parity unchanged; the home-currency value of the
  home trade balance is the rate times it, so at a positive rate its sign
  is the same in both currencies; converting that value back at the rate
  returns the foreign amount.
* `open_economy_productive_equilibrium` (headline): under the stated
  clearing, mirror and parity conditions, both goods markets clear, the
  trade and overall balances mirror, the real rate is one, retained profit
  is the domestic share in each economy at full entitlement payment, the
  combined reserve is unchanged, and a home overall surplus is a foreign
  overall deficit.
* `both_surplus_NEGATIVE` (NEGATIVE): home exports `60` against imports
  `35` give a home trade balance of `25`, and foreign exports `45` against
  imports `35` give a foreign balance of `10`; the two sum to `35`, not
  zero. Both economies cannot run a trade surplus against each other in
  this layer; one side's exports are the other side's imports.
* `goods_gap_NEGATIVE` (NEGATIVE): home output `900` against consumption
  `600`, investment `300` and net exports worth `100` home leaves a goods
  gap of `-100`. Absorption beyond output is not equilibrium, however the
  flows are labelled.
* `reserve_sum_NEGATIVE` (NEGATIVE): overall balances of `50` and `10` sum
  to `60`; reserves of `90` and `70` would rise together from `160` to
  `220`. In the mirrored layer the combined reserve is unchanged, so both
  reserves cannot rise from each other alone.
* `entitlement_beyond_profit_NEGATIVE` (NEGATIVE): a foreign share of
  `2 / 5` of home profit `200` entitles `80`, but an income payment of
  `120` home exceeds it by `40` and leaves retained profit `80` against a
  domestic share of `120`. Cross-ownership entitles a share of profit, not
  a fixed payment beyond it.
* `cited_open_economy_legs`: landed legs cited whole -- the least foreign
  share, home-retained surplus and net foreign-exchange condition for
  imported hardware (Stage 814), money's price return and real wealth
  identity (`EndogenousMoney`), and units at a stated value recovering the
  amount raised with par claims above assets leaving a holder short (`FinancingClaims`).
* `witness_concrete`: rate `4`, price levels `120` and `30`, parity `4`,
  real rate `1`; home output `1000`, consumption `600`, investment `300`,
  exports `60`, imports `35`, trade balance `25`, goods gap `0`; foreign
  output `500`, consumption `400`, investment `125`, exports `35`, imports
  `60`, trade balance `-25`, goods gap `0`; capital inflow `50`, outflow
  `30`, income receipts and payments `20` each, overall balances `45` and
  `-45`; reserves `90` and `70`, next reserves `135` and `25`; foreign
  share of the home asset `2 / 5` of `1000`, home share of the foreign
  asset `1 / 5` of `500`, net ownership position `0`; home profit `200`,
  entitlement `80`, retained `120`; foreign profit `100`, entitlement
  `20`, retained `80`; home saving `400`, foreign saving `100`.

**Supplied:** output, consumption, investment and saving in each economy,
exports and imports of each economy, the nominal rate, both price levels,
both cross-ownership shares, both asset values, both profits, capital
inflow and outflow, income receipts and payments, and both reserves.
**Derived:** both goods gaps, both trade balances, capital and net income
components, both overall balances and their sum, owned values and cross
entitlements in each economy, the net ownership position, parity and real
rates, saving-investment surpluses, both next reserves and their sum,
retained profit in each economy, and all four NEGATIVEs.

**Built on.** `ImportedCapital` (Stage 814), `EndogenousMoney`,
`FinancingClaims`, cited as proved there, not re-derived. Neighbouring
Milestone 18 stages 1402--1405 are prose-cited only, not imported.

**Status: PARTIAL.** The two-economy, one-period joint arithmetic is
complete as stated, and it closes Milestone 18 as a checked set of joint
conditions. Not yet joined: equilibrium solved for rather than checked at
supplied numbers, with prices, the rate and quantities as outcomes; many
economies, goods and sectors with supply chains between them; trade
quantities responding to the real rate (1402); rate formation (1403);
settlement and repatriation mechanics behind the flows (1404); sovereign
and currency risk when a balance cannot be paid (1405); dynamics of
ownership stocks and reserves as flows accumulate; empirical magnitudes for
any pair of economies; join to landed GE.

**Not claimed.** Outputs, flows, shares, prices and the rate are supplied
numbers, not measured economies or predicted equilibria; zero goods gaps
and mirrored balances at supplied numbers are not an existence theorem for
open-economy equilibrium; a unit real rate is an accounting identity at
supplied prices, not evidence that purchasing power parity holds; retained
profit as the domestic share is not a claim about distribution within
either economy; no number about any real country, currency or asset. -/

namespace OpenEconomyProductiveEquilibrium

noncomputable section

/-- Two productive economies, one period. Each field on its own line with its
own type. -/
structure TwoEconomySystem where
  homeOutputHome : ℝ
  homeConsumptionHome : ℝ
  homeInvestmentHome : ℝ
  homeExportsForeign : ℝ
  homeImportsForeign : ℝ
  foreignOutputForeign : ℝ
  foreignConsumptionForeign : ℝ
  foreignInvestmentForeign : ℝ
  foreignExportsForeign : ℝ
  foreignImportsForeign : ℝ
  nominalRate : ℝ
  homePriceLevel : ℝ
  foreignPriceLevel : ℝ
  foreignShareHomeAsset : ℝ
  homeShareForeignAsset : ℝ
  homeAssetValueHome : ℝ
  foreignAssetValueForeign : ℝ
  homeProfitHome : ℝ
  foreignProfitForeign : ℝ
  homeSavingsHome : ℝ
  foreignSavingsForeign : ℝ
  capitalInflowForeign : ℝ
  capitalOutflowForeign : ℝ
  incomeReceiptsForeign : ℝ
  incomePaymentsForeign : ℝ
  homeReserveForeign : ℝ
  foreignReserveForeign : ℝ

#print axioms OpenEconomyProductiveEquilibrium.TwoEconomySystem

/-- Value of a share of an asset or profit. -/
def shareValueOf (share : ℝ) (amount : ℝ) : ℝ := share * amount

#print axioms OpenEconomyProductiveEquilibrium.shareValueOf

/-- Home-currency value of a foreign-currency amount. -/
def homeValueOf (rate : ℝ) (amountForeign : ℝ) : ℝ := rate * amountForeign

#print axioms OpenEconomyProductiveEquilibrium.homeValueOf

/-- Foreign-currency value of a home-currency amount. -/
def foreignValueOf (rate : ℝ) (amountHome : ℝ) : ℝ := amountHome / rate

#print axioms OpenEconomyProductiveEquilibrium.foreignValueOf

/-- Home trade balance in foreign currency. -/
def homeTradeBalanceForeign (s : TwoEconomySystem) : ℝ :=
  s.homeExportsForeign - s.homeImportsForeign

#print axioms OpenEconomyProductiveEquilibrium.homeTradeBalanceForeign

/-- Foreign trade balance in foreign currency. -/
def foreignTradeBalanceForeign (s : TwoEconomySystem) : ℝ :=
  s.foreignExportsForeign - s.foreignImportsForeign

#print axioms OpenEconomyProductiveEquilibrium.foreignTradeBalanceForeign

/-- Home capital balance: inflow less outflow. -/
def homeCapitalBalanceForeign (s : TwoEconomySystem) : ℝ :=
  s.capitalInflowForeign - s.capitalOutflowForeign

#print axioms OpenEconomyProductiveEquilibrium.homeCapitalBalanceForeign

/-- Home overall balance in foreign currency. -/
def homeOverallBalanceForeign (s : TwoEconomySystem) : ℝ :=
  homeTradeBalanceForeign s + homeCapitalBalanceForeign s +
    s.incomeReceiptsForeign - s.incomePaymentsForeign

#print axioms OpenEconomyProductiveEquilibrium.homeOverallBalanceForeign

/-- Foreign overall balance in foreign currency. -/
def foreignOverallBalanceForeign (s : TwoEconomySystem) : ℝ :=
  foreignTradeBalanceForeign s - homeCapitalBalanceForeign s +
    s.incomePaymentsForeign - s.incomeReceiptsForeign

#print axioms OpenEconomyProductiveEquilibrium.foreignOverallBalanceForeign

/-- Parity rate from the two price levels. -/
def parityRateOf (homePrice : ℝ) (foreignPrice : ℝ) : ℝ := homePrice / foreignPrice

#print axioms OpenEconomyProductiveEquilibrium.parityRateOf

/-- Real rate from the nominal rate and the two price levels. -/
def realRateOf (rate : ℝ) (foreignPrice : ℝ) (homePrice : ℝ) : ℝ :=
  rate * foreignPrice / homePrice

#print axioms OpenEconomyProductiveEquilibrium.realRateOf

/-- Home goods gap in home currency. -/
def homeGoodsGapHome (s : TwoEconomySystem) : ℝ :=
  s.homeOutputHome - s.homeConsumptionHome - s.homeInvestmentHome -
    homeValueOf s.nominalRate (homeTradeBalanceForeign s)

#print axioms OpenEconomyProductiveEquilibrium.homeGoodsGapHome

/-- Foreign goods gap in foreign currency. -/
def foreignGoodsGapForeign (s : TwoEconomySystem) : ℝ :=
  s.foreignOutputForeign - s.foreignConsumptionForeign - s.foreignInvestmentForeign -
    foreignTradeBalanceForeign s

#print axioms OpenEconomyProductiveEquilibrium.foreignGoodsGapForeign

/-- The concrete witness system. -/
def witnessSystem : TwoEconomySystem where
  homeOutputHome := 1000
  homeConsumptionHome := 600
  homeInvestmentHome := 300
  homeExportsForeign := 60
  homeImportsForeign := 35
  foreignOutputForeign := 500
  foreignConsumptionForeign := 400
  foreignInvestmentForeign := 125
  foreignExportsForeign := 35
  foreignImportsForeign := 60
  nominalRate := 4
  homePriceLevel := 120
  foreignPriceLevel := 30
  foreignShareHomeAsset := 2 / 5
  homeShareForeignAsset := 1 / 5
  homeAssetValueHome := 1000
  foreignAssetValueForeign := 500
  homeProfitHome := 200
  foreignProfitForeign := 100
  homeSavingsHome := 400
  foreignSavingsForeign := 100
  capitalInflowForeign := 50
  capitalOutflowForeign := 30
  incomeReceiptsForeign := 20
  incomePaymentsForeign := 20
  homeReserveForeign := 90
  foreignReserveForeign := 70

#print axioms OpenEconomyProductiveEquilibrium.witnessSystem


/-- **Two-economy goods clearing.** Each goods gap is output less consumption
less investment less net exports in its own currency; each gap is zero
exactly when output equals the stated absorption, and extra output raises
its gap exactly. -/
theorem two_economy_goods_clearing (s : TwoEconomySystem) :
    (homeGoodsGapHome s = s.homeOutputHome -
      s.homeConsumptionHome - s.homeInvestmentHome -
      s.nominalRate * homeTradeBalanceForeign s) ∧
    (foreignGoodsGapForeign s = s.foreignOutputForeign - s.foreignConsumptionForeign -
      s.foreignInvestmentForeign - foreignTradeBalanceForeign s) ∧
    (homeGoodsGapHome s = 0 ↔ s.homeOutputHome = s.homeConsumptionHome +
        s.homeInvestmentHome + s.nominalRate * homeTradeBalanceForeign s) ∧
    (foreignGoodsGapForeign s = 0 ↔
      s.foreignOutputForeign = s.foreignConsumptionForeign +
        s.foreignInvestmentForeign + foreignTradeBalanceForeign s) ∧ (∀ (extra : ℝ),
      (s.homeOutputHome + extra) - s.homeConsumptionHome - s.homeInvestmentHome -
          s.nominalRate * homeTradeBalanceForeign s = homeGoodsGapHome s + extra) ∧
    (∀ (extra : ℝ), (s.foreignOutputForeign + extra) - s.foreignConsumptionForeign -
          s.foreignInvestmentForeign - foreignTradeBalanceForeign s =
        foreignGoodsGapForeign s + extra) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold homeGoodsGapHome homeValueOf
    constructor <;> intro h <;>
    linarith
  · unfold foreignGoodsGapForeign
    constructor <;> intro h <;>
    linarith
  · intro extra
    unfold homeGoodsGapHome homeValueOf
    ring
  · intro extra
    unfold foreignGoodsGapForeign
    ring

#print axioms OpenEconomyProductiveEquilibrium.two_economy_goods_clearing

/-- **Mirrored trade balances.** Each trade balance is exports less imports;
when foreign exports are home imports and foreign imports are home exports,
the foreign balance is the negative of the home balance, the two sum to
zero, and a home surplus is exactly a foreign deficit. -/
theorem mirrored_trade_balances (s : TwoEconomySystem) : (homeTradeBalanceForeign s =
      s.homeExportsForeign - s.homeImportsForeign) ∧ (foreignTradeBalanceForeign s =
      s.foreignExportsForeign - s.foreignImportsForeign) ∧
    (s.foreignExportsForeign = s.homeImportsForeign →
      s.foreignImportsForeign = s.homeExportsForeign → foreignTradeBalanceForeign s =
        -homeTradeBalanceForeign s) ∧ (s.foreignExportsForeign = s.homeImportsForeign →
      s.foreignImportsForeign = s.homeExportsForeign → homeTradeBalanceForeign s +
        foreignTradeBalanceForeign s = 0) ∧
    (s.foreignExportsForeign = s.homeImportsForeign →
      s.foreignImportsForeign = s.homeExportsForeign → (0 < homeTradeBalanceForeign s ↔
        foreignTradeBalanceForeign s < 0)) ∧ (homeTradeBalanceForeign s +
        foreignTradeBalanceForeign s =
      (s.homeExportsForeign + s.foreignExportsForeign) - (s.homeImportsForeign +
          s.foreignImportsForeign)) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro hexports himports
    unfold foreignTradeBalanceForeign homeTradeBalanceForeign
    rw [hexports, himports]
    ring
  · intro hexports himports
    unfold foreignTradeBalanceForeign homeTradeBalanceForeign
    rw [hexports, himports]
    ring
  · intro hexports himports
    have hmirror : foreignTradeBalanceForeign s =
        -homeTradeBalanceForeign s := by
      unfold foreignTradeBalanceForeign
          homeTradeBalanceForeign
      rw [hexports, himports]
      ring
    rw [hmirror]
    constructor <;> intro h <;>
    linarith
  · unfold homeTradeBalanceForeign
      foreignTradeBalanceForeign
    ring

#print axioms OpenEconomyProductiveEquilibrium.mirrored_trade_balances

/-- **Capital and income mirror.** The home capital balance is inflow less
outflow, positive exactly when inflow exceeds outflow; the foreign capital
component and the foreign net income component are the negatives of the
home components, so together they sum to zero. -/
theorem capital_and_income_mirror (s : TwoEconomySystem) :
    (homeCapitalBalanceForeign s = s.capitalInflowForeign - s.capitalOutflowForeign) ∧
    (0 < homeCapitalBalanceForeign s ↔
      s.capitalOutflowForeign < s.capitalInflowForeign) ∧
    (-homeCapitalBalanceForeign s = s.capitalOutflowForeign - s.capitalInflowForeign) ∧
    ((s.incomeReceiptsForeign - s.incomePaymentsForeign) + (s.incomePaymentsForeign -
          s.incomeReceiptsForeign) = 0) ∧ (homeCapitalBalanceForeign s +
        (-homeCapitalBalanceForeign s) = 0) ∧ (∀ (extra : ℝ),
      (s.capitalInflowForeign + extra) - s.capitalOutflowForeign =
        homeCapitalBalanceForeign s + extra) := by
  refine ⟨rfl, ?_, ?_, by ring, by ring, ?_⟩
  · unfold homeCapitalBalanceForeign
    constructor <;> intro h <;>
    linarith
  · unfold homeCapitalBalanceForeign
    ring
  · intro extra
    unfold homeCapitalBalanceForeign
    ring

#print axioms OpenEconomyProductiveEquilibrium.capital_and_income_mirror

/-- **Overall balances sum.** Each overall balance is trade plus capital plus
net income; the two overall balances sum to the two trade balances
together, so under mirrored trade they sum to zero and a positive home
overall balance is exactly a negative foreign one. -/
theorem overall_balances_sum (s : TwoEconomySystem) : (homeOverallBalanceForeign s =
      homeTradeBalanceForeign s + homeCapitalBalanceForeign s +
        s.incomeReceiptsForeign - s.incomePaymentsForeign) ∧
    (foreignOverallBalanceForeign s = foreignTradeBalanceForeign s -
        homeCapitalBalanceForeign s + s.incomePaymentsForeign -
        s.incomeReceiptsForeign) ∧ (homeOverallBalanceForeign s +
        foreignOverallBalanceForeign s = homeTradeBalanceForeign s +
        foreignTradeBalanceForeign s) ∧
    (s.foreignExportsForeign = s.homeImportsForeign →
      s.foreignImportsForeign = s.homeExportsForeign → homeOverallBalanceForeign s +
        foreignOverallBalanceForeign s = 0) ∧
    (s.foreignExportsForeign = s.homeImportsForeign →
      s.foreignImportsForeign = s.homeExportsForeign →
      (0 < homeOverallBalanceForeign s ↔ foreignOverallBalanceForeign s < 0)) ∧
    (homeOverallBalanceForeign s = 0 ↔ homeTradeBalanceForeign s +
          homeCapitalBalanceForeign s + s.incomeReceiptsForeign =
        s.incomePaymentsForeign) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold homeOverallBalanceForeign foreignOverallBalanceForeign
    ring
  · intro hexports himports
    have htrade : homeTradeBalanceForeign s +
        foreignTradeBalanceForeign s = 0 :=
      (mirrored_trade_balances s).2.2.2.1 hexports himports
    have hsum : homeOverallBalanceForeign s + foreignOverallBalanceForeign s =
        homeTradeBalanceForeign s + foreignTradeBalanceForeign s := by
      unfold homeOverallBalanceForeign foreignOverallBalanceForeign
      ring
    rw [hsum, htrade]
  · intro hexports himports
    have htrade : homeTradeBalanceForeign s + foreignTradeBalanceForeign s = 0 :=
      (mirrored_trade_balances s).2.2.2.1 hexports himports
    have hsum : homeOverallBalanceForeign s + foreignOverallBalanceForeign s =
        homeTradeBalanceForeign s + foreignTradeBalanceForeign s := by
      unfold homeOverallBalanceForeign foreignOverallBalanceForeign
      ring
    rw [← hsum] at htrade
    constructor <;> intro h <;>
    linarith
  · unfold homeOverallBalanceForeign
    constructor <;> intro h <;>
    linarith

#print axioms OpenEconomyProductiveEquilibrium.overall_balances_sum


/-- **Ownership across economies.** Owned values in each asset sum to its
value; each cross entitlement is the cross share times the other economy's
profit; the net ownership position is home-owned value abroad less the
foreign value of the foreign-owned home stake, zero at equal stakes. -/
theorem ownership_across_economies (s : TwoEconomySystem) :
    (shareValueOf s.foreignShareHomeAsset s.homeAssetValueHome +
        shareValueOf (1 - s.foreignShareHomeAsset)
          s.homeAssetValueHome = s.homeAssetValueHome) ∧
    (shareValueOf s.homeShareForeignAsset s.foreignAssetValueForeign +
        shareValueOf (1 - s.homeShareForeignAsset) s.foreignAssetValueForeign =
      s.foreignAssetValueForeign) ∧ (shareValueOf s.foreignShareHomeAsset
        s.homeProfitHome = s.foreignShareHomeAsset * s.homeProfitHome) ∧
    (shareValueOf s.homeShareForeignAsset s.foreignProfitForeign =
      s.homeShareForeignAsset * s.foreignProfitForeign) ∧
    (shareValueOf s.homeShareForeignAsset s.foreignAssetValueForeign -
        foreignValueOf s.nominalRate (shareValueOf s.foreignShareHomeAsset
            s.homeAssetValueHome) = s.homeShareForeignAsset *
          s.foreignAssetValueForeign -
        (s.foreignShareHomeAsset * s.homeAssetValueHome) / s.nominalRate) ∧
    (∀ (stake : ℝ), stake - stake = 0) ∧ (0 ≤ s.foreignShareHomeAsset →
      s.foreignShareHomeAsset ≤ 1 → 0 ≤ s.homeAssetValueHome →
      0 ≤ shareValueOf s.foreignShareHomeAsset s.homeAssetValueHome) := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · unfold shareValueOf
    ring
  · unfold shareValueOf
    ring
  · unfold shareValueOf foreignValueOf
    ring
  · intro stake
    ring
  · intro hshare0 _hshare1 hasset
    unfold shareValueOf
    exact mul_nonneg hshare0 hasset

#print axioms OpenEconomyProductiveEquilibrium.ownership_across_economies

/-- **Parity and the real rate.** The real rate is one exactly when the
nominal rate equals parity, above one exactly when the nominal rate is
above parity, and below one exactly when it is below, at positive price
levels; the deviation from parity is the nominal rate less parity. -/
theorem parity_and_real_rate (s : TwoEconomySystem) :
    (0 < s.homePriceLevel → 0 < s.foreignPriceLevel →
      (realRateOf s.nominalRate s.foreignPriceLevel s.homePriceLevel = 1 ↔
        s.nominalRate = parityRateOf s.homePriceLevel s.foreignPriceLevel)) ∧
    (0 < s.homePriceLevel → 0 < s.foreignPriceLevel →
      (1 < realRateOf s.nominalRate s.foreignPriceLevel s.homePriceLevel ↔
        parityRateOf s.homePriceLevel s.foreignPriceLevel < s.nominalRate)) ∧
    (0 < s.homePriceLevel → 0 < s.foreignPriceLevel →
      (realRateOf s.nominalRate s.foreignPriceLevel s.homePriceLevel < 1 ↔
        s.nominalRate < parityRateOf s.homePriceLevel s.foreignPriceLevel)) ∧
    (parityRateOf s.homePriceLevel s.foreignPriceLevel =
      s.homePriceLevel / s.foreignPriceLevel) ∧ (∀ (rate : ℝ), rate -
        parityRateOf s.homePriceLevel s.foreignPriceLevel = 0 ↔
      rate = parityRateOf s.homePriceLevel s.foreignPriceLevel) := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · intro hhome hforeign
    unfold realRateOf parityRateOf
    rw [div_eq_iff (ne_of_gt hhome), eq_div_iff (ne_of_gt hforeign)]
    constructor <;> intro h <;> nlinarith [h]
  · intro hhome hforeign
    unfold realRateOf parityRateOf
    rw [lt_div_iff₀ hhome, div_lt_iff₀ hforeign]
    constructor <;> intro h <;> nlinarith [h]
  · intro hhome hforeign
    unfold realRateOf parityRateOf
    rw [div_lt_iff₀ hhome, lt_div_iff₀ hforeign]
    constructor <;> intro h <;> nlinarith [h]
  · intro rate
    constructor <;> intro h <;>
    linarith

#print axioms OpenEconomyProductiveEquilibrium.parity_and_real_rate

/-- **Saving, investment and net lending.** Home saving less investment less
the home value of the trade balance is zero exactly when saving equals
investment plus that value; the foreign statement is the same in foreign
currency; extra saving raises each surplus exactly. -/
theorem savings_investment_and_net_lending (s : TwoEconomySystem) :
    (s.homeSavingsHome - s.homeInvestmentHome -
          s.nominalRate * homeTradeBalanceForeign s = 0 ↔
      s.homeSavingsHome = s.homeInvestmentHome +
        s.nominalRate * homeTradeBalanceForeign s) ∧ (s.foreignSavingsForeign -
          s.foreignInvestmentForeign - foreignTradeBalanceForeign s = 0 ↔
      s.foreignSavingsForeign = s.foreignInvestmentForeign +
          foreignTradeBalanceForeign s) ∧ (∀ (extra : ℝ),
      (s.homeSavingsHome + extra) - s.homeInvestmentHome -
          s.nominalRate * homeTradeBalanceForeign s =
        (s.homeSavingsHome - s.homeInvestmentHome -
          s.nominalRate * homeTradeBalanceForeign s) + extra) ∧ (∀ (extra : ℝ),
      (s.foreignSavingsForeign + extra) - s.foreignInvestmentForeign -
          foreignTradeBalanceForeign s = (s.foreignSavingsForeign -
          s.foreignInvestmentForeign - foreignTradeBalanceForeign s) + extra) ∧
    (0 < s.homeSavingsHome - s.homeInvestmentHome -
          s.nominalRate * homeTradeBalanceForeign s ↔ s.homeInvestmentHome +
          s.nominalRate * homeTradeBalanceForeign s < s.homeSavingsHome) ∧
    (s.homeSavingsHome - s.homeInvestmentHome =
      s.nominalRate * homeTradeBalanceForeign s →
      s.homeSavingsHome - s.homeInvestmentHome -
        s.nominalRate * homeTradeBalanceForeign s = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;>
    linarith
  · constructor <;> intro h <;>
    linarith
  · intro extra
    ring
  · intro extra
    ring
  · constructor <;> intro h <;>
    linarith
  · intro h
    linarith

#print axioms OpenEconomyProductiveEquilibrium.savings_investment_and_net_lending

/-- **Reserves across economies.** Each next reserve is its reserve plus its
overall balance; the two next reserves together are the two reserves
together plus the two overall balances together, unchanged under mirrored
trade; each next reserve is non-negative exactly when its deficit is within
its reserve. -/
theorem reserves_across_economies (s : TwoEconomySystem) :
    ((s.homeReserveForeign + homeOverallBalanceForeign s) + (s.foreignReserveForeign +
          foreignOverallBalanceForeign s) =
      (s.homeReserveForeign + s.foreignReserveForeign) + (homeOverallBalanceForeign s +
          foreignOverallBalanceForeign s)) ∧
    (s.foreignExportsForeign = s.homeImportsForeign →
      s.foreignImportsForeign = s.homeExportsForeign → (s.homeReserveForeign +
            homeOverallBalanceForeign s) + (s.foreignReserveForeign +
            foreignOverallBalanceForeign s) =
        s.homeReserveForeign + s.foreignReserveForeign) ∧ (0 ≤ s.homeReserveForeign +
          homeOverallBalanceForeign s ↔ -homeOverallBalanceForeign s ≤
        s.homeReserveForeign) ∧ (0 ≤ s.foreignReserveForeign +
          foreignOverallBalanceForeign s ↔ -foreignOverallBalanceForeign s ≤
        s.foreignReserveForeign) ∧ (homeOverallBalanceForeign s = 0 →
      s.homeReserveForeign + homeOverallBalanceForeign s = s.homeReserveForeign) ∧
    (∀ (extra : ℝ), (s.homeReserveForeign + extra) + homeOverallBalanceForeign s =
        (s.homeReserveForeign + homeOverallBalanceForeign s) + extra) := by
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_⟩
  · intro hexports himports
    have hsum : homeOverallBalanceForeign s + foreignOverallBalanceForeign s = 0 :=
      (overall_balances_sum s).2.2.2.1 hexports himports
    linarith
  · constructor <;> intro h <;>
    linarith
  · constructor <;> intro h <;>
    linarith
  · intro hbalance
    rw [hbalance]
    ring
  · intro extra
    ring

#print axioms OpenEconomyProductiveEquilibrium.reserves_across_economies


/-- **Productive ownership reproduction.** Retained profit in each economy is
profit less the cross entitlement, exactly the domestic share of profit at
full entitlement payment; retained plus entitlement is profit; a higher
cross share raises the entitlement at non-negative profit. -/
theorem productive_ownership_reproduction (s : TwoEconomySystem) : (s.homeProfitHome -
        shareValueOf s.foreignShareHomeAsset s.homeProfitHome =
      shareValueOf (1 - s.foreignShareHomeAsset) s.homeProfitHome) ∧
    (s.foreignProfitForeign - shareValueOf s.homeShareForeignAsset
          s.foreignProfitForeign = shareValueOf (1 - s.homeShareForeignAsset)
        s.foreignProfitForeign) ∧ (shareValueOf (1 - s.foreignShareHomeAsset)
          s.homeProfitHome + shareValueOf s.foreignShareHomeAsset
          s.homeProfitHome = s.homeProfitHome) ∧
    (shareValueOf (1 - s.homeShareForeignAsset) s.foreignProfitForeign +
        shareValueOf s.homeShareForeignAsset s.foreignProfitForeign =
      s.foreignProfitForeign) ∧ (∀ (share₁ : ℝ), ∀ (share₂ : ℝ),
      share₁ ≤ share₂ → 0 ≤ s.homeProfitHome → shareValueOf share₁ s.homeProfitHome ≤
        shareValueOf share₂ s.homeProfitHome) ∧ (∀ (payment : ℝ),
      payment ≤ shareValueOf s.foreignShareHomeAsset s.homeProfitHome →
      shareValueOf (1 - s.foreignShareHomeAsset) s.homeProfitHome ≤
        s.homeProfitHome - payment) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold shareValueOf
    ring
  · unfold shareValueOf
    ring
  · unfold shareValueOf
    ring
  · unfold shareValueOf
    ring
  · intro share₁ share₂ hshare hprofit
    unfold shareValueOf
    exact mul_le_mul_of_nonneg_right hshare hprofit
  · intro payment hpayment
    unfold shareValueOf at hpayment ⊢
    nlinarith [hpayment]

#print axioms OpenEconomyProductiveEquilibrium.productive_ownership_reproduction

/-- **Joint equilibrium conditions.** Under zero goods gaps in both
economies, mirrored trade and a nominal rate at parity, output equals
absorption in both economies, the overall balances sum to zero, the real
rate is one, and the combined reserve is unchanged. -/
theorem joint_equilibrium_conditions (s : TwoEconomySystem) : (homeGoodsGapHome s = 0 →
      foreignGoodsGapForeign s = 0 → s.foreignExportsForeign = s.homeImportsForeign →
      s.foreignImportsForeign = s.homeExportsForeign →
      0 < s.homePriceLevel → 0 < s.foreignPriceLevel →
      s.nominalRate = parityRateOf s.homePriceLevel s.foreignPriceLevel →
      (s.homeOutputHome = s.homeConsumptionHome + s.homeInvestmentHome +
          s.nominalRate * homeTradeBalanceForeign s) ∧ (s.foreignOutputForeign =
          s.foreignConsumptionForeign + s.foreignInvestmentForeign +
          foreignTradeBalanceForeign s) ∧ (homeOverallBalanceForeign s +
          foreignOverallBalanceForeign s = 0) ∧
      (realRateOf s.nominalRate s.foreignPriceLevel s.homePriceLevel = 1) ∧
      ((s.homeReserveForeign + homeOverallBalanceForeign s) + (s.foreignReserveForeign +
            foreignOverallBalanceForeign s) =
        s.homeReserveForeign + s.foreignReserveForeign)) ∧ (homeGoodsGapHome s = 0 →
      s.homeOutputHome = s.homeConsumptionHome + s.homeInvestmentHome +
        s.nominalRate * homeTradeBalanceForeign s) ∧
    (s.foreignExportsForeign = s.homeImportsForeign →
      s.foreignImportsForeign = s.homeExportsForeign → homeTradeBalanceForeign s +
        foreignTradeBalanceForeign s = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hhome hforeign hexports himports hhomeprice hforeignprice hparity
    have hclearing := two_economy_goods_clearing s
    have hoverall := overall_balances_sum s
    have hrate := parity_and_real_rate s
    have hreserves := reserves_across_economies s
    refine ⟨hclearing.2.2.1.1 hhome,
      hclearing.2.2.2.1.1 hforeign, hoverall.2.2.2.1 hexports himports,
      (hrate.1 hhomeprice hforeignprice).2 hparity, hreserves.2.1 hexports himports⟩
  · intro hhome
    exact (two_economy_goods_clearing s).2.2.1.1 hhome
  · intro hexports himports
    exact (mirrored_trade_balances s).2.2.2.1 hexports himports

#print axioms OpenEconomyProductiveEquilibrium.joint_equilibrium_conditions

/-- **Scale and currency units.** Scaling both price levels by the same
positive factor leaves parity unchanged; the home value of the home trade
balance is the rate times it, with the same sign at a positive rate;
converting that value back at the rate returns the foreign amount. -/
theorem scale_and_currency_units (s : TwoEconomySystem) : (∀ (factor : ℝ), factor ≠ 0 →
      parityRateOf (factor * s.homePriceLevel) (factor * s.foreignPriceLevel) =
        parityRateOf s.homePriceLevel s.foreignPriceLevel) ∧ (homeValueOf s.nominalRate
        (homeTradeBalanceForeign s) = s.nominalRate * homeTradeBalanceForeign s) ∧
    (0 < s.nominalRate → (0 < homeValueOf s.nominalRate (homeTradeBalanceForeign s) ↔
        0 < homeTradeBalanceForeign s)) ∧ (0 < s.nominalRate →
      foreignValueOf s.nominalRate (homeValueOf s.nominalRate
            (homeTradeBalanceForeign s)) = homeTradeBalanceForeign s) ∧ (∀ (factor : ℝ),
      homeValueOf s.nominalRate (factor * homeTradeBalanceForeign s) =
        factor * homeValueOf s.nominalRate (homeTradeBalanceForeign s)) ∧
    (homeTradeBalanceForeign s = 0 → homeValueOf s.nominalRate
        (homeTradeBalanceForeign s) = 0) := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro factor hfactor
    unfold parityRateOf
    exact mul_div_mul_left _ _ hfactor
  · intro hrate
    unfold homeValueOf
    constructor
    · intro h
      by_contra hcon
      have hle : homeTradeBalanceForeign s ≤ 0 := le_of_not_gt hcon
      have hnonpos : s.nominalRate * homeTradeBalanceForeign s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hrate.le hle
      linarith
    · intro h
      exact mul_pos hrate h
  · intro hrate
    unfold foreignValueOf homeValueOf
    exact mul_div_cancel_left₀ _ hrate.ne'
  · intro factor
    unfold homeValueOf
    ring
  · intro hbalance
    unfold homeValueOf
    rw [hbalance]
    ring

#print axioms OpenEconomyProductiveEquilibrium.scale_and_currency_units

/-- **Headline: open-economy productive equilibrium.** Under the stated
clearing, mirror and parity conditions, both goods markets clear, the trade
and overall balances mirror, the real rate is one, retained profit is the
domestic share in each economy, the combined reserve is unchanged, and a
home overall surplus is a foreign overall deficit. -/
theorem open_economy_productive_equilibrium (s : TwoEconomySystem) :
    (homeGoodsGapHome s = 0 → foreignGoodsGapForeign s = 0 →
      s.foreignExportsForeign = s.homeImportsForeign →
      s.foreignImportsForeign = s.homeExportsForeign →
      0 < s.homePriceLevel → 0 < s.foreignPriceLevel →
      s.nominalRate = parityRateOf s.homePriceLevel s.foreignPriceLevel →
      (s.homeOutputHome = s.homeConsumptionHome + s.homeInvestmentHome +
          s.nominalRate * homeTradeBalanceForeign s) ∧ (s.foreignOutputForeign =
          s.foreignConsumptionForeign + s.foreignInvestmentForeign +
          foreignTradeBalanceForeign s) ∧ (foreignTradeBalanceForeign s =
          -homeTradeBalanceForeign s) ∧ (homeOverallBalanceForeign s +
          foreignOverallBalanceForeign s = 0) ∧
      (realRateOf s.nominalRate s.foreignPriceLevel s.homePriceLevel = 1) ∧
      (s.homeProfitHome - shareValueOf s.foreignShareHomeAsset s.homeProfitHome =
        shareValueOf (1 - s.foreignShareHomeAsset) s.homeProfitHome) ∧
      ((s.homeReserveForeign + homeOverallBalanceForeign s) + (s.foreignReserveForeign +
            foreignOverallBalanceForeign s) =
        s.homeReserveForeign + s.foreignReserveForeign) ∧
      (0 < homeOverallBalanceForeign s ↔ foreignOverallBalanceForeign s < 0)) ∧
    (shareValueOf s.foreignShareHomeAsset s.homeAssetValueHome +
        shareValueOf (1 - s.foreignShareHomeAsset)
          s.homeAssetValueHome = s.homeAssetValueHome) ∧
    (s.homeSavingsHome - s.homeInvestmentHome -
          s.nominalRate * homeTradeBalanceForeign s = 0 ↔
      s.homeSavingsHome = s.homeInvestmentHome +
        s.nominalRate * homeTradeBalanceForeign s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hhome hforeign hexports himports hhomeprice hforeignprice hparity
    have hjoint := (joint_equilibrium_conditions s).1
      hhome hforeign hexports himports hhomeprice hforeignprice hparity
    have htrade := mirrored_trade_balances s
    have hoverall := overall_balances_sum s
    have hretained := productive_ownership_reproduction s
    refine ⟨hjoint.1, hjoint.2.1,
      htrade.2.2.1 hexports himports, hjoint.2.2.1,
      hjoint.2.2.2.1, hretained.1, hjoint.2.2.2.2, hoverall.2.2.2.2.1 hexports himports⟩
  · exact (ownership_across_economies s).1
  · exact (savings_investment_and_net_lending s).1

#print axioms OpenEconomyProductiveEquilibrium.open_economy_productive_equilibrium


/-- **NEGATIVE: both in surplus.** Home exports `60`, imports `35`: balance
`25`. Foreign exports `45`, imports `35`: balance `10`. The two sum to
`35`, not zero. -/
theorem both_surplus_NEGATIVE : ((60 : ℝ) - 35 = 25) ∧
    ((45 : ℝ) - 35 = 10) ∧ ((60 : ℝ) - 35 + (45 - 35) = 35) ∧
    ((60 : ℝ) - 35 + (45 - 35) ≠ 0) ∧ (0 < (60 : ℝ) - 35 ∧ 0 < (45 : ℝ) - 35) ∧
    (∀ (homeBalance : ℝ), ∀ (foreignBalance : ℝ), foreignBalance = -homeBalance →
      homeBalance + foreignBalance = 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro homeBalance foreignBalance hmirror
  rw [hmirror]
  ring

#print axioms OpenEconomyProductiveEquilibrium.both_surplus_NEGATIVE

/-- **NEGATIVE: goods gap.** Home output `900`, consumption `600`, investment
`300`, net exports worth `100` home: gap `-100`, absorption `1000` against
output `900`. -/
theorem goods_gap_NEGATIVE : ((900 : ℝ) - 600 - 300 - 100 = -100) ∧
    ((600 : ℝ) + 300 + 100 = 1000) ∧ ((900 : ℝ) - 600 - 300 - 100 < 0) ∧
    ((1000 : ℝ) - 900 = 100) ∧ (homeValueOf 4 (60 - 35) = 100) ∧
    (∀ (output : ℝ), ∀ (absorption : ℝ),
      output < absorption → output - absorption < 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [homeValueOf]
  · intro output absorption hgap
    linarith

#print axioms OpenEconomyProductiveEquilibrium.goods_gap_NEGATIVE

/-- **NEGATIVE: reserve sum.** Overall balances `50` and `10` sum to `60`;
reserves `90` and `70` would rise together from `160` to `220`, an increase
of exactly the combined balance. -/
theorem reserve_sum_NEGATIVE :
    ((50 : ℝ) + 10 = 60) ∧ ((90 : ℝ) + 70 = 160) ∧ (((90 : ℝ) + 50) + (70 + 10) = 220) ∧
    (((90 : ℝ) + 50) + (70 + 10) - (90 + 70) = 60) ∧ ((160 : ℝ) < 220) ∧
    (∀ (homeBalance : ℝ), ∀ (foreignBalance : ℝ), homeBalance + foreignBalance = 0 →
      ¬ (0 < homeBalance ∧ 0 < foreignBalance)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro homeBalance foreignBalance hsum hboth
  linarith [hboth.1, hboth.2]

#print axioms OpenEconomyProductiveEquilibrium.reserve_sum_NEGATIVE

/-- **NEGATIVE: entitlement beyond profit.** A share of `2 / 5` of profit
`200` entitles `80`; a payment of `120` exceeds it by `40` and leaves
retained profit `80` against the domestic share `120`. -/
theorem entitlement_beyond_profit_NEGATIVE : (shareValueOf (2 / 5) 200 = 80) ∧
    ((120 : ℝ) - shareValueOf (2 / 5) 200 = 40) ∧ ((200 : ℝ) - 120 = 80) ∧
    (shareValueOf (1 - 2 / 5) 200 = 120) ∧
    ((200 : ℝ) - 120 < shareValueOf (1 - 2 / 5) 200) ∧
    (∀ (entitlement : ℝ), ∀ (payment : ℝ),
      entitlement < payment → 0 < payment - entitlement) := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_, ?_⟩
  · norm_num [shareValueOf]
  · norm_num [shareValueOf]
  · norm_num [shareValueOf]
  · norm_num [shareValueOf]
  · intro entitlement payment hgt
    linarith

#print axioms OpenEconomyProductiveEquilibrium.entitlement_beyond_profit_NEGATIVE

/-- **Cited landed legs.** The least foreign share, home-retained surplus
and net foreign-exchange condition for imported hardware; money's price
return and real wealth identity; units at a stated value recovering the
amount raised, and par claims above assets leaving a holder short. -/
theorem cited_open_economy_legs : (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ),
      ∀ (T : ℝ), 0 < ImportedCapital.m p o δ c → c / T / ImportedCapital.m p o δ c *
            ImportedCapital.m p o δ c = c / T ∧ (c / T / ImportedCapital.m p o δ c ≤ 1 ↔
          c / T ≤ ImportedCapital.m p o δ c)) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ), ∀ (T : ℝ),
      0 < ImportedCapital.m p o δ c → (1 - c / T / ImportedCapital.m p o δ c) *
          ImportedCapital.m p o δ c = ImportedCapital.m p o δ c - c / T) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ), ∀ (T : ℝ), ∀ (f : ℝ),
      0 < ImportedCapital.m p o δ c - c / T - f ↔ f < p - o - δ * c - c / T) ∧
    (∀ (M0 : ℝ), ∀ (N0 : ℝ), ∀ (G : ℝ), ∀ (μ : ℝ), ∀ (m : ℝ),
      0 < M0 → 0 < N0 → 0 < G → -1 < μ → 0 < m → ∀ (t : ℕ),
        EndogenousMoney.price M0 N0 G μ m t /
            EndogenousMoney.price M0 N0 G μ m (t + 1) = EndogenousMoney.ret G μ) ∧
    (∀ (G : ℝ), ∀ (μ : ℝ), ∀ (y : ℝ), ∀ (m : ℝ), -1 < μ → y + EndogenousMoney.tr G μ m +
          EndogenousMoney.ret G μ * m = y + G * m) ∧
    (∀ {m : ℝ}, ∀ {v : ℝ}, 0 < v → (m / v) * v = m) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ) (pay : ι → ℝ) (A : ℝ),
      (∑ i ∈ s, pay i) ≤ A → A < (∑ i ∈ s, D i) → ∃ i ∈ s, pay i < D i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p o δ c T hm
    exact ImportedCapital.share_star (p := p) (o := o) (δ := δ) (c := c) (T := T) hm
  · intro p o δ c T hm
    exact ImportedCapital.home_retained (p := p) (o := o)
      (δ := δ) (c := c) (T := T) hm
  · intro p o δ c T f
    exact ImportedCapital.nfx_pos_iff p o δ c T f
  · intro M0 N0 G μ m hM hN hG hμ hm t
    exact EndogenousMoney.price_return (M0 := M0)
      (N0 := N0) (G := G) (μ := μ) (m := m) hM hN hG hμ hm t
  · intro G μ y m hμ
    exact EndogenousMoney.cons_id (G := G) (μ := μ) (y := y) (m := m) hμ
  · intro m v hv
    exact FinancingClaims.units_value (m := m) (v := v) hv
  · intro ι s D pay A hpay hshort
    exact FinancingClaims.par_trilemma (ι := ι) s D pay A
      hpay hshort

#print axioms OpenEconomyProductiveEquilibrium.cited_open_economy_legs

/-- **Concrete witness.** Parity and nominal rate `4`, real rate `1`; home
trade balance `25`, foreign `-25`, both goods gaps `0`; capital balance
`20`, overall balances `45` and `-45`; next reserves `135` and `25`;
entitlements `80` and `20`, retained profit `120` and `80`; net ownership
position `0`; saving surpluses zero in both economies. -/
theorem witness_concrete :
    (parityRateOf witnessSystem.homePriceLevel witnessSystem.foreignPriceLevel = 4) ∧
    (realRateOf witnessSystem.nominalRate witnessSystem.foreignPriceLevel
      witnessSystem.homePriceLevel = 1) ∧ (homeTradeBalanceForeign witnessSystem = 25) ∧
    (foreignTradeBalanceForeign witnessSystem = -25) ∧
    (homeGoodsGapHome witnessSystem = 0) ∧ (foreignGoodsGapForeign witnessSystem = 0) ∧
    (homeCapitalBalanceForeign witnessSystem = 20) ∧
    (homeOverallBalanceForeign witnessSystem = 45) ∧
    (foreignOverallBalanceForeign witnessSystem = -45) ∧
    (witnessSystem.homeReserveForeign + homeOverallBalanceForeign witnessSystem = 135) ∧
    (witnessSystem.foreignReserveForeign +
      foreignOverallBalanceForeign witnessSystem = 25) ∧
    (shareValueOf witnessSystem.foreignShareHomeAsset
      witnessSystem.homeProfitHome = 80) ∧ (witnessSystem.homeProfitHome -
      shareValueOf witnessSystem.foreignShareHomeAsset
        witnessSystem.homeProfitHome = 120) ∧
    (shareValueOf witnessSystem.homeShareForeignAsset
      witnessSystem.foreignProfitForeign = 20) ∧ (witnessSystem.foreignProfitForeign -
      shareValueOf witnessSystem.homeShareForeignAsset
        witnessSystem.foreignProfitForeign = 80) ∧
    (shareValueOf witnessSystem.homeShareForeignAsset
          witnessSystem.foreignAssetValueForeign -
        foreignValueOf witnessSystem.nominalRate
          (shareValueOf witnessSystem.foreignShareHomeAsset
            witnessSystem.homeAssetValueHome) = 0) ∧ (witnessSystem.homeSavingsHome -
        witnessSystem.homeInvestmentHome - witnessSystem.nominalRate *
          homeTradeBalanceForeign witnessSystem = 0) ∧
    (witnessSystem.foreignSavingsForeign - witnessSystem.foreignInvestmentForeign -
        foreignTradeBalanceForeign witnessSystem = 0) ∧
    (shareValueOf witnessSystem.foreignShareHomeAsset
      witnessSystem.homeAssetValueHome = 400) ∧
    (shareValueOf witnessSystem.homeShareForeignAsset
      witnessSystem.foreignAssetValueForeign = 100) ∧
    (witnessSystem.foreignExportsForeign = witnessSystem.homeImportsForeign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [parityRateOf, realRateOf,
      homeTradeBalanceForeign, foreignTradeBalanceForeign,
      homeGoodsGapHome, foreignGoodsGapForeign,
      homeCapitalBalanceForeign, homeOverallBalanceForeign,
      foreignOverallBalanceForeign, shareValueOf,
      foreignValueOf, homeValueOf, witnessSystem]

#print axioms OpenEconomyProductiveEquilibrium.witness_concrete

end

end OpenEconomyProductiveEquilibrium
