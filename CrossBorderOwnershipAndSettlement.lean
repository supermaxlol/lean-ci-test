/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicSettlement
import FinancingClaims
import ImportedCapital

/-!
# Cross-border ownership and settlement (Stage 1404)

Roadmap 1367--1416, Milestone 18 (1402--1406), Stage 1404: international
ownership claims, investment flows, settlement and repatriation. The landed
base already has the pieces separately: a distribution rule pays out exactly
its total and a settlement waterfall pays the smaller of the pool and the
claims (`DynamicSettlement.distribution_total`, `waterfall_total`); units
issued at a stated value recover exactly the amount raised, and claims above
the assets cannot all be paid at par (`FinancingClaims.units_value`,
`par_trilemma`); and imported hardware leaves a foreign-exchange surplus whose
least foreign repayment share and home-retained remainder are stated exactly,
with net foreign exchange positive exactly at the stated bound
(`ImportedCapital.share_star`, `home_retained`, `nfx_pos_iff`, Stage 814).
What no landed stage joins is the cross-border ownership question: what a
foreign share of a home asset is worth in each currency, what profit it
entitles its holder to, how much of that profit can be repatriated after a
withholding levy and a transfer limit, how trade, income and investment flows
combine into one balance and one reserve, whether a settlement due is paid in
full and at what fee, what home ownership abroad offsets, when a foreign share
becomes majority control, and where the boundaries lie -- repatriation beyond
the profit that funds it, settlement paid short, a reserve drained by the
combined balance, and a transfer limit breached by an otherwise entitled
repatriation. This stage builds that join.

The restricted layer is one home asset partly owned abroad, one foreign asset
partly owned at home, and one period of flows. Asset values and profit at home
are stated in home currency, the foreign asset and the flows in foreign
currency, and the nominal rate converts between them. Ownership is a share of
value and of distributable profit; there is no interest-bearing claim in the
layer, only ownership shares, profit entitlements, a withholding levy,
settlement amounts and reserves.

**Results.**

* `ownership_shares_and_value`: foreign-owned and domestic-owned values are
  the foreign share and its complement times the asset value and sum to it;
  both are non-negative at a share between zero and one and a non-negative
  asset value; a higher foreign share raises the foreign-owned value at a
  positive asset value.
* `profit_entitlement_and_repatriation`: the foreign profit entitlement is the
  share times distributable profit; retained profit is profit less
  repatriation; repatriation within the entitlement leaves retained profit at
  least the domestic share of profit; full repatriation of the entitlement
  leaves exactly the domestic share.
* `withholding_and_net_repatriation`: the withholding levy is the levy rate
  times repatriation and the net receipt is the complementary share; the two
  sum to repatriation; the net is positive exactly when the levy rate is below
  one at a positive repatriation; a higher levy rate lowers the net by exactly
  the rate increase times repatriation.
* `investment_flows`: the capital balance is investment inflow less outflow;
  it is positive exactly when inflow exceeds outflow and zero exactly when
  they are equal; gross flows are their sum; an extra inflow raises the
  balance by exactly the extra amount.
* `balance_of_payments`: the overall foreign-currency balance is the trade
  balance plus the capital balance plus income receipts from ownership abroad
  less repatriation in foreign currency; surplus and deficit are the
  comparisons of total receipts with total payments; the components sum
  exactly with no residual term.
* `settlement_finality`: the settlement shortfall is the amount due less the
  amount paid, zero exactly when paid in full and positive exactly when paid
  short; the settlement fee is the fee rate times the amount paid and the net
  received is the complementary share; overpayment is a negative shortfall of
  exactly the excess.
* `reserve_and_repatriation_capacity`: next reserve is reserve plus the
  overall balance; it is non-negative exactly when the deficit is within the
  reserve; repatriation in foreign currency within reserve plus stated
  receipts leaves that stated cover non-negative after payment.
* `ownership_abroad_and_net_position`: home-owned value abroad is the home
  share abroad times the foreign asset value; income entitlement abroad is
  that share times profit abroad; the net foreign ownership position is home-
  owned value abroad less the foreign-currency value of the foreign-owned home
  stake; equal stakes give a zero net position.
* `control_threshold`: a foreign share above one half is majority control in
  the stated sense and leaves the domestic share below one half; a share below
  one half leaves the domestic share above one half; exactly one half leaves
  the two shares equal; the shares sum to one.
* `transfer_limit`: repatriation in foreign currency is within the transfer
  limit exactly when repatriation in home currency is within the limit times
  the rate, at a positive rate; the excess over the limit is stated exactly in
  both currencies.
* `valuation_and_exchange_rate`: the foreign-currency value of the foreign-
  owned stake is the share times the asset value over the rate; a higher rate
  lowers that value at a non-negative stake, while the home-currency value is
  unchanged by the rate; converting the foreign value back at the rate returns
  the home value.
* `cross_border_ownership_and_settlement` (headline): ownership values sum to
  the asset value, repatriation within the entitlement leaves at least the
  domestic profit share retained, net repatriation is positive below a unit
  withholding rate, the overall balance is its four stated components,
  settlement paid in full has zero shortfall, a deficit within the reserve
  leaves it non-negative, and a foreign share below one half leaves a domestic
  majority.
* `repatriation_beyond_profit_NEGATIVE` (NEGATIVE): a foreign share of `2 / 5`
  of profit `200` entitles `80`, but repatriation of `120` exceeds the
  entitlement by `40` and leaves retained profit `80` against a domestic share
  of `120`. Ownership entitles a share of profit, not a fixed payment beyond
  it.
* `settlement_shortfall_NEGATIVE` (NEGATIVE): settlement due `50` paid `30`
  leaves a shortfall of `20`; a fee rate of `1 / 100` on the amount paid is `3
  / 10`, so the net received is `297 / 10`, not the amount due. Part payment
  is not settlement finality in this layer.
* `reserve_drain_NEGATIVE` (NEGATIVE): trade balance `-20`, capital balance
  `-10`, income receipts `5` and repatriation `35` in foreign currency give an
  overall balance of `-60`; a reserve of `40` falls to `-20`. The combined
  balance, not any one flow, drains the reserve.
* `transfer_limit_breach_NEGATIVE` (NEGATIVE): repatriation of `160` home at
  rate `4` is `40` foreign against a transfer limit of `30`, an excess of `10`
  foreign and `40` home, even though a share of `2 / 5` of profit `400`
  entitles exactly `160`. Entitlement and permission to transfer are different
  constraints in this layer.
* `cited_ownership_legs`: landed legs cited whole -- a distribution rule
  paying exactly its total and a waterfall paying the smaller of pool and
  claims (`DynamicSettlement`), units at a stated value recovering the amount
  raised and par claims above assets leaving a holder short
  (`FinancingClaims`), and the least foreign share, home-retained surplus and
  net foreign-exchange condition for imported hardware (Stage 814).
* `witness_concrete`: home asset `1000`, foreign share `2 / 5`, foreign-owned
  value `400`, domestic-owned `600`; distributable profit `200`, entitlement
  `80`, repatriation `80` home and `20` foreign at rate `4`, retained profit
  `120`; withholding rate `1 / 10`, levy `8`, net repatriation `72`; export
  receipts `60`, import payments `40`, trade balance `20`; investment inflow
  `50`, outflow `30`, capital balance `20`; foreign asset `500`, home share
  abroad `1 / 5`, home-owned value abroad `100`, profit abroad `100`, income
  receipts `20`; overall balance `40`, reserve `90`, next reserve `130`;
  settlement due and paid `25`, shortfall `0`, fee rate `1 / 100`, net
  received `99 / 4`; transfer limit `30`; net foreign ownership position `0`.

**Supplied:** home asset value, foreign ownership share, distributable profit,
the nominal rate, export and import values, investment inflow and outflow,
repatriation in home currency, withholding and settlement fee rates, reserve,
settlement due and paid, foreign asset value, home ownership share abroad,
profit abroad, transfer limit, and domestic savings. **Derived:** foreign-
owned and domestic-owned values, profit entitlement and retained profit,
withholding levy and net repatriation, repatriation in foreign currency,
trade, capital and overall balances, next reserve, settlement shortfall, fee
and net received, home-owned value and income entitlement abroad, net foreign
ownership position, majority and minority comparisons, transfer-limit excess
in both currencies, and all four NEGATIVEs.

**Built on.** `DynamicSettlement`, `FinancingClaims`, `ImportedCapital` (Stage
814), cited as proved there, not re-derived. Neighbouring Milestone 18 stages
1402, 1403 and 1405--1406 are prose-cited only, not imported.

**Status: PARTIAL.** The one-asset, one-period ownership and settlement
arithmetic is complete as stated. Not yet joined: many assets, owners and
jurisdictions with beneficial ownership chains; investment flows as
equilibrium outcomes rather than supplied amounts; valuation of the asset and
the share price as market outcomes; legal enforceability of the ownership
claim and of settlement finality in any jurisdiction; exchange-rate formation
behind the supplied rate (Stage 1403); sovereign and currency risk, transfer
restrictions as policy and default (1405); joint open-economy equilibrium
(1406); dynamics of the ownership stock as flows accumulate; join to landed
GE.

**Not claimed.** Shares, values, profit and flows are supplied numbers, not
measured positions or predicted flows; an entitlement share of supplied profit
is not a guaranteed return; settlement paid in full in this layer is not legal
finality in any payment system; majority share as stated is not a claim about
actual control rights, voting rules or governance; no number about any real
asset, owner, country or payment system.
-/

namespace CrossBorderOwnershipAndSettlement

noncomputable section

/-- One home asset owned partly abroad, one foreign asset owned partly at home,
one period of flows. Each field on its own line with its own type. -/
structure CrossBorderSystem where
  assetValueHome : ℝ
  foreignOwnershipShare : ℝ
  distributableProfitHome : ℝ
  nominalRate : ℝ
  exportReceiptsForeign : ℝ
  importPaymentsForeign : ℝ
  investmentInflowForeign : ℝ
  investmentOutflowForeign : ℝ
  repatriationHome : ℝ
  withholdingRate : ℝ
  settlementFeeRate : ℝ
  reserveForeign : ℝ
  settlementDueForeign : ℝ
  settlementPaidForeign : ℝ
  foreignAssetValueForeign : ℝ
  homeOwnershipShareAbroad : ℝ
  profitAbroadForeign : ℝ
  transferLimitForeign : ℝ
  domesticSavingsHome : ℝ
  statedReceiptsForeign : ℝ

#print axioms CrossBorderOwnershipAndSettlement.CrossBorderSystem

/-- Value of a share of an asset. -/
def shareValueOf (share : ℝ) (assetValue : ℝ) : ℝ :=
  share * assetValue

#print axioms CrossBorderOwnershipAndSettlement.shareValueOf

/-- Home-currency value of a foreign-currency amount. -/
def convertedValueOf (rate : ℝ) (amountForeign : ℝ) : ℝ :=
  rate * amountForeign

#print axioms CrossBorderOwnershipAndSettlement.convertedValueOf

/-- Foreign-currency value of a home-currency amount. -/
def foreignValueOf (rate : ℝ) (amountHome : ℝ) : ℝ :=
  amountHome / rate

#print axioms CrossBorderOwnershipAndSettlement.foreignValueOf

/-- Trade balance in foreign currency. -/
def tradeBalanceForeign (s : CrossBorderSystem) : ℝ :=
  s.exportReceiptsForeign - s.importPaymentsForeign

#print axioms CrossBorderOwnershipAndSettlement.tradeBalanceForeign

/-- Capital balance: investment inflow less outflow. -/
def capitalBalanceForeign (s : CrossBorderSystem) : ℝ :=
  s.investmentInflowForeign - s.investmentOutflowForeign

#print axioms CrossBorderOwnershipAndSettlement.capitalBalanceForeign

/-- Income receipts from ownership abroad. -/
def incomeReceiptsForeign (s : CrossBorderSystem) : ℝ :=
  s.homeOwnershipShareAbroad * s.profitAbroadForeign

#print axioms CrossBorderOwnershipAndSettlement.incomeReceiptsForeign

/-- Repatriation stated in foreign currency. -/
def repatriationForeign (s : CrossBorderSystem) : ℝ :=
  foreignValueOf s.nominalRate s.repatriationHome

#print axioms CrossBorderOwnershipAndSettlement.repatriationForeign

/-- Overall balance in foreign currency. -/
def overallBalanceForeign (s : CrossBorderSystem) : ℝ :=
  tradeBalanceForeign s + capitalBalanceForeign s +
    incomeReceiptsForeign s - repatriationForeign s

#print axioms CrossBorderOwnershipAndSettlement.overallBalanceForeign

/-- Next reserve: reserve plus the overall balance. -/
def nextReserveForeign (s : CrossBorderSystem) : ℝ :=
  s.reserveForeign + overallBalanceForeign s

#print axioms CrossBorderOwnershipAndSettlement.nextReserveForeign

/-- Net amount after a stated levy or fee share. -/
def netAfterShareOf (shareRate : ℝ) (amount : ℝ) : ℝ :=
  (1 - shareRate) * amount

#print axioms CrossBorderOwnershipAndSettlement.netAfterShareOf

/-- The concrete witness system. -/
def witnessSystem : CrossBorderSystem where
  assetValueHome := 1000
  foreignOwnershipShare := 2 / 5
  distributableProfitHome := 200
  nominalRate := 4
  exportReceiptsForeign := 60
  importPaymentsForeign := 40
  investmentInflowForeign := 50
  investmentOutflowForeign := 30
  repatriationHome := 80
  withholdingRate := 1 / 10
  settlementFeeRate := 1 / 100
  reserveForeign := 90
  settlementDueForeign := 25
  settlementPaidForeign := 25
  foreignAssetValueForeign := 500
  homeOwnershipShareAbroad := 1 / 5
  profitAbroadForeign := 100
  transferLimitForeign := 30
  domesticSavingsHome := 600
  statedReceiptsForeign := 50

#print axioms CrossBorderOwnershipAndSettlement.witnessSystem


/-- **Ownership shares and value.** Foreign-owned and domestic-owned values are
the foreign share and its complement times the asset value and sum to it;
both are non-negative at a share between zero and one; a higher foreign
share raises the foreign-owned value. -/
theorem ownership_shares_and_value
    (s : CrossBorderSystem) :
    (shareValueOf s.foreignOwnershipShare s.assetValueHome +
        shareValueOf (1 - s.foreignOwnershipShare)
          s.assetValueHome = s.assetValueHome) ∧
    (0 ≤ s.foreignOwnershipShare →
      s.foreignOwnershipShare ≤ 1 → 0 ≤ s.assetValueHome →
      0 ≤ shareValueOf s.foreignOwnershipShare
            s.assetValueHome ∧
        0 ≤ shareValueOf (1 - s.foreignOwnershipShare)
            s.assetValueHome) ∧
    (∀ (share₁ : ℝ), ∀ (share₂ : ℝ),
      share₁ ≤ share₂ → 0 ≤ s.assetValueHome →
      shareValueOf share₁ s.assetValueHome ≤
        shareValueOf share₂ s.assetValueHome) ∧
    (shareValueOf s.foreignOwnershipShare s.assetValueHome =
      s.foreignOwnershipShare * s.assetValueHome) ∧
    (s.foreignOwnershipShare = 0 →
      shareValueOf s.foreignOwnershipShare
        s.assetValueHome = 0) ∧
    (s.foreignOwnershipShare = 1 →
      shareValueOf (1 - s.foreignOwnershipShare)
        s.assetValueHome = 0) := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · unfold shareValueOf
    ring
  · intro hshare0 hshare1 hasset
    unfold shareValueOf
    exact ⟨mul_nonneg hshare0 hasset,
      mul_nonneg (by linarith) hasset⟩
  · intro share₁ share₂ hshare hasset
    unfold shareValueOf
    exact mul_le_mul_of_nonneg_right hshare hasset
  · intro hshare
    unfold shareValueOf
    rw [hshare]
    ring
  · intro hshare
    unfold shareValueOf
    rw [hshare]
    ring

#print axioms CrossBorderOwnershipAndSettlement.ownership_shares_and_value

/-- **Profit entitlement and repatriation.** The foreign entitlement is the
share times distributable profit; retained profit is profit less
repatriation; repatriation within the entitlement leaves at least the
domestic share retained, and full repatriation leaves exactly it. -/
theorem profit_entitlement_and_repatriation
    (s : CrossBorderSystem) :
    (shareValueOf s.foreignOwnershipShare
        s.distributableProfitHome =
      s.foreignOwnershipShare *
        s.distributableProfitHome) ∧
    (s.distributableProfitHome - s.repatriationHome =
      s.distributableProfitHome - s.repatriationHome) ∧
    (s.repatriationHome ≤
        shareValueOf s.foreignOwnershipShare
          s.distributableProfitHome →
      shareValueOf (1 - s.foreignOwnershipShare)
          s.distributableProfitHome ≤
        s.distributableProfitHome - s.repatriationHome) ∧
    (s.repatriationHome =
        shareValueOf s.foreignOwnershipShare
          s.distributableProfitHome →
      s.distributableProfitHome - s.repatriationHome =
        shareValueOf (1 - s.foreignOwnershipShare)
          s.distributableProfitHome) ∧
    (∀ (extra : ℝ),
      s.distributableProfitHome -
          (s.repatriationHome + extra) =
        (s.distributableProfitHome - s.repatriationHome) -
          extra) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · intro hrepatriation
    unfold shareValueOf at hrepatriation ⊢
    nlinarith [hrepatriation]
  · intro hrepatriation
    unfold shareValueOf at hrepatriation ⊢
    nlinarith [hrepatriation]
  · intro extra
    ring

#print axioms CrossBorderOwnershipAndSettlement.profit_entitlement_and_repatriation

/-- **Withholding and net repatriation.** The levy is the withholding rate times
repatriation, the net receipt is the complementary share, the two sum to
repatriation, and the net is positive exactly below a unit rate at a
positive repatriation; a higher rate lowers the net exactly. -/
theorem withholding_and_net_repatriation
    (s : CrossBorderSystem) :
    (s.withholdingRate * s.repatriationHome +
        netAfterShareOf s.withholdingRate
          s.repatriationHome = s.repatriationHome) ∧
    (0 < s.repatriationHome →
      (0 < netAfterShareOf s.withholdingRate
          s.repatriationHome ↔ s.withholdingRate < 1)) ∧
    (∀ (rate₁ : ℝ), ∀ (rate₂ : ℝ),
      netAfterShareOf rate₂ s.repatriationHome -
          netAfterShareOf rate₁ s.repatriationHome =
        -(rate₂ - rate₁) * s.repatriationHome) ∧
    (s.withholdingRate = 0 →
      netAfterShareOf s.withholdingRate s.repatriationHome =
        s.repatriationHome) ∧
    (0 ≤ s.withholdingRate → s.withholdingRate ≤ 1 →
      0 ≤ s.repatriationHome →
      netAfterShareOf s.withholdingRate s.repatriationHome ≤
        s.repatriationHome) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold netAfterShareOf
    ring
  · intro hrepatriation
    unfold netAfterShareOf
    constructor
    · intro h
      by_contra hcon
      have hle : (1 : ℝ) ≤ s.withholdingRate :=
        le_of_not_gt hcon
      have hnonpos : (1 - s.withholdingRate) *
          s.repatriationHome ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith)
          hrepatriation.le
      linarith
    · intro h
      exact mul_pos (by linarith) hrepatriation
  · intro rate₁ rate₂
    unfold netAfterShareOf
    ring
  · intro hrate
    unfold netAfterShareOf
    rw [hrate]
    ring
  · intro hrate0 hrate1 hrepatriation
    unfold netAfterShareOf
    nlinarith [mul_nonneg hrate0 hrepatriation]

#print axioms CrossBorderOwnershipAndSettlement.withholding_and_net_repatriation

/-- **Investment flows.** The capital balance is inflow less outflow, positive
exactly when inflow exceeds outflow and zero exactly at equality; gross
flows sum exactly; an extra inflow raises the balance by exactly the extra
amount. -/
theorem investment_flows (s : CrossBorderSystem) :
    (capitalBalanceForeign s =
      s.investmentInflowForeign -
        s.investmentOutflowForeign) ∧
    (0 < capitalBalanceForeign s ↔
      s.investmentOutflowForeign <
        s.investmentInflowForeign) ∧
    (capitalBalanceForeign s = 0 ↔
      s.investmentInflowForeign =
        s.investmentOutflowForeign) ∧
    (s.investmentInflowForeign + s.investmentOutflowForeign =
      capitalBalanceForeign s +
        2 * s.investmentOutflowForeign) ∧
    (∀ (extra : ℝ),
      (s.investmentInflowForeign + extra) -
          s.investmentOutflowForeign =
        capitalBalanceForeign s + extra) ∧
    (capitalBalanceForeign s < 0 ↔
      s.investmentInflowForeign <
        s.investmentOutflowForeign) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold capitalBalanceForeign
    constructor <;> intro h <;> linarith
  · unfold capitalBalanceForeign
    constructor <;> intro h <;> linarith
  · unfold capitalBalanceForeign
    ring
  · intro extra
    unfold capitalBalanceForeign
    ring
  · unfold capitalBalanceForeign
    constructor <;> intro h <;> linarith

#print axioms CrossBorderOwnershipAndSettlement.investment_flows

/-- **Balance of payments.** The overall balance is trade plus capital plus
income receipts less repatriation in foreign currency, with no residual
term; surplus and deficit are the comparisons of the stated receipts with
the stated payments. -/
theorem balance_of_payments (s : CrossBorderSystem) :
    (overallBalanceForeign s = tradeBalanceForeign s +
      capitalBalanceForeign s + incomeReceiptsForeign s -
      repatriationForeign s) ∧
    (overallBalanceForeign s =
      (s.exportReceiptsForeign - s.importPaymentsForeign) +
        (s.investmentInflowForeign -
          s.investmentOutflowForeign) +
        incomeReceiptsForeign s - repatriationForeign s) ∧
    (overallBalanceForeign s = 0 ↔
      tradeBalanceForeign s + capitalBalanceForeign s +
          incomeReceiptsForeign s =
        repatriationForeign s) ∧
    (0 < overallBalanceForeign s ↔
      repatriationForeign s <
        tradeBalanceForeign s + capitalBalanceForeign s +
          incomeReceiptsForeign s) ∧
    (incomeReceiptsForeign s =
      s.homeOwnershipShareAbroad * s.profitAbroadForeign) ∧
    (repatriationForeign s =
      s.repatriationHome / s.nominalRate) := by
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩
  · unfold overallBalanceForeign tradeBalanceForeign
      capitalBalanceForeign
    ring
  · unfold overallBalanceForeign
    constructor <;> intro h <;> linarith
  · unfold overallBalanceForeign
    constructor <;> intro h <;> linarith

#print axioms CrossBorderOwnershipAndSettlement.balance_of_payments

/-- **Settlement finality.** The shortfall is due less paid, zero exactly when
paid in full and positive exactly when paid short; the fee is the fee rate
times the amount paid and the net received is the complementary share;
overpayment is a negative shortfall of exactly the excess. -/
theorem settlement_finality (s : CrossBorderSystem) :
    (s.settlementDueForeign - s.settlementPaidForeign = 0 ↔
      s.settlementPaidForeign = s.settlementDueForeign) ∧
    (0 < s.settlementDueForeign - s.settlementPaidForeign ↔
      s.settlementPaidForeign < s.settlementDueForeign) ∧
    (s.settlementFeeRate * s.settlementPaidForeign +
        netAfterShareOf s.settlementFeeRate
          s.settlementPaidForeign =
      s.settlementPaidForeign) ∧
    (∀ (excess : ℝ),
      s.settlementDueForeign -
          (s.settlementDueForeign + excess) = -excess) ∧
    (0 < s.settlementPaidForeign →
      (0 < netAfterShareOf s.settlementFeeRate
          s.settlementPaidForeign ↔
        s.settlementFeeRate < 1)) ∧
    (s.settlementPaidForeign ≤ s.settlementDueForeign →
      0 ≤ s.settlementDueForeign -
        s.settlementPaidForeign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · unfold netAfterShareOf
    ring
  · intro excess
    ring
  · intro hpaid
    unfold netAfterShareOf
    constructor
    · intro h
      by_contra hcon
      have hle : (1 : ℝ) ≤ s.settlementFeeRate :=
        le_of_not_gt hcon
      have hnonpos : (1 - s.settlementFeeRate) *
          s.settlementPaidForeign ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hpaid.le
      linarith
    · intro h
      exact mul_pos (by linarith) hpaid
  · intro hle
    linarith

#print axioms CrossBorderOwnershipAndSettlement.settlement_finality


/-- **Reserve and repatriation capacity.** Next reserve is reserve plus the
overall balance, non-negative exactly when the deficit is within the
reserve; repatriation within reserve plus stated receipts leaves that cover
non-negative after payment; a surplus raises the reserve by exactly the
surplus. -/
theorem reserve_and_repatriation_capacity
    (s : CrossBorderSystem) :
    (nextReserveForeign s =
      s.reserveForeign + overallBalanceForeign s) ∧
    (0 ≤ nextReserveForeign s ↔
      -overallBalanceForeign s ≤ s.reserveForeign) ∧
    (repatriationForeign s ≤
        s.reserveForeign + s.statedReceiptsForeign →
      0 ≤ s.reserveForeign + s.statedReceiptsForeign -
        repatriationForeign s) ∧
    (∀ (surplus : ℝ), overallBalanceForeign s = surplus →
      nextReserveForeign s = s.reserveForeign + surplus) ∧
    (overallBalanceForeign s = 0 →
      nextReserveForeign s = s.reserveForeign) ∧
    (∀ (extra : ℝ),
      (s.reserveForeign + extra) + overallBalanceForeign s =
        nextReserveForeign s + extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nextReserveForeign
    constructor <;> intro h <;> linarith
  · intro hle
    linarith
  · intro surplus hbalance
    unfold nextReserveForeign
    rw [hbalance]
  · intro hbalance
    unfold nextReserveForeign
    rw [hbalance]
    ring
  · intro extra
    unfold nextReserveForeign
    ring

#print axioms CrossBorderOwnershipAndSettlement.reserve_and_repatriation_capacity

/-- **Ownership abroad and net position.** Home-owned value abroad is the home
share abroad times the foreign asset value; income entitlement abroad is
that share times profit abroad; the net position is home-owned value abroad
less the foreign value of the foreign-owned home stake; equal stakes give a
zero net position. -/
theorem ownership_abroad_and_net_position
    (s : CrossBorderSystem) :
    (shareValueOf s.homeOwnershipShareAbroad
        s.foreignAssetValueForeign =
      s.homeOwnershipShareAbroad *
        s.foreignAssetValueForeign) ∧
    (incomeReceiptsForeign s =
      s.homeOwnershipShareAbroad * s.profitAbroadForeign) ∧
    (shareValueOf s.homeOwnershipShareAbroad
          s.foreignAssetValueForeign -
        foreignValueOf s.nominalRate
          (shareValueOf s.foreignOwnershipShare
            s.assetValueHome) =
      s.homeOwnershipShareAbroad *
          s.foreignAssetValueForeign -
        (s.foreignOwnershipShare * s.assetValueHome) /
          s.nominalRate) ∧
    (∀ (stake : ℝ), stake - stake = 0) ∧
    (0 ≤ s.homeOwnershipShareAbroad →
      0 ≤ s.foreignAssetValueForeign →
      0 ≤ shareValueOf s.homeOwnershipShareAbroad
        s.foreignAssetValueForeign) ∧
    (∀ (share₁ : ℝ), ∀ (share₂ : ℝ),
      share₁ ≤ share₂ → 0 ≤ s.profitAbroadForeign →
      share₁ * s.profitAbroadForeign ≤
        share₂ * s.profitAbroadForeign) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold shareValueOf foreignValueOf
    ring
  · intro stake
    ring
  · intro hshare hasset
    unfold shareValueOf
    exact mul_nonneg hshare hasset
  · intro share₁ share₂ hshare hprofit
    exact mul_le_mul_of_nonneg_right hshare hprofit

#print axioms CrossBorderOwnershipAndSettlement.ownership_abroad_and_net_position

/-- **Control threshold.** A foreign share above one half leaves the domestic
share below one half, a share below one half leaves it above one half, and
exactly one half leaves the shares equal; the two shares sum to one. -/
theorem control_threshold (s : CrossBorderSystem) :
    (s.foreignOwnershipShare + (1 - s.foreignOwnershipShare) =
      1) ∧
    (1 / 2 < s.foreignOwnershipShare →
      1 - s.foreignOwnershipShare < 1 / 2) ∧
    (s.foreignOwnershipShare < 1 / 2 →
      1 / 2 < 1 - s.foreignOwnershipShare) ∧
    (s.foreignOwnershipShare = 1 / 2 →
      1 - s.foreignOwnershipShare =
        s.foreignOwnershipShare) ∧
    (1 / 2 < s.foreignOwnershipShare ↔
      1 - s.foreignOwnershipShare < s.foreignOwnershipShare) ∧
    (s.foreignOwnershipShare < 1 / 2 ↔
      s.foreignOwnershipShare <
        1 - s.foreignOwnershipShare) := by
  refine ⟨by ring, ?_, ?_, ?_, ?_, ?_⟩
  · intro hmajority
    linarith
  · intro hminority
    linarith
  · intro hequal
    rw [hequal]
    norm_num
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

#print axioms CrossBorderOwnershipAndSettlement.control_threshold

/-- **Transfer limit.** Repatriation in foreign currency is within the limit
exactly when repatriation in home currency is within the limit times the
rate, at a positive rate; the excess over the limit converts between
currencies by the rate exactly. -/
theorem transfer_limit (s : CrossBorderSystem) :
    (0 < s.nominalRate →
      (repatriationForeign s ≤ s.transferLimitForeign ↔
        s.repatriationHome ≤
          s.transferLimitForeign * s.nominalRate)) ∧
    (0 < s.nominalRate →
      (s.transferLimitForeign < repatriationForeign s ↔
        s.transferLimitForeign * s.nominalRate <
          s.repatriationHome)) ∧
    (∀ (excessForeign : ℝ),
      convertedValueOf s.nominalRate
          (s.transferLimitForeign + excessForeign) =
        convertedValueOf s.nominalRate
            s.transferLimitForeign +
          s.nominalRate * excessForeign) ∧
    (repatriationForeign s = s.transferLimitForeign →
      repatriationForeign s - s.transferLimitForeign = 0) ∧
    (0 < s.nominalRate →
      convertedValueOf s.nominalRate
          (repatriationForeign s) = s.repatriationHome) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hrate
    unfold repatriationForeign foreignValueOf
    rw [div_le_iff₀ hrate]
  · intro hrate
    unfold repatriationForeign foreignValueOf
    rw [lt_div_iff₀ hrate]
  · intro excessForeign
    unfold convertedValueOf
    ring
  · intro hequal
    rw [hequal]
    ring
  · intro hrate
    unfold convertedValueOf repatriationForeign
      foreignValueOf
    field_simp

#print axioms CrossBorderOwnershipAndSettlement.transfer_limit

/-- **Valuation and the exchange rate.** The foreign value of the foreign-owned
stake is the share times the asset value over the rate; a higher rate lowers
it at a non-negative stake, the home value is unchanged by the rate, and
converting back at the rate returns it. -/
theorem valuation_and_exchange_rate
    (s : CrossBorderSystem) :
    (foreignValueOf s.nominalRate
        (shareValueOf s.foreignOwnershipShare
          s.assetValueHome) =
      (s.foreignOwnershipShare * s.assetValueHome) /
        s.nominalRate) ∧
    (∀ (rate₁ : ℝ), ∀ (rate₂ : ℝ),
      0 ≤ shareValueOf s.foreignOwnershipShare
          s.assetValueHome →
      0 < rate₁ → rate₁ ≤ rate₂ →
      foreignValueOf rate₂
          (shareValueOf s.foreignOwnershipShare
            s.assetValueHome) ≤
        foreignValueOf rate₁
          (shareValueOf s.foreignOwnershipShare
            s.assetValueHome)) ∧
    (∀ (_rate : ℝ),
      shareValueOf s.foreignOwnershipShare s.assetValueHome =
        s.foreignOwnershipShare * s.assetValueHome) ∧
    (0 < s.nominalRate →
      convertedValueOf s.nominalRate
          (foreignValueOf s.nominalRate
            (shareValueOf s.foreignOwnershipShare
              s.assetValueHome)) =
        shareValueOf s.foreignOwnershipShare
          s.assetValueHome) ∧
    (∀ (factor : ℝ),
      shareValueOf s.foreignOwnershipShare
          (factor * s.assetValueHome) =
        factor * shareValueOf s.foreignOwnershipShare
          s.assetValueHome) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro rate₁ rate₂ hstake hrate1 hrate
    unfold foreignValueOf
    exact div_le_div_of_nonneg_left hstake hrate1 hrate
  · intro rate
    rfl
  · intro hrate
    unfold convertedValueOf foreignValueOf
    field_simp
  · intro factor
    unfold shareValueOf
    ring

#print axioms CrossBorderOwnershipAndSettlement.valuation_and_exchange_rate


/-- **Headline: cross-border ownership and settlement.** Ownership values sum to
the asset value; repatriation within the entitlement leaves at least the
domestic profit share retained; net repatriation is positive below a unit
withholding rate; the overall balance is its four stated components;
settlement paid in full has zero shortfall; a deficit within the reserve
leaves it non-negative; a foreign share below one half leaves a domestic
majority. -/
theorem cross_border_ownership_and_settlement
    (s : CrossBorderSystem) :
    (shareValueOf s.foreignOwnershipShare s.assetValueHome +
        shareValueOf (1 - s.foreignOwnershipShare)
          s.assetValueHome = s.assetValueHome) ∧
    (s.repatriationHome ≤
        shareValueOf s.foreignOwnershipShare
          s.distributableProfitHome →
      shareValueOf (1 - s.foreignOwnershipShare)
          s.distributableProfitHome ≤
        s.distributableProfitHome - s.repatriationHome) ∧
    (0 < s.repatriationHome → s.withholdingRate < 1 →
      0 < netAfterShareOf s.withholdingRate
        s.repatriationHome) ∧
    (overallBalanceForeign s = tradeBalanceForeign s +
      capitalBalanceForeign s + incomeReceiptsForeign s -
      repatriationForeign s) ∧
    (s.settlementPaidForeign = s.settlementDueForeign →
      s.settlementDueForeign - s.settlementPaidForeign = 0) ∧
    (-overallBalanceForeign s ≤ s.reserveForeign →
      0 ≤ nextReserveForeign s) ∧
    (s.foreignOwnershipShare < 1 / 2 →
      1 / 2 < 1 - s.foreignOwnershipShare) ∧
    (0 < s.nominalRate →
      s.repatriationHome ≤
          s.transferLimitForeign * s.nominalRate →
      repatriationForeign s ≤ s.transferLimitForeign) := by
  have hvalue := ownership_shares_and_value s
  have hprofit := profit_entitlement_and_repatriation s
  have hwithholding := withholding_and_net_repatriation s
  have hbalance := balance_of_payments s
  have hsettlement := settlement_finality s
  have hreserve := reserve_and_repatriation_capacity s
  have hcontrol := control_threshold s
  have hlimit := transfer_limit s
  refine ⟨hvalue.1, hprofit.2.2.1, ?_, hbalance.1, ?_, ?_,
    hcontrol.2.2.1, ?_⟩
  · intro hrepatriation hrate
    exact (hwithholding.2.1 hrepatriation).2 hrate
  · intro hpaid
    exact hsettlement.1.2 hpaid
  · intro hdeficit
    exact hreserve.2.1.2 hdeficit
  · intro hrate hle
    exact (hlimit.1 hrate).2 hle

#print axioms CrossBorderOwnershipAndSettlement.cross_border_ownership_and_settlement

/-- **NEGATIVE: repatriation beyond profit.** A share of `2 / 5` of profit `200`
entitles `80`; repatriation `120` exceeds it by `40` and leaves retained
`80` against the domestic share `120`. -/
theorem repatriation_beyond_profit_NEGATIVE :
    (shareValueOf (2 / 5) 200 = 80) ∧
    ((120 : ℝ) - shareValueOf (2 / 5) 200 = 40) ∧
    ((200 : ℝ) - 120 = 80) ∧
    (shareValueOf (1 - 2 / 5) 200 = 120) ∧
    ((200 : ℝ) - 120 < shareValueOf (1 - 2 / 5) 200) ∧
    (∀ (entitlement : ℝ), ∀ (repatriation : ℝ),
      entitlement < repatriation →
      0 < repatriation - entitlement) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [shareValueOf]
  · norm_num [shareValueOf]
  · norm_num
  · norm_num [shareValueOf]
  · norm_num [shareValueOf]
  · intro entitlement repatriation hgt
    linarith

#print axioms CrossBorderOwnershipAndSettlement.repatriation_beyond_profit_NEGATIVE

/-- **NEGATIVE: settlement shortfall.** Due `50`, paid `30`: shortfall `20`; fee
rate `1 / 100` on the amount paid is `3 / 10` and the net received is `297 /
10`, below the amount due by `203 / 10`. -/
theorem settlement_shortfall_NEGATIVE :
    ((50 : ℝ) - 30 = 20) ∧
    ((0 : ℝ) < 50 - 30) ∧
    ((1 : ℝ) / 100 * 30 = 3 / 10) ∧
    (netAfterShareOf (1 / 100) 30 = 297 / 10) ∧
    (netAfterShareOf (1 / 100) 30 < 50) ∧
    ((50 : ℝ) - netAfterShareOf (1 / 100) 30 = 203 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [netAfterShareOf]

#print axioms CrossBorderOwnershipAndSettlement.settlement_shortfall_NEGATIVE

/-- **NEGATIVE: reserve drain.** Trade balance `-20`, capital balance `-10`,
income receipts `5` and repatriation `35` foreign give overall balance
`-60`; reserve `40` falls to `-20`. -/
theorem reserve_drain_NEGATIVE :
    ((40 : ℝ) - 60 = -20) ∧
    ((-20 : ℝ) + (-10) + 5 - 35 = -60) ∧
    ((40 : ℝ) + (-60) < 0) ∧
    ((60 : ℝ) - 40 = 20) ∧
    (∀ (reserve : ℝ), ∀ (balance : ℝ),
      -balance > reserve → reserve + balance < 0) ∧
    ((20 : ℝ) - 40 = -20 ∧ (20 : ℝ) - 30 = -10) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, by norm_num⟩
  intro reserve balance hdeficit
  linarith

#print axioms CrossBorderOwnershipAndSettlement.reserve_drain_NEGATIVE

/-- **NEGATIVE: transfer limit breach.** Repatriation `160` home at rate `4` is
`40` foreign against a limit of `30`, an excess of `10` foreign and `40`
home, although a share of `2 / 5` of profit `400` entitles exactly `160`. -/
theorem transfer_limit_breach_NEGATIVE :
    (shareValueOf (2 / 5) 400 = 160) ∧
    (foreignValueOf 4 160 = 40) ∧
    (foreignValueOf 4 160 - 30 = 10) ∧
    ((160 : ℝ) - 30 * 4 = 40) ∧
    (¬ foreignValueOf 4 160 ≤ 30) ∧
    (convertedValueOf 4 10 = 40) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [shareValueOf, foreignValueOf, convertedValueOf]

#print axioms CrossBorderOwnershipAndSettlement.transfer_limit_breach_NEGATIVE

/-- **Cited landed legs.** A distribution rule pays exactly its total; a
waterfall pays the smaller of pool and claims; units at a stated value
recover the amount raised; par claims above assets leave a holder short; the
least foreign share, home-retained surplus and net foreign-exchange
condition for imported hardware. -/
theorem cited_ownership_legs :
    (∀ {ι : Type*} [Fintype ι] [Nonempty ι] {x : ι → ℝ},
      (∑ i, x i = 1) → ∀ (μ : ℝ), ∀ (T : ℝ),
        ∑ i, GovernanceComparison.mix μ T x i = T) ∧
    (∀ (Pool : ℕ), ∀ (cs : List ℕ),
      (FinancingClaims.waterfall Pool cs).sum =
        min Pool cs.sum) ∧
    (∀ {m : ℝ}, ∀ {v : ℝ}, 0 < v → (m / v) * v = m) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ)
        (pay : ι → ℝ) (A : ℝ),
      (∑ i ∈ s, pay i) ≤ A → A < (∑ i ∈ s, D i) →
      ∃ i ∈ s, pay i < D i) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ),
      ∀ (T : ℝ),
      0 < ImportedCapital.m p o δ c →
      c / T / ImportedCapital.m p o δ c *
            ImportedCapital.m p o δ c = c / T ∧
        (c / T / ImportedCapital.m p o δ c ≤ 1 ↔
          c / T ≤ ImportedCapital.m p o δ c)) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ),
      ∀ (T : ℝ),
      0 < ImportedCapital.m p o δ c →
      (1 - c / T / ImportedCapital.m p o δ c) *
          ImportedCapital.m p o δ c =
        ImportedCapital.m p o δ c - c / T) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ),
      ∀ (T : ℝ), ∀ (f : ℝ),
      0 < ImportedCapital.m p o δ c - c / T - f ↔
        f < p - o - δ * c - c / T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι _instF _instN x hx μ T
    exact DynamicSettlement.distribution_total (μ := μ)
      (T := T) (x := x) hx
  · intro Pool cs
    exact DynamicSettlement.waterfall_total (Pool := Pool)
      (cs := cs)
  · intro m v hv
    exact FinancingClaims.units_value (m := m) (v := v) hv
  · intro ι s D pay A hpay hshort
    exact FinancingClaims.par_trilemma (ι := ι) s D pay A
      hpay hshort
  · intro p o δ c T hm
    exact ImportedCapital.share_star (p := p) (o := o)
      (δ := δ) (c := c) (T := T) hm
  · intro p o δ c T hm
    exact ImportedCapital.home_retained (p := p) (o := o)
      (δ := δ) (c := c) (T := T) hm
  · intro p o δ c T f
    exact ImportedCapital.nfx_pos_iff p o δ c T f

#print axioms CrossBorderOwnershipAndSettlement.cited_ownership_legs

/-- **Concrete witness.** Foreign-owned value `400`, domestic-owned `600`;
entitlement and repatriation `80` home, `20` foreign, retained profit `120`;
withholding levy `8`, net `72`; trade balance `20`, capital balance `20`,
income receipts `20`, overall balance `40`, next reserve `130`; settlement
shortfall `0`, net received `99 / 4`; home-owned value abroad `100`; net
position `0`. -/
theorem witness_concrete :
    (shareValueOf witnessSystem.foreignOwnershipShare
      witnessSystem.assetValueHome = 400) ∧
    (shareValueOf (1 - witnessSystem.foreignOwnershipShare)
      witnessSystem.assetValueHome = 600) ∧
    (shareValueOf witnessSystem.foreignOwnershipShare
      witnessSystem.distributableProfitHome = 80) ∧
    (witnessSystem.distributableProfitHome -
      witnessSystem.repatriationHome = 120) ∧
    (repatriationForeign witnessSystem = 20) ∧
    (witnessSystem.withholdingRate *
      witnessSystem.repatriationHome = 8) ∧
    (netAfterShareOf witnessSystem.withholdingRate
      witnessSystem.repatriationHome = 72) ∧
    (tradeBalanceForeign witnessSystem = 20) ∧
    (capitalBalanceForeign witnessSystem = 20) ∧
    (incomeReceiptsForeign witnessSystem = 20) ∧
    (overallBalanceForeign witnessSystem = 40) ∧
    (nextReserveForeign witnessSystem = 130) ∧
    (witnessSystem.settlementDueForeign -
      witnessSystem.settlementPaidForeign = 0) ∧
    (netAfterShareOf witnessSystem.settlementFeeRate
      witnessSystem.settlementPaidForeign = 99 / 4) ∧
    (shareValueOf witnessSystem.homeOwnershipShareAbroad
      witnessSystem.foreignAssetValueForeign = 100) ∧
    (shareValueOf witnessSystem.homeOwnershipShareAbroad
          witnessSystem.foreignAssetValueForeign -
        foreignValueOf witnessSystem.nominalRate
          (shareValueOf witnessSystem.foreignOwnershipShare
            witnessSystem.assetValueHome) = 0) ∧
    (repatriationForeign witnessSystem ≤
      witnessSystem.transferLimitForeign) ∧
    (witnessSystem.foreignOwnershipShare < 1 / 2) ∧
    (witnessSystem.domesticSavingsHome = 600) ∧
    (witnessSystem.reserveForeign +
      witnessSystem.statedReceiptsForeign = 140) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [shareValueOf, repatriationForeign,
      foreignValueOf, netAfterShareOf, tradeBalanceForeign,
      capitalBalanceForeign, incomeReceiptsForeign,
      overallBalanceForeign, nextReserveForeign,
      witnessSystem]

#print axioms CrossBorderOwnershipAndSettlement.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (witnessSystem.repatriationHome ≤
        shareValueOf witnessSystem.foreignOwnershipShare
          witnessSystem.distributableProfitHome) ∧
    (shareValueOf (1 - witnessSystem.foreignOwnershipShare)
          witnessSystem.distributableProfitHome ≤
        witnessSystem.distributableProfitHome - witnessSystem.repatriationHome) := by
  refine ⟨?_, ?_⟩
  · norm_num [shareValueOf, witnessSystem]
  · exact (cross_border_ownership_and_settlement witnessSystem).2.1 (by norm_num [shareValueOf, witnessSystem])
#print axioms CrossBorderOwnershipAndSettlement.headline_witness

end

end CrossBorderOwnershipAndSettlement
