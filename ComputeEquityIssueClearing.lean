/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CRRAMultiIssue
import CashLimitedIssue
import ComputeFirmBudgetPath
import ComputeOwnershipDistribution
import EndogenousComputeSubscriptions
import FirmComputeInvestmentFunding
import MultiIssueEquilibrium
import NoArbitrageIssue
import StrategicIssuance
import VotedPricedIssuance

/-!
# Compute equity issue clearing (Stage 1208)

Stage 1207 cleared the subscription quantity: how much cash households
subscribe out of derived saving, plus the firm's retained leg. This stage
prices the new issue that cash buys. A compute firm worth `V0` before the
issue, with one unit outstanding in the normalisation of Stage 887, issues
`gi` new units relative to the existing unit, sells the fraction `lam` of
them to subscribers and grants the rest. Subscriber cash is the Stage 1207
leg. The clearing price is the cash-limited price of Stage 894,
`min (pstar, cash / (lam * gi))`, where `pstar` is Stage 887's
no-arbitrage price.

This is the primary channel only: subscription cash reaches the firm as
proceeds. Retained cash never leaves it (Stage 1212), secondary trades move
cash between households and fund nothing at the firm (Stage 1213), and
capital calls reach the firm under a prior commitment (Stage 1211). A
clearing price is not funding and funding is not real resources: the price
cleared here does not create saving (Stage 1173 `no_external_funds`, Stage
1207 `subscriptions_cannot_exceed_saving`) and does not create capacity
(Stage 1174). Dilution off the no-arbitrage price is a signed transfer
between existing owners and subscribers, never netted away; a discount is
partly a grant, stated in money.

**Supplied:** pre-issue enterprise value `V0` (derived risk-adjusted in
Stage 1210, which builds on this stage's price leg, so `V0` is a parameter
here), issue size `gi`, sold fraction `lam`, subscriber cash and demand
form, parameters. Renames at citation boundaries: the issuance modules'
issue-size `γ` is `gi` here (not the Stage 1167 compute exponent), their
sold fraction is `lam`, and the CRRA curvature of `CRRAMultiIssue` is `σ`
here (Stage 1178's curvature). **Derived:** clearing price, transfer signs
and magnitudes, cash-limited discount, demand-side and bid-aggregated
clearing, proceeds and their entry into the Stage 1149 budget and Stage
1173 funding identity.

* `issue_clears_at_pstar`: with sufficient subscriber cash the clearing
  price is `pstar`, post-issue unit value is preserved, subscribers gain
  nothing, and the full-sale case `lam = 1` recovers Stage 1144
  `fair_issue` at price `V0`.
* `off_price_transfer_signed`: below `pstar` subscribers gain, above it
  they lose and holders plus grantees gain exactly that amount; the three
  gains sum to zero at every price, and at `pstar` the holders' loss is
  exactly the value of the grant (`dilution_equals_grant`).
* `cash_limited_discount`: when subscriber cash binds, the clearing price
  is `cash / (lam * gi) < pstar`, subscribers gain strictly, existing
  units are worth strictly less than at `pstar`, and proceeds are exactly
  the cash available. The Stage 1207 saving constraint appears as a price
  discount, not a quantity failure, when issue size is flexible.
* `demand_side_clearing`: log-demand subscribers clear at positive prices
  (`log_exists`); CRRA subscribers with curvature `σ` clear uniquely
  (`crra_exists_unique`). These demand modules clear against their supply
  schedule, not the Stage 887 unit model, so no literal recovery of
  `issue_clears_at_pstar` is claimed from them.
* `voted_price_regression`: the bid-aggregated price `clearPrice` clears
  and is the unique price selling the sold fraction for total bids; fair
  bids totalling `lam * gi * pstar` recover `pstar` with zero subscriber
  gain, and in the full-sale household form every transfer is zero exactly
  at `p = V0` (`fair_unique_one`). Governance of the bidding rule is
  Wave 9.
* `proceeds_le_cash`, `proceeds_identity`: proceeds are price times units
  sold, never exceed subscriber cash, enter Stage 1149's budget as
  finance-in and Stage 1173's identity as the subscribed leg, and with
  subscriber cash identified as Stage 1207 allocated saving they fit
  inside subscribed funds. The granted fraction raises no cash: proceeds,
  not unit count, fund investment.
* `monopoly_issuer_bounded` (NEGATIVE): against captive subscribers there
  is no best issue price, and against subscriber budgets the
  budget-exhausting price extracts exactly total bids in proceeds, with
  positive value extraction exactly when budgets exceed `lam * gi * pstar`.
  Pricing power over new equity is bounded by the saving that must pay
  for it.
* `issue_price_not_funding` (NEGATIVE): at fixed subscriber cash in the
  cash-short regime, a higher pre-issue value mark leaves proceeds
  unchanged at exactly the cash available. Valuation marks do not fund
  capex.

**Built on.** Stage 887 (`unitValue`, `pstar`, `below_profitable`,
`unitValue_pstar`, `dilution_equals_grant`), Stage 894 (`cashPrice`,
`cash_enough`, `cash_short_price`, `cash_short_buyers_gain`,
`cash_short_holders_lose`), Stage 1031 (`gains_sum_zero`,
`transfer_free_iff`, `above_transfers`, `no_monopoly_optimum`,
`budget_monopoly`, `budget_extraction`, `fair_unique_one`), Stage 884
(`PricedVote.clearPrice`, `price_clears`, `price_unique`),
`MultiIssueEquilibrium` (`logDemand`, `log_exists`, `MultiJoint`),
`CRRAMultiIssue` (`crra_exists_unique`), Stage 1207
(`SubscriptionMarket`, `subscribed`,
`subscriptions_cannot_exceed_saving`), Stage 1144 (`fair_issue`),
Stage 1149 (`Budget`, `budget_identity`), Stage 1173 (`Funding`).
Stages 1204–1206 are not cited.

**Status: PARTIAL.** One issue at one date. `V0` is supplied here and
derived in Stage 1210; joint funding clearing against investment demand
is Stage 1209; the repeated-issue price path (`PricedIssuance`,
`NavPricedIssuance`) is cited as regression territory, not re-derived;
recognition quality behind subscriber cash is supplied (Wave 8).

**Not claimed.** Any number about a real economy.
-/

namespace ComputeEquityIssueClearing

open Finset

/-- One primary equity issue by a compute firm at one date: pre-issue
enterprise value `V0` (Stage 1210 leg, supplied here), issue size `gi`
relative to the existing unit, fraction `lam` of the issue sold to
subscribers (the rest granted), and aggregate subscriber cash (the
Stage 1207 leg). -/
structure EquityIssue where
  V0 : ℝ
  gi : ℝ
  lam : ℝ
  cash : ℝ

/-- The clearing issue price: Stage 894's cash-limited price, the
no-arbitrage price capped by what subscriber cash can pay for the sold
fraction. -/
noncomputable def issuePrice (e : EquityIssue) : ℝ :=
  CashLimitedIssue.cashPrice e.V0 e.gi e.lam e.cash

/-- Cash proceeds of the issue: price times units sold. The granted
fraction raises no cash. -/
noncomputable def proceeds (e : EquityIssue) : ℝ :=
  issuePrice e * (e.lam * e.gi)

/-- **The issue clears at the no-arbitrage price when cash suffices.**
Unit value is preserved, subscribers gain nothing, and the full-sale case
recovers Stage 1144's fair issue at price `V0`. -/
theorem issue_clears_at_pstar (e : EquityIssue) (hgi : 0 < e.gi)
    (hlam : 0 < e.lam) (hlam1 : e.lam ≤ 1)
    (hcash : e.lam * e.gi * NoArbitrageIssue.pstar e.V0 e.gi e.lam
      ≤ e.cash) :
    issuePrice e = NoArbitrageIssue.pstar e.V0 e.gi e.lam ∧
    NoArbitrageIssue.unitValue e.V0 e.gi e.lam (issuePrice e)
      = issuePrice e ∧
    StrategicIssuance.buyerGain e.V0 e.gi e.lam (issuePrice e) = 0 ∧
    (e.lam = 1 → issuePrice e = e.V0 ∧
      NoArbitrageIssue.pstar e.V0 e.gi 1 = e.V0) := by
  obtain ⟨hprice, -⟩ := CashLimitedIssue.cash_enough e.V0 e.gi e.lam
    e.cash hgi hlam hlam1 hcash
  have hprice' : issuePrice e
      = NoArbitrageIssue.pstar e.V0 e.gi e.lam := hprice
  refine ⟨hprice', ?_, ?_, fun hlam1' => ?_⟩
  · rw [hprice']
    exact NoArbitrageIssue.unitValue_pstar e.V0 e.gi e.lam hgi.le hlam1
  · rw [hprice']
    exact (StrategicIssuance.transfer_free_iff e.V0 e.gi e.lam
      (NoArbitrageIssue.pstar e.V0 e.gi e.lam) hgi.le hlam1
      (mul_pos hlam hgi)).2 rfl
  · have hfair := (ComputeOwnershipDistribution.fair_issue
      (V0 := e.V0) (γ := e.gi) (s := 1) hgi.le).1
    refine ⟨?_, hfair⟩
    rw [hprice', hlam1']
    exact hfair

/-- **Off-price issues transfer value, with sign.** Below `pstar`
subscribers gain; above it they lose and holders plus grantees gain
exactly that amount; gains sum to zero at every price; at `pstar` the
holders' loss is exactly the grant's value. -/
theorem off_price_transfer_signed (e : EquityIssue) (p : ℝ)
    (hgi : 0 < e.gi) (hlam : 0 < e.lam) (hlam1 : e.lam ≤ 1) :
    (p < NoArbitrageIssue.pstar e.V0 e.gi e.lam →
      0 < StrategicIssuance.buyerGain e.V0 e.gi e.lam p) ∧
    (NoArbitrageIssue.pstar e.V0 e.gi e.lam < p →
      StrategicIssuance.buyerGain e.V0 e.gi e.lam p < 0 ∧
      StrategicIssuance.holderGain e.V0 e.gi e.lam p
        + StrategicIssuance.grantValue e.V0 e.gi e.lam p
        = -StrategicIssuance.buyerGain e.V0 e.gi e.lam p) ∧
    StrategicIssuance.buyerGain e.V0 e.gi e.lam p
      + StrategicIssuance.holderGain e.V0 e.gi e.lam p
      + StrategicIssuance.grantValue e.V0 e.gi e.lam p = 0 ∧
    e.V0 - NoArbitrageIssue.pstar e.V0 e.gi e.lam
      = (1 - e.lam) * e.gi * NoArbitrageIssue.pstar e.V0 e.gi e.lam := by
  refine ⟨fun hp => ?_, fun hp => ?_,
    StrategicIssuance.gains_sum_zero e.V0 e.gi e.lam p hgi.le,
    NoArbitrageIssue.dilution_equals_grant e.V0 e.gi e.lam hgi.le hlam1⟩
  · unfold StrategicIssuance.buyerGain
    exact mul_pos (mul_pos hlam hgi)
      (sub_pos.2 (NoArbitrageIssue.below_profitable e.V0 e.gi e.lam p
        hgi.le hlam1 hp))
  · exact StrategicIssuance.above_transfers e.V0 e.gi e.lam p hgi.le
      hlam1 (mul_pos hlam hgi) hp

/-- **Cash-limited discount.** When subscriber cash binds, the clearing
price is below `pstar`, subscribers gain strictly, existing units lose
value against `pstar`, and proceeds are exactly the cash available. -/
theorem cash_limited_discount (e : EquityIssue) (hgi : 0 < e.gi)
    (hlam : 0 < e.lam) (hlam1 : e.lam ≤ 1)
    (hcash : e.cash
      < e.lam * e.gi * NoArbitrageIssue.pstar e.V0 e.gi e.lam) :
    issuePrice e = e.cash / (e.lam * e.gi) ∧
    issuePrice e < NoArbitrageIssue.pstar e.V0 e.gi e.lam ∧
    0 < CashLimitedIssue.buyerGain e.V0 e.gi e.lam (issuePrice e) ∧
    NoArbitrageIssue.unitValue e.V0 e.gi e.lam (issuePrice e)
      < NoArbitrageIssue.pstar e.V0 e.gi e.lam ∧
    proceeds e = e.cash := by
  obtain ⟨hprice, hlt⟩ := CashLimitedIssue.cash_short_price e.V0 e.gi
    e.lam e.cash hgi hlam hcash
  have hprice' : issuePrice e = e.cash / (e.lam * e.gi) := hprice
  have hgain : 0 < CashLimitedIssue.buyerGain e.V0 e.gi e.lam
      (issuePrice e) :=
    CashLimitedIssue.cash_short_buyers_gain e.V0 e.gi e.lam e.cash hgi
      hlam hlam1 hcash
  have hholders : NoArbitrageIssue.unitValue e.V0 e.gi e.lam
        (issuePrice e)
      < NoArbitrageIssue.pstar e.V0 e.gi e.lam :=
    CashLimitedIssue.cash_short_holders_lose e.V0 e.gi e.lam e.cash hgi
      hlam hlam1 hcash
  refine ⟨hprice', by rw [hprice']; exact hlt, hgain, hholders, ?_⟩
  unfold proceeds
  rw [hprice']
  exact div_mul_cancel₀ e.cash (mul_pos hlam hgi).ne'

/-- **Demand-side clearing.** Log-demand subscribers clear at positive
prices with demand equal to supply issue by issue; CRRA subscribers with
curvature `σ` (the `γ` of `CRRAMultiIssue`, renamed) clear uniquely. -/
theorem demand_side_clearing {J I : Type*} [Fintype J] [Fintype I]
    [Nonempty I] (θ K A : J → ℝ) (hθ : ∀ j, 0 < θ j)
    (hK : ∀ j, 0 < K j) (hA : ∀ j, 0 < A j)
    (w β σ : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (hβ : ∀ i j, 0 < β i j) (hσ : ∀ i j, 0 < σ i j) :
    (∃ q, MultiIssueEquilibrium.MultiJoint θ K
        (MultiIssueEquilibrium.logDemand A) q ∧
      (∀ j, 0 < q j) ∧
      ∀ j, MultiIssueEquilibrium.logDemand A q j
        = JointProduction.supplyAt (θ j) (K j) (q j)) ∧
    ∃! q, MultiIssueEquilibrium.MultiJoint θ K
      (BeyondLogUniqueness.sepDemand
        fun j x => ∑ i, BeyondLogUniqueness.crraSave (w i j) (β i j)
          (σ i j) x) q := by
  obtain ⟨q, hq⟩ := MultiIssueEquilibrium.log_exists (J := J) θ K A hθ
    hK hA
  refine ⟨⟨q, hq, hq.price_pos, hq.clears⟩, ?_⟩
  exact CRRAMultiIssue.crra_exists_unique (J := J) (I := I) θ K hθ hK
    w β σ hw hβ hσ

/-- **Bid-aggregated clearing.** The voted price clears, is unique, fair
bids recover `pstar` with zero subscriber gain, and in the full-sale
household form transfer-freedom holds exactly at `p = V0`. Governance of
the bidding rule is deferred to Wave 9. -/
theorem voted_price_regression {ι : Type*} [Fintype ι] (e : EquityIssue)
    (b s : ι → ℝ) (hgi : 0 < e.gi) (hlam : 0 < e.lam)
    (hlam1 : e.lam ≤ 1) (hb : 0 < ∑ j, b j)
    (hfair : ∑ j, b j
      = e.lam * e.gi * NoArbitrageIssue.pstar e.V0 e.gi e.lam)
    (p : ℝ) (h0 : ι) (hh0 : b h0 / ∑ j, b j ≠ s h0)
    (hB : ∑ j, b j = e.gi * p) :
    0 < PricedVote.clearPrice e.gi e.lam b ∧
    PricedVote.clearPrice e.gi e.lam b * (e.lam * e.gi) = ∑ j, b j ∧
    (∀ p', p' * (e.lam * e.gi) = ∑ j, b j →
      p' = PricedVote.clearPrice e.gi e.lam b) ∧
    PricedVote.clearPrice e.gi e.lam b
      = NoArbitrageIssue.pstar e.V0 e.gi e.lam ∧
    StrategicIssuance.buyerGain e.V0 e.gi e.lam
        (PricedVote.clearPrice e.gi e.lam b) = 0 ∧
    ((∀ h, PricedVote.transfer e.gi 1 e.V0 s b h = 0) ↔ p = e.V0) := by
  obtain ⟨hpos, hclears⟩ := PricedVote.price_clears (I := ι) e.gi e.lam
    b hgi hlam hb
  have huniq : ∀ p', p' * (e.lam * e.gi) = ∑ j, b j →
      p' = PricedVote.clearPrice e.gi e.lam b :=
    fun p' hp' => PricedVote.price_unique (I := ι) e.gi e.lam p' b hgi
      hlam hp'
  have hprice : PricedVote.clearPrice e.gi e.lam b
      = NoArbitrageIssue.pstar e.V0 e.gi e.lam := by
    have h := huniq (NoArbitrageIssue.pstar e.V0 e.gi e.lam) (by
      rw [hfair]; ring)
    exact h.symm
  refine ⟨hpos, hclears, huniq, hprice, ?_,
    StrategicIssuance.fair_unique_one (I := ι) e.gi e.V0 p s b hgi hB
      hb h0 hh0⟩
  rw [hprice]
  exact (StrategicIssuance.transfer_free_iff e.V0 e.gi e.lam
    (NoArbitrageIssue.pstar e.V0 e.gi e.lam) hgi.le hlam1
    (mul_pos hlam hgi)).2 rfl

/-- **Proceeds never exceed subscriber cash.** The clearing price is
capped by cash per sold unit, so price times units sold fits inside the
cash that must pay for it. -/
theorem proceeds_le_cash (e : EquityIssue) (hgi : 0 < e.gi)
    (hlam : 0 < e.lam) : proceeds e ≤ e.cash := by
  have hlg : 0 < e.lam * e.gi := mul_pos hlam hgi
  unfold proceeds issuePrice CashLimitedIssue.cashPrice
  calc min (NoArbitrageIssue.pstar e.V0 e.gi e.lam)
        (e.cash / (e.lam * e.gi)) * (e.lam * e.gi)
      ≤ (e.cash / (e.lam * e.gi)) * (e.lam * e.gi) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hlg.le
    _ = e.cash := div_mul_cancel₀ e.cash hlg.ne'

/-- **Proceeds identity.** Sold plus granted units exhaust the issue;
proceeds enter Stage 1149's budget as finance-in and Stage 1173's
identity as the subscribed leg; with subscriber cash identified as
Stage 1207 allocated saving, proceeds plus retained cash fit inside
subscribed funds, which themselves fit inside saving plus retained. -/
theorem proceeds_identity {ι : Type*} [Fintype ι] (e : EquityIssue)
    (hgi : 0 < e.gi) (hlam : 0 < e.lam)
    (bgt : ComputeFirmBudgetPath.Budget) (t : ℕ)
    (hfin : bgt.financeIn t = proceeds e)
    (savings retained invGoods invComputeCash : ℝ)
    (hfund : FirmComputeInvestmentFunding.Funding savings retained
      invGoods invComputeCash)
    (hsav : savings = proceeds e)
    (m : EndogenousComputeSubscriptions.SubscriptionMarket ι)
    (hcash : e.cash = ∑ i, m.alloc i * m.saving i)
    (hsaving : ∀ i, 0 ≤ m.saving i) (halloc : ∀ i, m.alloc i ≤ 1)
    (α : ι → ℝ) (hα : ∑ i, α i = 1) :
    e.lam * e.gi + (1 - e.lam) * e.gi = e.gi ∧
    bgt.cash (t + 1) = bgt.cash t + bgt.receipts t
      + bgt.resaleProceeds t + proceeds e
      - bgt.inputCost t - bgt.wages t - bgt.maintenance t
      - bgt.capex t - bgt.distributions t ∧
    invGoods + invComputeCash = proceeds e + retained ∧
    proceeds e + m.retained
      ≤ EndogenousComputeSubscriptions.subscribed m ∧
    EndogenousComputeSubscriptions.subscribed m
      ≤ (∑ i, m.saving i) + m.retained := by
  have hbound :=
    (EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving
      (ι := ι) m hsaving halloc α hα).1
  refine ⟨by ring, ?_, by rw [hfund.identity, hsav], ?_, hbound⟩
  · have h := ComputeFirmBudgetPath.budget_identity (b := bgt) t
    rw [hfin] at h
    exact h
  · unfold EndogenousComputeSubscriptions.subscribed
    have hle := proceeds_le_cash e hgi hlam
    rw [hcash] at hle
    linarith

/-- **NEGATIVE: a monopoly issuer is bounded by subscriber budgets.**
Against captive subscribers there is no best price; against budgets the
budget-exhausting price raises exactly total bids in proceeds, and value
extraction from subscribers is positive exactly when budgets exceed the
fair cost of the sold fraction. -/
theorem monopoly_issuer_bounded {ι : Type*} [Fintype ι]
    (e : EquityIssue) (b : ι → ℝ) (hgi : 0 < e.gi) (hlam : 0 < e.lam)
    (hlam1 : e.lam ≤ 1) :
    (¬ ∃ p, ∀ q, StrategicIssuance.holderGain e.V0 e.gi e.lam q
      ≤ StrategicIssuance.holderGain e.V0 e.gi e.lam p) ∧
    PricedVote.clearPrice e.gi e.lam b * (e.lam * e.gi) = ∑ j, b j ∧
    (0 < -StrategicIssuance.buyerGain e.V0 e.gi e.lam
        (PricedVote.clearPrice e.gi e.lam b) ↔
      e.lam * e.gi * NoArbitrageIssue.pstar e.V0 e.gi e.lam
        < ∑ j, b j) := by
  refine ⟨StrategicIssuance.no_monopoly_optimum e.V0 e.gi e.lam hgi.le
      (mul_pos hlam hgi),
    (StrategicIssuance.budget_monopoly (I := ι) e.V0 e.gi e.lam b
      hgi.le (mul_pos hlam hgi)).1,
    (StrategicIssuance.budget_extraction (I := ι) e.V0 e.gi e.lam b
      hgi.le hlam1 (mul_pos hlam hgi)).2⟩

/-- **NEGATIVE: issue price is not funding.** At fixed subscriber cash in
the cash-short regime, a higher pre-issue value mark — hence a higher
no-arbitrage price — leaves proceeds unchanged at exactly the cash
available. Valuation marks do not fund capex. -/
theorem issue_price_not_funding (e e' : EquityIssue) (hgi : 0 < e.gi)
    (hlam : 0 < e.lam) (hlam1 : e.lam ≤ 1)
    (hgi' : e'.gi = e.gi) (hlam' : e'.lam = e.lam)
    (hcash' : e'.cash = e.cash) (_hV : e.V0 < e'.V0)
    (hshort : e.cash
      < e.lam * e.gi * NoArbitrageIssue.pstar e.V0 e.gi e.lam)
    (hshort' : e'.cash
      < e'.lam * e'.gi * NoArbitrageIssue.pstar e'.V0 e'.gi e'.lam) :
    proceeds e = e.cash ∧ proceeds e' = e.cash ∧
    proceeds e' = proceeds e ∧ proceeds e ≤ e.cash := by
  have h1 := (cash_limited_discount e hgi hlam hlam1 hshort).2.2.2.2
  have hgi'' : 0 < e'.gi := by rw [hgi']; exact hgi
  have hlam'' : 0 < e'.lam := by rw [hlam']; exact hlam
  have hlam1' : e'.lam ≤ 1 := by rw [hlam']; exact hlam1
  have h2 := (cash_limited_discount e' hgi'' hlam'' hlam1'
    hshort').2.2.2.2
  rw [hcash'] at h2
  exact ⟨h1, h2, by rw [h1, h2], proceeds_le_cash e hgi hlam⟩

end ComputeEquityIssueClearing

#print axioms ComputeEquityIssueClearing.EquityIssue
#print axioms ComputeEquityIssueClearing.issuePrice
#print axioms ComputeEquityIssueClearing.proceeds
#print axioms ComputeEquityIssueClearing.issue_clears_at_pstar
#print axioms ComputeEquityIssueClearing.off_price_transfer_signed
#print axioms ComputeEquityIssueClearing.cash_limited_discount
#print axioms ComputeEquityIssueClearing.demand_side_clearing
#print axioms ComputeEquityIssueClearing.voted_price_regression
#print axioms ComputeEquityIssueClearing.proceeds_le_cash
#print axioms ComputeEquityIssueClearing.proceeds_identity
#print axioms ComputeEquityIssueClearing.monopoly_issuer_bounded
#print axioms ComputeEquityIssueClearing.issue_price_not_funding
