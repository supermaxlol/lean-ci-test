/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SecondaryTrading
import OwnershipAMMAndConsensus
import ComputeAssetRegister
import RiskAdjustedComputeEquityValuation
import FirmComputeInvestmentFunding
import UnequalPatienceComputeGE

/-!
# Compute secondary ownership market (Stage 1213)

Existing ownership claims on compute capacity can change hands. This
stage prices that secondary market against Stage 1210's risk-adjusted
equity value, reconciles post-trade shares against Stage 1148's asset
register, gives the constant-function market maker form of the same
price, signs the liquidity discount a forced seller pays, and proves
the primary/secondary funding distinction as accounting: secondary
volume, however large, funds nothing. Cash moves between households;
only primary issuance (Stage 1208, not yet landed) puts new cash into
the firm, and only Stage 1173's funding identity turns cash into
investment.

**Supplied:** pre-trade shares, trader cash and motives, market form
(auction or market maker), buyer cash, the state prices and cash-flow
process behind Stage 1210 value. **Derived:** the clearing price
condition, register conservation under transfer, the fair-price
no-gain result, the primary/secondary price anchor and arbitrage
bound, the market maker marginal price, the signed liquidity
discount, and the zero funding contribution of secondary volume.

* `secondary_clearing`: with positive aggregate cash and claims, an
  optimal secondary profile clearing to zero net trade exists exactly
  at price equal to per-claim value (`SecondaryTrading.clearing_iff`),
  and post-trade shares sum to pre-trade shares. Ownership moves;
  claims outstanding do not.
* `register_conserved`: post-trade shares still exhaust the register
  book value and the Stage 1126 cash flow still splits by outflow
  cause (Stage 1148 `claims_reconcile` at post-trade shares).
* `fair_price_no_gain`: at price equal to Stage 1210 per-claim value
  no trader gains or loses in value terms
  (`SecondaryTrading.fair_no_gain`), and signed gains sum to zero at
  any price when trades clear. Gains from trade are liquidity and
  rebalancing gains, not value creation.
* `primary_secondary_anchor`: a fair primary issue leaves the
  secondary price at value (`SecondaryTrading.fair_issue_keeps_price`,
  `law_one_price`), Stage 1210's fair issue price `V / N` gives
  subscribers zero gain, and a discounted issue gives subscribers a
  strictly positive signed gain `n * (V - N * π) / (N + n)` — the
  arbitrage bound pulling the secondary price toward the issue price.
* `amm_form`: on a constant-function market maker the discrete buy
  rate equals the sell rate and is positive, and under strict
  convexity the finite-trade sell rate sits below the marginal rate
  below the buy rate: price impact is signed, and the marginal rate
  is the secondary price. Reserves behind the quote are locked
  liquidity; market making is funded, not free.
* `liquidity_discount`: a forced seller of `u` units facing buyer
  cash `B < v * u` transacts at `B / u < v`; the discount
  `u * (v - B / u)` is a signed transfer to the liquid buyer, whose
  share rises. Repeated, this is the secondary channel behind
  Stage 1181 concentration (`patient_accumulation`).
* `round_trip_cost`: buying then reselling the same units nets
  `u * (p₂ - p₁)`, zero at one price and strictly negative under any
  spread. Churn creates no funding and no value.
* `secondary_creates_no_funding` (NEGATIVE, headline): for every
  secondary market, aggregate cash paid by traders is zero, Stage
  1173's funding identity is exactly what it was without the market,
  no positive top-up to compute investment is funded by trading, and
  gross volume is unbounded (two traders swapping `t` units) while
  the funding contribution stays zero. A rising secondary price funds
  no capex unless the firm issues primary equity into it.
* `price_signal_not_capacity` (NEGATIVE): a secondary price above
  replacement cost signals profitable primary issuance, but with no
  saving and no retained cash funded compute investment is zero at
  every price, so next-period compute capital is the depreciated
  stock whatever the price signal says. Signal without subscription
  response leaves capacity unchanged.

**Built on.** `SecondaryTrading` (`wealth`, `Feasible`, `Optimal`,
`Clears`, `clearing_iff`, `fair_no_gain`, `trade_sum_zero`,
`law_one_price`, `fair_issue_keeps_price`), `OwnershipAMMAndConsensus`
(constant-function market maker buy/sell/marginal rates), Stage 1148
(`claims_reconcile`), Stage 1210 (`equityValue`,
`issue_price_anchor`), Stage 1173 (`Funding`, `no_external_funds`),
Stage 1181 (`sharePath`, `patient_concentration`). Stage 1208's
primary subscription clearing and Stage 1211's liquidity stack are
not yet landed; the anchor is stated through Stage 1210's fair issue
price and the abstract no-arbitrage issue price, and the forced-sale
motive is supplied, not derived from a liquidity call.

**Status: PARTIAL.** One claim class, risk-neutral traders who agree
on value, supplied liquidity needs and market form. Multi-project
relative prices are Stage 1216; price formation under disagreement,
spreads from inventory risk, and borrowing to buy claims are not
covered.

**Not claimed.** That secondary markets are useless — liquidity,
rebalancing and price discovery are real; the claim is only that
they fund no investment. Any number about a real economy.
-/

namespace ComputeSecondaryOwnershipMarket

open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι]

/-- A secondary market in existing ownership claims: pre-trade shares
on the simplex, net units bought (summing to zero when the market
clears), and the secondary price per unit. The firm is not a trader. -/
structure SecondaryMarket (ι : Type*) [Fintype ι] where
  share : ι → ℝ
  trade : ι → ℝ
  price : ℝ

/-- Post-trade ownership share. -/
def postShare (m : SecondaryMarket ι) (i : ι) : ℝ := m.share i + m.trade i

/-- Gross secondary volume: total units changing hands, both sides
counted. -/
def grossVolume (m : SecondaryMarket ι) : ℝ := ∑ i, |m.trade i|

/-- **Secondary clearing.** With positive aggregate cash and claims, an
optimal profile clearing to zero net trade exists exactly at price
equal to per-claim value; and whenever net trade sums to zero,
post-trade shares sum to pre-trade shares. -/
theorem secondary_clearing (v p : ℝ) (cash share : ι → ℝ)
    (hp : 0 < p) (hcash : ∀ i, 0 ≤ cash i) (hshare : ∀ i, 0 ≤ share i)
    (hC : 0 < ∑ i, cash i) (hS : 0 < ∑ i, share i)
    (m : SecondaryMarket ι) (hmshare : m.share = share)
    (hmtrade : ∑ i, m.trade i = 0) :
    ((∃ z, SecondaryTrading.Clears v p cash share z) ↔ p = v) ∧
      (∑ i, postShare m i) = ∑ i, share i := by
  refine ⟨SecondaryTrading.clearing_iff v p cash share hp hcash hshare hC hS, ?_⟩
  calc (∑ i, postShare m i) = ∑ i, (share i + m.trade i) :=
        Finset.sum_congr rfl fun i _ => by simp only [postShare, hmshare]
    _ = (∑ i, share i) + ∑ i, m.trade i := Finset.sum_add_distrib
    _ = ∑ i, share i := by rw [hmtrade, add_zero]

/-- **The register is conserved under transfer.** Post-trade shares
summing to one still exhaust the Stage 1148 register book value, and
the owner cash flow still splits by outflow cause. Trading changes
who holds the claim, not what the claim is on. -/
theorem register_conserved {J : Type*} [Fintype J]
    (m : SecondaryMarket ι) (hsum : ∑ i, postShare m i = 1)
    (r : ComputeAssetRegister.Register J) (Kc δc : ℕ → ℝ)
    (p q c : ℝ) (t : ℕ)
    (hdec : δc t * Kc t = (∑ j, r.wear j t) + (∑ j, r.retired j t)
      + (∑ j, r.resold j t)) :
    (∑ i, postShare m i * (q * r.Kreg t)) = q * r.Kreg t ∧
      ComputeClaims.cashFlow p q (δc t) c (Kc t) =
        p * Kc t - q * ((∑ j, r.wear j t) + (∑ j, r.retired j t)
          + (∑ j, r.resold j t)) - c :=
  ComputeAssetRegister.claims_reconcile (r := r) (Kc := Kc) (δc := δc)
    (postShare m) hsum p q c t hdec

/-- **At fair price no trader gains.** When the secondary price equals
Stage 1210 per-claim equity value, every trader's end wealth is cash
plus pre-trade claim value, whatever they trade; and at any price,
signed gains over a clearing profile sum to zero. -/
theorem fair_price_no_gain {S : Type*} [Fintype S]
    (ψ cf : S → ℝ) (cash share trade : ι → ℝ)
    (htrade : ∑ i, trade i = 0) (p : ℝ) :
    (∀ i, SecondaryTrading.wealth
        (RiskAdjustedComputeEquityValuation.equityValue ψ cf)
        (RiskAdjustedComputeEquityValuation.equityValue ψ cf)
        (cash i) (share i) (trade i)
      = cash i + share i *
        RiskAdjustedComputeEquityValuation.equityValue ψ cf) ∧
      (∑ i, trade i *
        (RiskAdjustedComputeEquityValuation.equityValue ψ cf - p)) = 0 :=
  ⟨fun i => SecondaryTrading.fair_no_gain _ (cash i) (share i) (trade i),
    SecondaryTrading.trade_sum_zero _ p trade htrade⟩

/-- **Primary/secondary anchor.** A fair primary issue leaves the
secondary price at value and post-issue unit value equals the issue
price; Stage 1210's fair issue price gives subscribers zero gain,
while a discounted issue gives a strictly positive signed gain, the
arbitrage bound between issue and secondary prices. -/
theorem primary_secondary_anchor (V0 γ lam cash share trade : ℝ)
    (hγ : 0 ≤ γ) (hlam : lam ≤ 1)
    (V N n π : ℝ) (hN : 0 < N) (hn : 0 < n) :
    (NoArbitrageIssue.pstar V0 γ 1 = V0 ∧
      NoArbitrageIssue.unitValue V0 γ 1 (NoArbitrageIssue.pstar V0 γ 1)
        = V0) ∧
      (NoArbitrageIssue.unitValue V0 γ lam (NoArbitrageIssue.pstar V0 γ lam)
          = NoArbitrageIssue.pstar V0 γ lam ∧
        SecondaryTrading.wealth
            (NoArbitrageIssue.unitValue V0 γ lam
              (NoArbitrageIssue.pstar V0 γ lam))
            (NoArbitrageIssue.pstar V0 γ lam) cash share trade
          = cash + share * NoArbitrageIssue.pstar V0 γ lam) ∧
      (π = V / N →
        n * ((V + n * π) / (N + n)) - n * π = 0) ∧
      (π < V / N → 0 < n * ((V + n * π) / (N + n)) - n * π) := by
  have hanchor := RiskAdjustedComputeEquityValuation.issue_price_anchor
    V N n π hN hn
  refine ⟨SecondaryTrading.fair_issue_keeps_price V0 γ hγ,
    SecondaryTrading.law_one_price V0 γ lam cash share trade hγ hlam,
    hanchor.2.1, fun hπ => ?_⟩
  rw [hanchor.1]
  apply div_pos _ (by linarith)
  have hNV : N * π < V := by
    have h := (lt_div_iff₀ hN).1 hπ
    linarith
  nlinarith [mul_pos hn (show 0 < V - N * π by linarith)]

/-- **Market maker form.** On a constant-function market maker the
discrete buy rate equals the sell rate and is positive — one marginal
secondary price — while under strict convexity finite trades cross a
signed spread around the marginal rate: sell below, buy above. Price
impact is a cost of immediacy, paid to locked reserve liquidity. -/
theorem amm_form
    (M : OwnershipAMMAndConsensus.AMMCore.ConstantFunctionMarketMaker)
    (G : OwnershipAMMAndConsensus.AMMCore.ReserveGrid)
    [OwnershipAMMAndConsensus.AMMCore.IsCFMM M]
    [OwnershipAMMAndConsensus.AMMCore.IsReserveGrid G]
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) M.levelFun)
    (hdiff : DifferentiableOn ℝ M.levelFun (Set.Ioi 0))
    (j : Fin (2 * G.halfLen)) (hj : 0 < j.val) :
    M.buyRate G j = M.sellRate G j ∧ 0 < M.buyRate G j ∧
      M.sellRate G j < M.marginalRate (G.grid j.castSucc) ∧
      M.marginalRate (G.grid j.succ) < M.buyRate G j := by
  have hspread :=
    M.sellRate_lt_marginalRate_lt_buyRate G hconv hdiff
  exact ⟨M.buyRate_eq_sellRate G j, M.buyRate_pos G j,
    hspread.1 j hj, hspread.2 j⟩

/-- **Liquidity discount.** A forced seller of `u` units facing buyer
cash `B` below value `v * u` transacts at `B / u < v`. The discount
`u * v - B` is a signed transfer: the buyer's value gain, the
seller's value loss, and the buyer's share rises by `u`. -/
theorem liquidity_discount (v u B shareB shareS : ℝ)
    (hu : 0 < u) (hB : 0 ≤ B) (hshort : B < v * u) :
    B / u < v ∧
      u * (v - B / u) = u * v - B ∧
      0 < u * v - B ∧
      shareB < shareB + u ∧
      shareS - u < shareS := by
  have hprice : B / u < v := by
    rw [div_lt_iff₀ hu]
    linarith
  refine ⟨hprice, by field_simp, by linarith, by linarith,
    by linarith⟩

/-- **The secondary channel concentrates.** With every unit sold to
the market and a uniquely most patient type, that type's share is
monotone and tends to one while every less patient share tends to
zero (Stage 1181): liquid, patient holders accumulate through
secondary purchases from forced and impatient sellers. -/
theorem patient_accumulation [Nonempty ι] {γ : ℝ} {β x0 : ι → ℝ}
    {i : ι} (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hx0 : VotedOwnership.Simplex x0) (hi0 : 0 < x0 i)
    (hmax : ∀ j, j ≠ i → β j < β i) :
    Monotone (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) ∧
      (∀ j, j ≠ i → Filter.Tendsto
        (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
        Filter.atTop (nhds 0)) ∧
      Filter.Tendsto
        (fun t => UnequalPatienceComputeGE.sharePath γ 1 β x0 t i)
        Filter.atTop (nhds 1) :=
  UnequalPatienceComputeGE.patient_concentration (γ := γ) (β := β)
    (x0 := x0) (i := i) hγ hβ hx0 hi0 hmax

/-- **Round-trip cost.** Buying `u` units at `p₁` and reselling at
`p₂` nets `u * (p₂ - p₁)`: zero at a single fair price, strictly
negative under any spread or price impact. Churn creates neither
funding nor value. -/
theorem round_trip_cost (v cash share u p₁ p₂ : ℝ) (hu : 0 < u) :
    SecondaryTrading.wealth v p₂ (cash - p₁ * u) (share + u) (-u)
        - (cash + share * v) = u * (p₂ - p₁) ∧
      (p₂ = p₁ → u * (p₂ - p₁) = 0) ∧
      (p₂ < p₁ → u * (p₂ - p₁) < 0) := by
  refine ⟨by unfold SecondaryTrading.wealth; ring, fun h => by
    rw [h]; ring, fun h => by nlinarith⟩

/-- **NEGATIVE (headline): secondary volume funds nothing.** For every
secondary market clearing to zero net trade, aggregate cash paid by
traders is zero; Stage 1173's funding identity is unchanged by the
market's existence; no positive top-up to compute investment is
funded by trading; and gross volume is unbounded — two traders
swapping `t` units at any price — while every one of those funding
quantities stays at zero. Secondary cash moves between households.
Only primary issuance puts cash into the firm. -/
theorem secondary_creates_no_funding (m : SecondaryMarket ι)
    (htrade : ∑ i, m.trade i = 0)
    {savings retained invGoods invComputeCash : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding savings retained
      invGoods invComputeCash) :
    (∑ i, m.price * m.trade i) = 0 ∧
      invGoods + invComputeCash = savings + retained ∧
      (∀ Δ : ℝ, 0 < Δ → ¬ FirmComputeInvestmentFunding.Funding
        savings retained invGoods (invComputeCash + Δ)) ∧
      (∀ t p : ℝ, ∃ m' : SecondaryMarket (Fin 2),
        grossVolume m' = 2 * |t| ∧ m'.price = p ∧
        (∑ i, m'.price * m'.trade i) = 0) := by
  refine ⟨by rw [← Finset.mul_sum, htrade, mul_zero], hfund.identity,
    fun Δ hΔ htop => by
      have h := htop.identity
      linarith [hfund.identity], fun t p => ?_⟩
  refine ⟨⟨fun _ => 0, ![t, -t], p⟩, ?_, rfl, ?_⟩
  · unfold grossVolume
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, abs_neg]
    ring
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    ring

/-- **NEGATIVE: price signal is not capacity.** With no saving and no
retained cash, funded compute investment is zero at every secondary
price, including prices above replacement cost `q`; next-period
compute capital is the depreciated stock whatever the signal says.
Capacity rises only when primary subscription delivers real
investment through Stage 1173's identity. -/
theorem price_signal_not_capacity {invGoods invComputeCash : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding 0 0
      invGoods invComputeCash)
    (hgoods : 0 ≤ invGoods) (hcompute : 0 ≤ invComputeCash)
    (δc Kc q : ℝ) :
    invGoods = 0 ∧ invComputeCash = 0 ∧
      ∀ p : ℝ, q < p →
        (1 - δc) * Kc + invComputeCash = (1 - δc) * Kc := by
  have h := (FirmComputeInvestmentFunding.no_external_funds
    (savings := 0) (retained := 0) (invGoods := invGoods)
    (invComputeCash := invComputeCash) hfund hgoods hcompute).2 rfl rfl
  exact ⟨h.1, h.2, fun p _ => by rw [h.2, add_zero]⟩

end ComputeSecondaryOwnershipMarket

#print axioms ComputeSecondaryOwnershipMarket.SecondaryMarket
#print axioms ComputeSecondaryOwnershipMarket.postShare
#print axioms ComputeSecondaryOwnershipMarket.grossVolume
#print axioms ComputeSecondaryOwnershipMarket.secondary_clearing
#print axioms ComputeSecondaryOwnershipMarket.register_conserved
#print axioms ComputeSecondaryOwnershipMarket.fair_price_no_gain
#print axioms ComputeSecondaryOwnershipMarket.primary_secondary_anchor
#print axioms ComputeSecondaryOwnershipMarket.amm_form
#print axioms ComputeSecondaryOwnershipMarket.liquidity_discount
#print axioms ComputeSecondaryOwnershipMarket.patient_accumulation
#print axioms ComputeSecondaryOwnershipMarket.round_trip_cost
#print axioms ComputeSecondaryOwnershipMarket.secondary_creates_no_funding
#print axioms ComputeSecondaryOwnershipMarket.price_signal_not_capacity
