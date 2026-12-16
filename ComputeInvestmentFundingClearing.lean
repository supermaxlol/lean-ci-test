/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL funding split. Saving, retained cash, subscription quantity and issue terms are supplied inputs to the split. Funding does not create saving or capacity. Endogenous fund supply is OPEN.
 Exact construction: residual investment leg is defined as savings plus retained minus the priority leg. Market clearing, proceeds and return legs are supplied on disconnected objects. Identification with subscribed funds and operator retained cash is OPEN.

-/
import ComputeCapitalTransition
import ComputeEquityIssueClearing
import ComputeReplacementPolicy
import EndogenousComputeSubscriptions
import EndogenousReproducingEconomy
import FinanceabilityFrontier
import FirmComputeInvestmentFunding
import HouseholdPortfolioComputeEquilibrium
import JointGoodsLabourComputeClearing
import MultiIssueEquilibrium

/-!
# Compute investment funding clearing (Stage 1209)

Stage 1207 cleared the subscription quantity and Stage 1208 priced the
new issue. This stage joins those legs to investment demand: investment
actually undertaken is a split of saving plus retained cash satisfying
the Stage 1173 funding identity, at Stage 1182 return equalisation, with
subscription quantity clearing (Stage 1207) and issue proceeds bounded
by subscriber cash (Stage 1208). Replacement is funded at clearing
exactly when its bill fits the funds left after goods investment, and
otherwise the capacity shortfall is priced in money (Stage 1150).

The three channels stay separate. New subscriptions are primary cash
reaching the firm (Stages 1207/1208); retained cash never leaves it
(Stage 1212); secondary trades move cash between households and fund
nothing at the firm (Stage 1213); capital calls reach the firm under a
prior commitment (Stage 1211). Retention and subscription are perfect
substitutes inside the funding identity and imperfect substitutes in
incidence: retained cash funds without creating an ownership share,
subscribed household cash does. A clearing price is not funding and
funding is not real resources: funding clearing does not create saving
(Stage 1173 `no_external_funds`) and does not create capacity
(Stage 1174).

**Supplied:** priority between goods and compute investment (both
residual-claimant forms are stated), desired investment levels, the
subscription market and issue terms of Stages 1207/1208, return
equalisation at the Stage 1182 margin, parameters, demand forms behind
the multi-issue template. Renames at citation boundaries: the issuance
modules' issue-size `γ` is `gi` and their sold fraction is `lam` inside
Stage 1208's `EquityIssue` (not the Stage 1167 compute exponent, which
is `γ` here inside Stage 1177's `grossReturn`); Stage 1147's investment
share is `lam` at its citation. **Derived:** the joint clearing split
under either priority, replacement funding status and priced shortfall,
frontier location, the distribution margin and channel incidence, the
stationary regression, maximal solvent investment.

* `funding_split_of_supplied_funds`: under either supplied priority a clearing
  split exists — the priority leg at its desired level, the other leg
  residual claimant on saving plus retained cash — with the Stage 1207
  market clearing, Stage 1208 proceeds inside subscriber cash, and an
  interior portfolio optimum at return equalisation (Stage 1182
  `portfolio_optimal`).
* `multi_issue_template`: the fixed-point existence template behind the
  joint clearing, `MultiIssueEquilibrium.multi_issue_exists`, stated at
  this stage's boundary for the multi-project assembly (Stage 1216).
* `replacement_funded_at_clearing`: capacity-preserving investment is
  funded at clearing exactly when the Stage 1173
  `replacement_funded_iff` inequality holds; otherwise the funds gap
  equals `q * shortfall` (Stage 1150), and the stock declines exactly
  when the shortfall is positive (`trichotomy`) — underfunding shows up
  as declining compute capital, priced.
* `frontier_form`: clearing investment lies on the
  `FinanceabilityFrontier.exact_frontier`; plans above the frontier do
  not form (`above_frontier_no_formation`) however priced. The frontier
  is a saving constraint, not a price.
* `distribution_margin`: at clearing, marginal distribution crowds out
  compute investment one-for-one in money (Stage 1173
  `distribution_crowds_out`); retention and subscription substitute
  exactly in the identity, while only subscribed household cash creates
  a post-subscription ownership share (Stage 1207
  `post_subscription_shares`) — both halves proved.
* `stationary_funding_regression`: the stationary case recovers Stage
  1182 `stationary_portfolio` (exact replacement of both stocks funded
  from saving plus retained cash, explicit shares, replacement and
  full-cost price criteria) and the Stage 1186 aggregate funding
  identity (`acceptance_tests`).
* `insolvency_boundary`: investment above clearing funds satisfies no
  funding identity and makes the Stage 1149 budget insolvent at the
  next date (Stage 1173 `unfunded_capex_insolvent`); clearing is the
  maximal solvent investment, not merely an equilibrium selection.
* `clearing_not_capacity` (NEGATIVE): funding clearing with a physical
  compute shortage leaves rationing incidence unchanged — demand above
  operator capacity allows no feasible dispatch at any price (Stage
  1174 `price_cannot_clear_physical_shortage`), and joint goods-market
  clearing at zero saving funds nothing (`clearing_without_funding`).
  Finance clearing and physical clearing are separate constraints.
* `cheap_equity_not_cheap_capacity` (NEGATIVE): issuing equity below
  the no-arbitrage price transfers value to subscribers (Stage 1208
  `off_price_transfer_signed`) and raises proceeds bounded by
  subscriber cash, but the real resource cost of capacity is unchanged:
  the Stage 1147 split `q * inv + resourceCost = M` holds at the same
  terms. The discount is a transfer between households, not cheaper
  hardware.

**Built on.** Stage 1173 (`Funding`, `Fundable`,
`replacement_funded_iff`, `distribution_crowds_out`,
`unfunded_capex_insolvent`), Stage 1207 (`SubscriptionMarket`,
`subscribed`, `Clears`, `post_subscription_shares`), Stage 1208
(`EquityIssue`, `issuePrice`, `proceeds`, `proceeds_le_cash`,
`off_price_transfer_signed`), Stage 1182 (`portfolio_optimal`,
`stationary_portfolio`), Stage 1150 (`required`, `shortfall`,
`trichotomy`), Stage 1174 (`JointClearing`, `clearing_without_funding`,
`price_cannot_clear_physical_shortage`), Stage 1147 (`inv`,
`resourceCost`, `spending_split`), Stage 1186 (`ReproducingEconomy`,
`acceptance_tests`), `MultiIssueEquilibrium` (`MultiJoint`,
`multi_issue_exists`), `FinanceabilityFrontier` (`cost`, `Formed`,
`exact_frontier`, `above_frontier_no_formation`). Stages 1204–1206 are
not cited.

**Status: PARTIAL.** One project at one date; general multi-project
clearing is Stage 1216 in restricted form and Wave 10 in general.
Return equalisation and the Stage 1207/1208 legs are hypotheses at
their stated margins, joined here, not re-derived; recognition quality
behind subscribed cash is supplied (Wave 8).

**Not claimed.** Any number about a real economy.
-/

namespace ComputeInvestmentFundingClearing

open Finset

/-- One date of funding clearing for one project: goods investment and
compute investment in money terms, household saving, retained operator
cash, and the Stage 1173 funding identity joining them. There is no
external-funds term. -/
structure FundingClearing where
  invGoods : ℝ
  invComputeCash : ℝ
  savings : ℝ
  retained : ℝ
  hfund : FirmComputeInvestmentFunding.Funding savings retained
    invGoods invComputeCash

/-- **Joint funding clearing exists under either priority.** The
priority leg is undertaken at its desired level and the other leg is
residual claimant on saving plus retained cash; the Stage 1207
subscription market clears, Stage 1208 proceeds fit inside subscriber
cash, and at return equalisation an interior portfolio split of the
funds is optimal (Stage 1182). -/
theorem funding_split_of_supplied_funds {ι : Type*} [Fintype ι]
    (m : EndogenousComputeSubscriptions.SubscriptionMarket ι)
    (hclear : EndogenousComputeSubscriptions.Clears m)
    (e : ComputeEquityIssueClearing.EquityIssue)
    (hgi : 0 < e.gi) (hlam : 0 < e.lam)
    (savings retained g0 c0 : ℝ)
    (hsav : 0 ≤ savings) (hret : 0 ≤ retained)
    (_hg0 : 0 ≤ g0) (_hc0 : 0 ≤ c0)
    (hg0le : g0 ≤ savings + retained)
    (hc0le : c0 ≤ savings + retained)
    (htotal : 0 < savings + retained)
    (A α γ δ K L C δc p q : ℝ)
    (heq : PartialDepreciationHouseholdSaving.grossReturn A α γ δ K L C
      = HouseholdPortfolioComputeEquilibrium.computeReturn δc p q) :
    ∃ f f' : FundingClearing,
      f.invGoods = g0 ∧ f.invComputeCash = savings + retained - g0 ∧
      f'.invComputeCash = c0 ∧ f'.invGoods = savings + retained - c0 ∧
      f.savings = savings ∧ f.retained = retained ∧
      f'.savings = savings ∧ f'.retained = retained ∧
      f.invGoods + f.invComputeCash = savings + retained ∧
      f'.invGoods + f'.invComputeCash = savings + retained ∧
      0 ≤ f.invComputeCash ∧ 0 ≤ f'.invGoods ∧
      EndogenousComputeSubscriptions.subscribed m = m.sought ∧
      ComputeEquityIssueClearing.proceeds e ≤ e.cash ∧
      ∃ x, 0 < x ∧ x < savings + retained ∧
        ∀ y, 0 ≤ y → y ≤ savings + retained →
          HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn
                A α γ δ K L C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
              (savings + retained) y
            ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
              (PartialDepreciationHouseholdSaving.grossReturn
                A α γ δ K L C)
              (HouseholdPortfolioComputeEquilibrium.computeReturn δc p q)
              (savings + retained) x := by
  refine ⟨⟨g0, savings + retained - g0, savings, retained,
      ⟨by ring, hsav, hret⟩⟩,
    ⟨savings + retained - c0, c0, savings, retained,
      ⟨by ring, hsav, hret⟩⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by ring, by ring,
    by linarith, by linarith, hclear,
    ComputeEquityIssueClearing.proceeds_le_cash e hgi hlam, ?_⟩
  exact (HouseholdPortfolioComputeEquilibrium.portfolio_optimal
    A α γ δ K L C δc p q (savings + retained) htotal).mpr heq

/-- **The multi-issue fixed-point template.** Joint clearing prices for
several issues exist under the stated continuity, budget and boundary
conditions (`MultiIssueEquilibrium.multi_issue_exists`); the one-project
clearing above is the residual-claimant form, and the multi-project
assembly is Stage 1216. -/
theorem multi_issue_template {J : Type*} [Fintype J]
    (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (lo hi : J → ℝ) (hlo0 : ∀ j, 0 < lo j) (hlh : lo ≤ hi) (W : ℝ)
    (D : (J → ℝ) → J → ℝ)
    (hD : ∀ j, ContinuousOn (fun q => D q j) (Set.Icc lo hi))
    (hbudget : ∀ q ∈ Set.Icc lo hi, ∀ j, q j * D q j ≤ W)
    (hlow : ∀ q ∈ Set.Icc lo hi, ∀ j, q j = lo j →
      JointProduction.supplyAt (θ j) (K j) (lo j) ≤ D q j)
    (hhigh : ∀ j, W ≤ hi j * JointProduction.supplyAt (θ j) (K j) (hi j)) :
    ∃ q ∈ Set.Icc lo hi, MultiIssueEquilibrium.MultiJoint θ K D q :=
  MultiIssueEquilibrium.multi_issue_exists (J := J) θ K hθ hK lo hi hlo0
    hlh W D hD hbudget hlow hhigh

/-- **Replacement funded at clearing, or the shortfall priced.**
Capacity-preserving investment is fundable exactly when its bill fits
the funds left after goods investment; the funds gap against
replacement equals `q * shortfall`; and the stock declines exactly when
the shortfall is positive. -/
theorem replacement_funded_at_clearing (f : FundingClearing)
    (Kc I δw δr δo : ℕ → ℝ) (q : ℝ) (t : ℕ)
    (hcompute : f.invComputeCash = q * I t)
    (hpath : ∀ s, Kc (s + 1)
      = (1 - (δw s + δr s + δo s)) * Kc s + I s) :
    (FirmComputeInvestmentFunding.Fundable f.savings f.retained
        f.invGoods
        (q * ComputeReplacementPolicy.required Kc δw δr δo t)
      ↔ q * ComputeReplacementPolicy.required Kc δw δr δo t
        ≤ f.savings + f.retained - f.invGoods) ∧
    q * ComputeReplacementPolicy.required Kc δw δr δo t
        - (f.savings + f.retained - f.invGoods)
      = q * ComputeReplacementPolicy.shortfall Kc I δw δr δo t ∧
    (Kc (t + 1) = Kc t
      ↔ I t = ComputeReplacementPolicy.required Kc δw δr δo t) ∧
    (Kc (t + 1) < Kc t
      ↔ 0 < ComputeReplacementPolicy.shortfall Kc I δw δr δo t) := by
  have hrep := FirmComputeInvestmentFunding.replacement_funded_iff
    (Kc := Kc) (I := I) (δw := δw) (δr := δr) (δo := δo) (q := q)
    (savings := f.savings) (retained := f.retained)
    (invGoods := f.invGoods) t f.hfund.savings_nonneg
    f.hfund.retained_nonneg
  have hfund : FirmComputeInvestmentFunding.Funding f.savings f.retained
      f.invGoods (q * I t) := by
    rw [← hcompute]
    exact f.hfund
  have htri := ComputeReplacementPolicy.trichotomy
    (Kc := Kc) (I := I) (δw := δw) (δr := δr) (δo := δo) hpath t
  exact ⟨hrep.1, hrep.2 hfund, htri.1, htri.2.1⟩

/-- **Clearing investment lies on the financeability frontier.** A plan
forms exactly when its cost fits inside price times supply; at clearing
funds the criterion is saving plus retained cash against the same
bound; above the frontier no formation occurs however the issue is
priced. -/
theorem frontier_form {I S : Type*} [Fintype I] [Fintype S]
    (P Q : VoluntaryPrimaryMarket.Plan)
    (E : PrimaryCRRAFormation.Economy I S)
    {q : ℝ} {a : I → ℝ}
    (he : PrimaryCRRAFormation.Equilibrium P E q a)
    (hn : P.cap = Q.cap) (f : FundingClearing)
    (hcost : FinanceabilityFrontier.cost Q = f.savings + f.retained) :
    (FinanceabilityFrontier.Formed Q E
      ↔ FinanceabilityFrontier.cost Q
        ≤ q * VoluntaryPrimaryMarket.supply P) ∧
    (FinanceabilityFrontier.Formed Q E
      ↔ f.savings + f.retained
        ≤ q * VoluntaryPrimaryMarket.supply P) ∧
    (q * VoluntaryPrimaryMarket.supply P
        < FinanceabilityFrontier.cost Q
      → ¬ FinanceabilityFrontier.Formed Q E) := by
  have hfrontier := FinanceabilityFrontier.exact_frontier
    (I := I) (S := S) (q := q) (a := a) P Q E he hn
  refine ⟨hfrontier, by rw [hcost] at hfrontier; exact hfrontier,
    fun hgt => FinanceabilityFrontier.above_frontier_no_formation
      (I := I) (S := S) (q := q) (a := a) P Q E he hn hgt⟩

/-- **The distribution margin and channel incidence.** Raising
distributions by `Δ` lowers retained cash and funded compute
investment by exactly `Δ`; retention and subscription substitute
exactly inside the funding identity; raising the retained leg raises
subscribed funds by the same amount while creating no ownership share,
whereas subscribed household cash creates a positive post-subscription
share. -/
theorem distribution_margin {ι : Type*} [Fintype ι]
    {b b' : ComputeFirmBudgetPath.Budget}
    {savings invGoods c c' Δ : ℝ} (t : ℕ)
    (hrec : b'.receipts t = b.receipts t)
    (hresale : b'.resaleProceeds t = b.resaleProceeds t)
    (hin : b'.inputCost t = b.inputCost t)
    (hwages : b'.wages t = b.wages t)
    (hmaint : b'.maintenance t = b.maintenance t)
    (hdist : b'.distributions t = b.distributions t + Δ)
    (hfund : FirmComputeInvestmentFunding.Funding savings
      (FirmComputeInvestmentFunding.retainedOf b t) invGoods c)
    (hfund' : FirmComputeInvestmentFunding.Funding savings
      (FirmComputeInvestmentFunding.retainedOf b' t) invGoods c')
    (m : EndogenousComputeSubscriptions.SubscriptionMarket ι) (i : ι)
    (hagg : 0 < ∑ j, m.alloc j * m.saving j)
    (hi : 0 < m.alloc i * m.saving i) :
    FirmComputeInvestmentFunding.retainedOf b' t
        = FirmComputeInvestmentFunding.retainedOf b t - Δ ∧
    c' = c - Δ ∧
    (∀ s r g cc Δ' : ℝ, 0 ≤ s → 0 ≤ r → 0 ≤ s + Δ' → 0 ≤ r + Δ' →
      (FirmComputeInvestmentFunding.Funding (s + Δ') r g cc
        ↔ FirmComputeInvestmentFunding.Funding s (r + Δ') g cc)) ∧
    EndogenousComputeSubscriptions.subscribed
        ⟨m.saving, m.alloc, m.retained + Δ, m.sought⟩
      = EndogenousComputeSubscriptions.subscribed m + Δ ∧
    HeterogeneousIssuance.post m.alloc m.saving i
        * (∑ j, m.alloc j * m.saving j)
      = m.alloc i * m.saving i ∧
    0 < HeterogeneousIssuance.post m.alloc m.saving i := by
  have hcrowd := FirmComputeInvestmentFunding.distribution_crowds_out
    (b := b) (b' := b') (savings := savings) (invGoods := invGoods)
    (c := c) (c' := c') (Δ := Δ) t hrec hresale hin hwages hmaint hdist
    hfund hfund'
  have hpost := EndogenousComputeSubscriptions.post_subscription_shares
    (ι := ι) m hagg
  refine ⟨hcrowd.1, hcrowd.2, fun s r g cc Δ' hs hr hs' hr' => ⟨
      fun h => ⟨by linarith [h.identity], hs, hr'⟩,
      fun h => ⟨by linarith [h.identity], hs', hr⟩⟩,
    ?_, hpost.2.1 i, (hpost.2.2.1 i).mpr hi⟩
  unfold EndogenousComputeSubscriptions.subscribed
  ring

/-- **Stationary funding regression.** Exact replacement of both stocks
is funded from saving plus retained cash with explicit shares, dated
compute replacement fits exactly when its bill fits the funds left
after goods replacement, full-cost pricing covers replacement plus
holding exactly at the stated bound, and the Stage 1186 reproducing
economy's aggregate funding identity holds at its stationary values. -/
theorem stationary_funding_regression
    {savings retained δ K q δc Kc p c₀ holding : ℝ}
    (hfund : FirmComputeInvestmentFunding.Funding savings retained
      (δ * K) (q * δc * Kc))
    (hKc : 0 < Kc) (hden : savings + retained ≠ 0)
    (Kcp δw δr δo : ℕ → ℝ) (t : ℕ)
    {I κ : Type*} [Fintype I] [Fintype κ]
    (A6 α6 γ6 uc6 β6 δ6 δc6 lam6 ph6 p6 σ6 θ6 : ℝ)
    (μ φ βi x ℓ mm : I → ℝ) (qa aa6 : κ → ℝ)
    (hA6 : 0 < A6) (hγ6 : 0 < γ6) (hγ61 : γ6 < 1) (huc6 : 0 < uc6)
    (econ : EndogenousReproducingEconomy.ReproducingEconomy
      A6 α6 γ6 uc6 β6 δ6 δc6 lam6 ph6 p6 σ6 θ6 μ φ βi x ℓ mm qa aa6) :
    savings + retained = δ * K + q * δc * Kc ∧
    (δ * K) / (savings + retained)
        + (q * δc * Kc) / (savings + retained) = 1 ∧
    FirmComputeInvestmentFunding.Fundable savings retained (δ * K)
      (q * δc * Kc) ∧
    (FirmComputeInvestmentFunding.Fundable savings retained (δ * K)
        (q * ComputeReplacementPolicy.required Kcp δw δr δo t)
      ↔ q * ComputeReplacementPolicy.required Kcp δw δr δo t
          ≤ savings + retained - δ * K) ∧
    ((q * δc + holding) * Kc ≤ (p - c₀) * Kc
      ↔ c₀ + q * δc + holding ≤ p) ∧
    δ6 * econ.eq.K + ph6 * δc6 * econ.eq.Kc
      = econ.eq.savings + econ.eq.retained := by
  have hstat := HouseholdPortfolioComputeEquilibrium.stationary_portfolio
    (savings := savings) (retained := retained) (δ := δ) (K := K)
    (q := q) (δc := δc) (Kc := Kc) (p := p) (c₀ := c₀)
    (holding := holding) hfund hKc hden Kcp δw δr δo t
  have hacc := EndogenousReproducingEconomy.acceptance_tests
    (I := I) (κ := κ) A6 α6 γ6 uc6 β6 δ6 δc6 lam6 ph6 p6 σ6 θ6
    μ φ βi x ℓ mm qa aa6 hA6 hγ6 hγ61 huc6 econ
  obtain ⟨_, _, _, _, _, hagg, _⟩ := hacc
  exact ⟨hstat.1, hstat.2.1, hstat.2.2.1, hstat.2.2.2.1, hstat.2.2.2.2,
    hagg⟩

/-- **Clearing is maximal solvent investment.** Any investment plan
above clearing funds satisfies no funding identity, and capex taking
dated outflows above opening cash plus inflows makes the Stage 1149
budget insolvent at the next date. -/
theorem insolvency_boundary (f : FundingClearing)
    (g c : ℝ) (hgt : f.savings + f.retained < g + c)
    (b : ComputeFirmBudgetPath.Budget) (t : ℕ)
    (hcapex : b.cash t + b.receipts t + b.resaleProceeds t
        + b.financeIn t
      < b.inputCost t + b.wages t + b.maintenance t + b.capex t
        + b.distributions t) :
    f.invGoods + f.invComputeCash = f.savings + f.retained ∧
    ¬ FirmComputeInvestmentFunding.Funding f.savings f.retained g c ∧
    ¬ b.Solvent (t + 1) := by
  refine ⟨f.hfund.identity, fun hfund => by
      linarith [hfund.identity, hgt],
    FirmComputeInvestmentFunding.unfunded_capex_insolvent b t hcapex⟩

/-- **NEGATIVE: funding clearing is not capacity.** With funding
clearing in hand, demand above total operator capacity still allows no
feasible dispatch at any price, and joint goods-market clearing at
zero saving and zero retained cash funds no investment. Finance
clearing and physical clearing are separate constraints, both binding
forms exhibited. -/
theorem clearing_not_capacity (f : FundingClearing)
    {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]
    (cap : J → ℝ) (a : J → κ → ℝ) (X : κ → ℝ) (C : ℝ)
    (hcap : ∑ j, cap j < C)
    (A α γ K L w r p cons invG Mh : ℝ) (qq aa : κ → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hp : 0 < p)
    (hjoint : JointGoodsLabourComputeClearing.JointClearing
      A α γ K L C w r p cons invG Mh qq aa) :
    f.invGoods + f.invComputeCash = f.savings + f.retained ∧
    (∀ x : J → ℝ,
      ¬ CostBasedComputeDispatch.FeasibleDispatch cap a X C x) ∧
    ¬ FirmComputeInvestmentFunding.Funding 0 0 invG (p * C) :=
  ⟨f.hfund.identity,
    JointGoodsLabourComputeClearing.price_cannot_clear_physical_shortage
      (κ := κ) (J := J) cap a X C hcap,
    JointGoodsLabourComputeClearing.clearing_without_funding
      (κ := κ) A α γ K L C w r p cons invG Mh qq aa
      hA hK hL hγ hp hjoint⟩

/-- **NEGATIVE: cheap equity is not cheap capacity.** Issuing below the
no-arbitrage price transfers value to subscribers and raises proceeds
bounded by subscriber cash, while the Stage 1147 resource split holds
unchanged: hardware bill plus resource cost equals derived spending at
the same terms. The discount is a transfer between households; the
real resource cost of capacity does not fall. -/
theorem cheap_equity_not_cheap_capacity {ι : Type*} [Fintype ι]
    (e : ComputeEquityIssueClearing.EquityIssue) (p : ℝ)
    (hgi : 0 < e.gi) (hlam : 0 < e.lam) (hlam1 : e.lam ≤ 1)
    (hp : p < NoArbitrageIssue.pstar e.V0 e.gi e.lam)
    {A α β K0 : ℝ} (q θ lam : ℝ) (hq : q ≠ 0)
    (h : JointHouseholdSaving.Households ι K0) (t : ℕ) :
    0 < StrategicIssuance.buyerGain e.V0 e.gi e.lam p ∧
    ComputeEquityIssueClearing.proceeds e ≤ e.cash ∧
    q * ComputeCapitalTransition.inv A α β K0 θ lam q h t
        + ComputeCapitalTransition.resourceCost A α β K0 θ lam h t
      = ComputationalOwnershipEquilibrium.M A α β K0 θ h t := by
  have htransfer := (ComputeEquityIssueClearing.off_price_transfer_signed
    e p hgi hlam hlam1).1 hp
  refine ⟨htransfer,
    ComputeEquityIssueClearing.proceeds_le_cash e hgi hlam, ?_⟩
  exact ComputeCapitalTransition.spending_split
    (ι := ι) (A := A) (α := α) (β := β) (K0 := K0) (q := q) hq θ lam
    h t

end ComputeInvestmentFundingClearing

#print axioms ComputeInvestmentFundingClearing.FundingClearing
#print axioms ComputeInvestmentFundingClearing.funding_split_of_supplied_funds
#print axioms ComputeInvestmentFundingClearing.multi_issue_template
#print axioms ComputeInvestmentFundingClearing.replacement_funded_at_clearing
#print axioms ComputeInvestmentFundingClearing.frontier_form
#print axioms ComputeInvestmentFundingClearing.distribution_margin
#print axioms ComputeInvestmentFundingClearing.stationary_funding_regression
#print axioms ComputeInvestmentFundingClearing.insolvency_boundary
#print axioms ComputeInvestmentFundingClearing.clearing_not_capacity
#print axioms ComputeInvestmentFundingClearing.cheap_equity_not_cheap_capacity
