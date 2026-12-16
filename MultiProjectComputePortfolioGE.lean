/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousComputeSubscriptions
import ComputeEquityIssueClearing
import ComputeInvestmentFundingClearing
import RiskAdjustedComputeEquityValuation
import ComputeLiquidityCapitalCallEquilibrium
import OptimalComputeRetentionPayout
import ComputeSecondaryOwnershipMarket
import ComputeSupplierOwnerLossPriority
import ComputeEnterpriseResolution
import MultiIssueEquilibrium
import CRRAMultiIssue
import MultiFund
import MultiFundUnique
import IncompleteMarketsComputeGE
import EndogenousReproducingEconomy
import CommonModeComputeFailures
import FirmComputeInvestmentFunding
import ComputeReplacementPolicy
import StrategicIssuance

/-!
# Multi-project compute portfolio equilibrium (Stage 1216)

Wave 7 endogenised the financing of one compute project at a time:
subscriptions clear (Stage 1207), new equity issues clear at a
no-arbitrage price (Stage 1208), investment funding clears against
real resources (Stage 1209), equity is valued risk-adjusted
(Stage 1210), liquidity and capital calls clear (Stage 1211),
retention against payout is optimised (Stage 1212), secondary
ownership trades (Stage 1213), loss priority between suppliers and
owners is stated (Stage 1214), and failed enterprises resolve
(Stage 1215). This stage assembles the wave: many compute projects
compete for the same household saving, issue prices clear jointly,
household portfolios allocate across projects, and the Stage 1173
funding identity holds project by project and in aggregate. The
channel discipline of the wave is the guard theorem at system
level: primary subscriptions and retained cash fund investment;
secondary trades between households net to zero in aggregate
funding, however large their volume.

**Supplied:** the project set, project cash-flow processes, demand
forms, and the institutional rules of Stages 1207–1215 (rationing
rule, call commitment, retention objective, priority order,
resolution trigger). **Derived:** joint clearing prices in the
restricted log and CRRA forms and under stated continuity and
boundary conditions in general, the aggregate funding identity,
signed relative pricing by covariance with aggregate income, the
common-mode diversification floor, the wave acceptance table, and
the worked example.

**Results.**

* `multi_project_clearing_exists`: joint clearing prices exist
  under stated demand continuity and boundary conditions
  (`MultiIssueEquilibrium.multi_issue_exists`), explicitly in the
  log case (`log_exists`), and uniquely in the CRRA case
  (`CRRAMultiIssue.crra_exists_unique`, curvature written `σ` at
  this boundary); the log clearing prices assemble into a
  `MultiProjectGE` whose subscribed funds per project equal price
  times log demand and whose portfolios exhaust saving. Existence
  is restricted-form: supplied demand forms, not general
  equilibrium existence with production.
* `aggregate_funding_identity`: summing the Stage 1173 funding
  identity over projects, aggregate goods plus compute investment
  equals aggregate saving plus aggregate retained cash; aggregate
  subscribed funds equal aggregate sought funds; and inter-project
  secondary trades net to zero, so no positive top-up to aggregate
  compute investment is funded by secondary volume (Stage 1213).
* `relative_prices_risk_adjusted`: each project's Stage 1210 value
  is expected owner cash flow plus its covariance with aggregate
  income; a project covarying negatively with aggregate income is
  worth strictly less than its expected cash flow, and at equal
  expected cash flow the more negatively covarying project has the
  lower value and, subscribed at value, raises less primary cash.
  Capital allocation across projects is risk-priced, signed.
* `diversification_floor`: household portfolio variance across
  projects falls with project count only to the common-mode floor
  `ρ * σ2` (Stage 1202), and at full correlation the share is
  independent of project count; the optimal portfolio allocation
  (`MultiFund.tau_opt`) exhausts the fund total (`sum_tau`),
  interior allocations and clearing returns exist
  (`MultiFund.multi_fund`), and returns are unique under the
  stated smallness condition (`MultiFundUnique.multi_fund_unique`).
* `acceptance_tests_wave7`: the wave's nine legs bundled —
  subscriptions derived and clearing (1207), issue price and
  signed transfer (1208), replacement funded at clearing (1209),
  risk-adjusted value (1210), call clearing criterion (1211),
  retention optimum (1212), secondary conservation (1213),
  waterfall exhaustion (1214), resolution accounting (1215).
* `regressions`: one project recovers the Stage 1209 funding
  clearing object and its identity; the Stage 1186 worked economy
  is recovered with its exact aggregates; zero saving and zero
  retained cash fund zero investment (`no_external_funds`).
* `worked_example_multi_project`: two projects and two households
  continuing the Stage 1186 aggregate lineage (saving plus
  retained equals 6), clearing prices 2 and 3, subscribed funds 3
  per project, replacement funded per project, one discounted
  issue transfer of exactly `3 / 16` to subscribers, and one
  liquidity call of 1 met exactly by two owners, all exact.
* `boundaries_wave7` (NEGATIVE, bundled): subscriptions bounded by
  saving, monopoly issuance bounded by budgets, funding clearing
  is not physical capacity, expected discounting is biased by the
  covariance term, calls are bounded by liquid wealth and fail
  together in common states, full payout liquidates replacement,
  secondary volume funds nothing, senior fixed claims reintroduce
  default, resolution shifts loss and never deletes it,
  diversification is floored by common mode, and state prices are
  not unique under incomplete markets. No complete
  endogenous-finance claim is made.

**Built on.** Stages 1207–1215 as above; Stage 1173
(`Funding`, `funding_identity`, `no_external_funds`); Stage 1186
(`worked_example_wave4`, the reproducing economy whose aggregates
the worked example continues); Stage 1202
(`redundancy_bounded_by_correlation`,
`more_operators_not_more_safety`); Stage 1200
(`price_indeterminacy_real`); `MultiIssueEquilibrium`
(`MultiJoint`, `multi_issue_exists`, `log_exists`, `logDemand`);
`CRRAMultiIssue` (`crra_exists_unique`); `MultiFund` (`tau`,
`tot`, `U`, `tau_opt`, `sum_tau`, `multi_fund`); `MultiFundUnique`
(`multi_fund_unique`); Stage 1150 (`required` replacement).

**Status: PARTIAL.** Restricted-form multi-project clearing given
supplied demand forms, cash-flow processes, state prices and the
rules of Stages 1207–1215. Retained opens, not closed here:
ESC evidence and recognition endogeneity (Wave 8, Stages
1217–1226); governance of issuance and retention rules across
dates (Wave 9); general equilibrium existence with production
(Wave 10, Stage 1244); the system viability, recovery and
resilience legs of Stages 1204–1206, which have landed as their
own modules and are not restated here. Fixed and senior claims
appear only as boundary comparisons showing what reintroducing
them does; no debt instrument and no interest payment is
introduced as a financing leg anywhere in the wave.

**Not claimed.** Any number about a real economy; uniqueness of
the ownership split across households; that clearing prices
create saving, funding, or physical capacity.
-/

namespace MultiProjectComputePortfolioGE

open Finset

variable {ι J S : Type*} [Fintype ι] [Fintype J] [Fintype S]

/-- A multi-project compute portfolio equilibrium candidate: an
issue or secondary price per project, household portfolio
allocations of saving across projects, primary subscribed funds
per project (Stage 1207), household saving, retained cash per
project (Stage 1212), funds sought per project, and the goods and
compute investment legs of Stage 1173 per project. Data only;
clearing is the separate predicate `Clears`. -/
structure MultiProjectGE (ι J : Type*) [Fintype ι] [Fintype J] where
  price : J → ℝ
  alloc : ι → J → ℝ
  subscribed : J → ℝ
  saving : ι → ℝ
  retained : J → ℝ
  sought : J → ℝ
  invGoods : J → ℝ
  invComputeCash : J → ℝ

/-- Joint clearing: subscribed funds meet funds sought at every
project; household portfolios exhaust saving; subscribed funds at
each project are allocated household saving plus that project's
retained cash, the two primary channels kept separate; and the
Stage 1173 funding identity holds project by project. Secondary
trades do not appear: they move cash between households and fund
nothing (Stage 1213). -/
def Clears (e : MultiProjectGE ι J) : Prop :=
  (∀ j, e.subscribed j = e.sought j) ∧
  (∀ i, ∑ j, e.alloc i j = e.saving i) ∧
  (∀ j, e.subscribed j = (∑ i, e.alloc i j) + e.retained j) ∧
  ∀ j, FirmComputeInvestmentFunding.Funding (∑ i, e.alloc i j)
    (e.retained j) (e.invGoods j) (e.invComputeCash j)

/-- **Joint multi-project clearing exists, restricted form.**
Under stated demand continuity and boundary conditions joint
clearing prices exist (`multi_issue_exists`); in the log case
they exist explicitly (`log_exists`) and assemble into a clearing
`MultiProjectGE` with subscribed funds equal to price times log
demand; in the CRRA case the clearing price vector is unique
(`crra_exists_unique`, curvature `σ`). Supplied demand forms
throughout: this is not general equilibrium existence. -/
theorem multi_project_clearing_exists [Nonempty ι]
    (θ K A : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (hA : ∀ j, 0 < A j)
    (lo hi : J → ℝ) (hlo0 : ∀ j, 0 < lo j) (hlh : lo ≤ hi) (W : ℝ)
    (D : (J → ℝ) → J → ℝ)
    (hD : ∀ j, ContinuousOn (fun q => D q j) (Set.Icc lo hi))
    (hbudget : ∀ q ∈ Set.Icc lo hi, ∀ j, q j * D q j ≤ W)
    (hlow : ∀ q ∈ Set.Icc lo hi, ∀ j, q j = lo j →
      JointProduction.supplyAt (θ j) (K j) (lo j) ≤ D q j)
    (hhigh : ∀ j, W ≤ hi j * JointProduction.supplyAt (θ j) (K j)
      (hi j))
    (w β σ : ι → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (hβ : ∀ i j, 0 < β i j) (hσ : ∀ i j, 0 < σ i j) :
    (∃ q ∈ Set.Icc lo hi,
      MultiIssueEquilibrium.MultiJoint θ K D q) ∧
    (∃ q, MultiIssueEquilibrium.MultiJoint θ K
      (MultiIssueEquilibrium.logDemand A) q) ∧
    (∃! q, MultiIssueEquilibrium.MultiJoint θ K
      (BeyondLogUniqueness.sepDemand
        fun j x => ∑ i, BeyondLogUniqueness.crraSave (w i j)
          (β i j) (σ i j) x) q) ∧
    ∃ e : MultiProjectGE ι J, Clears e ∧ (∀ j, 0 < e.price j) ∧
      ∀ j, e.subscribed j
        = e.price j * MultiIssueEquilibrium.logDemand A e.price j := by
  obtain ⟨q, hq⟩ := MultiIssueEquilibrium.log_exists (J := J) θ K A
    hθ hK hA
  obtain ⟨i0⟩ := ‹Nonempty ι›
  classical
  refine ⟨MultiIssueEquilibrium.multi_issue_exists (J := J) θ K hθ
      hK lo hi hlo0 hlh W D hD hbudget hlow hhigh,
    ⟨q, hq⟩,
    CRRAMultiIssue.crra_exists_unique (J := J) (I := ι) θ K hθ hK
      w β σ hw hβ hσ,
    ⟨q, fun i j => if i = i0 then A j else 0, A,
      fun i => ∑ j, (if i = i0 then A j else 0), fun _ => 0, A,
      fun _ => 0, A⟩, ⟨fun j => rfl, fun i => rfl, fun j => ?_,
      fun j => ?_⟩, hq.price_pos, fun j => ?_⟩
  · show A j = (∑ i, (if i = i0 then A j else 0)) + 0
    simp
  · have hsum : (∑ i, (if i = i0 then A j else 0)) = A j := by
      simp
    show FirmComputeInvestmentFunding.Funding
      (∑ i, (if i = i0 then A j else 0)) 0 0 (A j)
    exact ⟨by rw [hsum]; ring, by rw [hsum]; exact (hA j).le,
      le_refl 0⟩
  · show A j = q j * MultiIssueEquilibrium.logDemand A q j
    unfold MultiIssueEquilibrium.logDemand
    rw [mul_div_cancel₀ _ (hq.price_pos j).ne']

/-- **Aggregate funding identity.** Summing Stage 1173 over
projects: aggregate goods plus compute investment equals
aggregate saving plus aggregate retained cash, aggregate
subscribed funds equal aggregate sought funds, and secondary
trades between households net to zero in aggregate funding — no
positive top-up to aggregate compute investment is funded by
secondary volume, however large (Stage 1213). Primary and
retained channels only; the channels are never summed without
their identities. -/
theorem aggregate_funding_identity (e : MultiProjectGE ι J)
    (hclear : Clears e)
    (hsav : ∀ i, 0 ≤ e.saving i) (hret : ∀ j, 0 ≤ e.retained j)
    (m : ComputeSecondaryOwnershipMarket.SecondaryMarket ι)
    (htrade : ∑ i, m.trade i = 0) :
    (∑ j, (e.invGoods j + e.invComputeCash j))
        = (∑ i, e.saving i) + ∑ j, e.retained j ∧
      (∑ j, e.subscribed j) = ∑ j, e.sought j ∧
      (∑ i, m.price * m.trade i) = 0 ∧
      ∀ Δ : ℝ, 0 < Δ →
        ¬ FirmComputeInvestmentFunding.Funding (∑ i, e.saving i)
          (∑ j, e.retained j) (∑ j, e.invGoods j)
          ((∑ j, e.invComputeCash j) + Δ) := by
  obtain ⟨hsub, halloc, -, hfund⟩ := hclear
  have hagg : (∑ j, (e.invGoods j + e.invComputeCash j))
      = (∑ i, e.saving i) + ∑ j, e.retained j := by
    calc (∑ j, (e.invGoods j + e.invComputeCash j))
        = ∑ j, ((∑ i, e.alloc i j) + e.retained j) :=
          Finset.sum_congr rfl fun j _ => (hfund j).identity
      _ = (∑ j, ∑ i, e.alloc i j) + ∑ j, e.retained j :=
          Finset.sum_add_distrib
      _ = (∑ i, ∑ j, e.alloc i j) + ∑ j, e.retained j := by
          rw [Finset.sum_comm]
      _ = (∑ i, e.saving i) + ∑ j, e.retained j := by
          rw [show (∑ i, ∑ j, e.alloc i j) = ∑ i, e.saving i from
            Finset.sum_congr rfl fun i _ => halloc i]
  have hfundagg : FirmComputeInvestmentFunding.Funding
      (∑ i, e.saving i) (∑ j, e.retained j) (∑ j, e.invGoods j)
      (∑ j, e.invComputeCash j) :=
    ⟨by rw [← Finset.sum_add_distrib]; exact hagg,
      Finset.sum_nonneg fun i _ => hsav i,
      Finset.sum_nonneg fun j _ => hret j⟩
  have hsec := ComputeSecondaryOwnershipMarket.secondary_creates_no_funding (ι := ι) m htrade hfundagg
  exact ⟨hagg, Finset.sum_congr rfl fun j _ => hsub j, hsec.1,
    hsec.2.2.1⟩

/-- **Relative prices are risk-adjusted, signed.** Each project's
Stage 1210 value is expected owner cash flow plus the covariance
of that cash flow with aggregate income, and the covariance leg
is stock times the price covariance. At equal expected cash flow
the project covarying more negatively with aggregate income has
strictly lower value and, subscribed at value, raises strictly
less primary cash. Capital allocation across projects is
risk-priced; the discount is a signed transfer term, not a
funding source. -/
theorem relative_prices_risk_adjusted (μ g : S → ℝ)
    (hμ : MarkovStationary.Law μ) (hg : ∑ s, μ s * g s = 1)
    (p : J → S → ℝ) (qq δh c B : J → ℝ)
    (e : MultiProjectGE ι J)
    (hsub : ∀ j, e.subscribed j
      = RiskAdjustedComputeEquityValuation.equityValue
          (fun s => μ s * g s)
          (RiskAdjustedComputeEquityValuation.ownerClaim (p j)
            (qq j) (δh j) (c j) (B j)))
    (j₁ j₂ : J)
    (hexp : (∑ s, μ s
        * RiskAdjustedComputeEquityValuation.ownerClaim (p j₁)
            (qq j₁) (δh j₁) (c j₁) (B j₁) s)
      = ∑ s, μ s
        * RiskAdjustedComputeEquityValuation.ownerClaim (p j₂)
            (qq j₂) (δh j₂) (c j₂) (B j₂) s)
    (hcov : CorrelatedComputeShockLaw.cov μ
        (RiskAdjustedComputeEquityValuation.ownerClaim (p j₁)
          (qq j₁) (δh j₁) (c j₁) (B j₁)) g
      < CorrelatedComputeShockLaw.cov μ
        (RiskAdjustedComputeEquityValuation.ownerClaim (p j₂)
          (qq j₂) (δh j₂) (c j₂) (B j₂)) g) :
    (∀ j, RiskAdjustedComputeEquityValuation.equityValue
          (fun s => μ s * g s)
          (RiskAdjustedComputeEquityValuation.ownerClaim (p j)
            (qq j) (δh j) (c j) (B j))
        = (∑ s, μ s
            * RiskAdjustedComputeEquityValuation.ownerClaim (p j)
                (qq j) (δh j) (c j) (B j) s)
          + CorrelatedComputeShockLaw.cov μ
            (RiskAdjustedComputeEquityValuation.ownerClaim (p j)
              (qq j) (δh j) (c j) (B j)) g ∧
        CorrelatedComputeShockLaw.cov μ
            (RiskAdjustedComputeEquityValuation.ownerClaim (p j)
              (qq j) (δh j) (c j) (B j)) g
          = B j * CorrelatedComputeShockLaw.cov μ (p j) g) ∧
      e.subscribed j₁ < e.subscribed j₂ := by
  have hval := fun j => RiskAdjustedComputeEquityValuation.covariance_discount_signed (S := S) μ g (p j) (qq j) (δh j)
        (c j) (B j) hμ hg
  refine ⟨fun j => ⟨(hval j).1, (hval j).2.1⟩, ?_⟩
  rw [hsub j₁, hsub j₂, (hval j₁).1, (hval j₂).1, hexp]
  linarith [hcov]

/-- **Diversification is floored by common mode; the optimal
portfolio is interior under stated conditions.** Portfolio
variance share across `n` projects is `ρ * σ2 + (1 - ρ) * σ2 / n`,
never below the common-mode floor `ρ * σ2`, and at full
correlation independent of project count (Stage 1202): more
projects is not more safety against the common component. The
optimal allocation across projects (`MultiFund.tau_opt`) sums to
the fund total (`sum_tau`); clearing returns with strictly
positive interior allocations exist (`MultiFund.multi_fund`) and
are unique under the stated smallness condition
(`MultiFundUnique.multi_fund_unique`). Interiority here is the
stated return condition, not a correlation threshold. -/
theorem diversification_floor [DecidableEq J] [Nonempty ι]
    {S' : Type*} [Fintype S']
    {n : ℕ} (hn : 0 < n) {σ2 ρ : ℝ} (hσ : 0 ≤ σ2) (hρ : ρ ≤ 1)
    {δ y : ι → J → ℝ} {w : ι → ℝ}
    (hδ : ∀ i j, 0 < δ i j) (hy : ∀ i j, 0 < y i j)
    (hw : ∀ i, 0 < w i)
    (hint : ∀ i j, (1 + ∑ g, δ i g) * y i j < δ i j * w i)
    {nn : J → ℝ} (hnn : ∀ j, 0 ≤ nn j)
    (hsmall : ∀ j, nn j * MultiFundUnique.L δ y j
      < MultiFund.m δ y w j ^ 2)
    (R : J → ℝ) (hR : ∀ j, 1 ≤ R j)
    (τ : J → ℝ) (hτ0 : ∀ j, 0 ≤ τ j)
    (i0 : ι) (hτw : ∑ j, τ j < w i0) :
    (ρ * σ2 ≤ CorrelatedPool.share n σ2 ρ ∧
      CorrelatedPool.share n σ2 ρ
        = ρ * σ2 + (1 - ρ) * σ2 / n ∧
      ∀ m : ℕ, 0 < m →
        CorrelatedPool.share n σ2 1
          = CorrelatedPool.share m σ2 1) ∧
    (MultiFund.U (δ i0) (y i0) (w i0) R τ
        ≤ MultiFund.U (δ i0) (y i0) (w i0) R
          (MultiFund.tau (δ i0) (y i0) (w i0) R) ∧
      (∑ j, MultiFund.tau (δ i0) (y i0) (w i0) R j)
        = MultiFund.tot (δ i0) (y i0) (w i0) R) ∧
    ((∀ j, 0 < MultiFund.m δ y w j) ∧
      ∃ R' : J → ℝ, (∀ j, 1 ≤ R' j ∧ R' j ≤ 1 + nn j
          / MultiFund.m δ y w j) ∧
        (∀ j, (R' j - 1) * MultiFund.Sf δ y w R' j = nn j) ∧
        (∀ j, R' j * MultiFund.Sf δ y w R' j
          = MultiFund.Sf δ y w R' j + nn j) ∧
        (∀ i j, 0 < MultiFund.tau (δ i) (y i) (w i) R' j) ∧
        ∀ i τ', (∀ j, 0 ≤ τ' j) → ∑ j, τ' j < w i →
          MultiFund.U (δ i) (y i) (w i) R' τ'
            ≤ MultiFund.U (δ i) (y i) (w i) R'
              (MultiFund.tau (δ i) (y i) (w i) R')) ∧
    ∃ R' : J → ℝ, ((∀ j, 1 ≤ R' j) ∧
        (∀ j, (R' j - 1) * MultiFund.Sf δ y w R' j = nn j) ∧
        ∀ i τ', (∀ j, 0 ≤ τ' j) → ∑ j, τ' j < w i →
          MultiFund.U (δ i) (y i) (w i) R' τ'
            ≤ MultiFund.U (δ i) (y i) (w i) R'
              (MultiFund.tau (δ i) (y i) (w i) R')) ∧
      ∀ R'' : J → ℝ, (∀ j, 1 ≤ R'' j) →
        (∀ j, (R'' j - 1) * MultiFund.Sf δ y w R'' j = nn j) →
        R'' = R' := by
  have hfloor := CommonModeComputeFailures.redundancy_bounded_by_correlation (S := S') (J := J) hn hσ hρ
  have hfull := (CommonModeComputeFailures.more_operators_not_more_safety (S := S') (J := J)
    (cap := fun _ => 0) (g := fun _ => 0)).1
  refine ⟨⟨hfloor.1, hfloor.2.1, fun m hm => hfull n m hn hm σ2⟩,
    ⟨MultiFund.tau_opt (F := J) (δ := δ i0) (y := y i0)
        (w := w i0) (R := R) (τ := τ)
        (fun j => hδ i0 j) (fun j => hy i0 j) (hw i0) hR hτ0 hτw,
      MultiFund.sum_tau (F := J) (δ := δ i0) (y := y i0)
        (fun j => hδ i0 j) (w i0) R⟩,
    MultiFund.multi_fund (F := J) (H := ι) (δ := δ) (y := y)
      (w := w) (n := nn) hδ hy hw hint hnn,
    MultiFundUnique.multi_fund_unique (F := J) (H := ι) (δ := δ)
      (y := y) (w := w) (n := nn) hδ hy hw hint hnn hsmall⟩

/-- **Wave 7 acceptance table.** The nine legs of the wave,
bundled as quantified statements at their landed forms:
subscriptions clearing (1207), issue clearing at the
no-arbitrage price (1208), replacement funded at clearing
(1209), risk-adjusted value (1210), capital-call clearing
criterion (1211), retention optimum (1212), secondary
conservation and no funding (1213), waterfall exhaustion (1214),
resolution accounting (1215). Each leg is the cited stage's
theorem, not a restatement with weaker hypotheses. -/
theorem acceptance_tests_wave7 :
    (∀ (m : EndogenousComputeSubscriptions.SubscriptionMarket ι),
      0 < ∑ i, m.saving i →
      ((∃ b, 0 ≤ b ∧ b ≤ 1 ∧
          EndogenousComputeSubscriptions.Clears
            ⟨m.saving, fun _ => b, m.retained, m.sought⟩)
        ↔ m.retained ≤ m.sought
          ∧ m.sought ≤ m.retained + ∑ i, m.saving i) ∧
      (∀ b₁ b₂,
        EndogenousComputeSubscriptions.Clears
            ⟨m.saving, fun _ => b₁, m.retained, m.sought⟩ →
        EndogenousComputeSubscriptions.Clears
            ⟨m.saving, fun _ => b₂, m.retained, m.sought⟩ →
        b₁ = b₂) ∧
      ∀ (b D : ℝ), b < 1 → b * (b * D / (1 - b) + D) = b * D / (1 - b)
        ∧ ∀ (Q : ℝ), b * (Q + D) = Q → Q = b * D / (1 - b)) ∧
    (∀ (e : ComputeEquityIssueClearing.EquityIssue),
      0 < e.gi → 0 < e.lam → e.lam ≤ 1 →
      e.lam * e.gi * NoArbitrageIssue.pstar e.V0 e.gi e.lam
          ≤ e.cash →
      ComputeEquityIssueClearing.issuePrice e
          = NoArbitrageIssue.pstar e.V0 e.gi e.lam ∧
        NoArbitrageIssue.unitValue e.V0 e.gi e.lam
            (ComputeEquityIssueClearing.issuePrice e)
          = ComputeEquityIssueClearing.issuePrice e ∧
        StrategicIssuance.buyerGain e.V0 e.gi e.lam
            (ComputeEquityIssueClearing.issuePrice e) = 0 ∧
        (e.lam = 1 → ComputeEquityIssueClearing.issuePrice e = e.V0
          ∧ NoArbitrageIssue.pstar e.V0 e.gi 1 = e.V0)) ∧
    (∀ (f : ComputeInvestmentFundingClearing.FundingClearing)
      (Kc I δw δr δo : ℕ → ℝ) (q : ℝ) (t : ℕ),
      f.invComputeCash = q * I t →
      (∀ s, Kc (s + 1)
        = (1 - (δw s + δr s + δo s)) * Kc s + I s) →
      (FirmComputeInvestmentFunding.Fundable f.savings f.retained
          f.invGoods
          (q * ComputeReplacementPolicy.required Kc δw δr δo t)
        ↔ q * ComputeReplacementPolicy.required Kc δw δr δo t
          ≤ f.savings + f.retained - f.invGoods) ∧
      q * ComputeReplacementPolicy.required Kc δw δr δo t
          - (f.savings + f.retained - f.invGoods)
        = q * ComputeReplacementPolicy.shortfall Kc I δw δr δo t ∧
      (Kc (t + 1) = Kc t
        ↔ I t = ComputeReplacementPolicy.required Kc δw δr δo t)
        ∧
      (Kc (t + 1) < Kc t
        ↔ 0 < ComputeReplacementPolicy.shortfall Kc I δw δr δo t))
      ∧
    (∀ (ψ p : S → ℝ) (q δh c B : ℝ) (α : ι → ℝ),
      ∑ i, α i = 1 → ∀ D' : S → ℝ, (∀ s, D' s ≤ B) →
      RiskAdjustedComputeEquityValuation.equityValue ψ
          (RiskAdjustedComputeEquityValuation.ownerClaim p q δh c B)
        = ∑ s, ψ s * ComputeClaims.cashFlow (p s) q δh c B ∧
      (∑ i, α i * RiskAdjustedComputeEquityValuation.equityValue ψ
          (RiskAdjustedComputeEquityValuation.ownerClaim p q δh c B))
        = RiskAdjustedComputeEquityValuation.equityValue ψ
          (RiskAdjustedComputeEquityValuation.ownerClaim p q δh c B)
          ∧
      RiskAdjustedComputeEquityValuation.equityValue ψ
          (fun s => p s * min B (D' s) - q * δh * B - c)
        = RiskAdjustedComputeEquityValuation.equityValue ψ
            (RiskAdjustedComputeEquityValuation.ownerClaim p q δh c B)
          - RiskAdjustedComputeEquityValuation.equityValue ψ
            (fun s => p s * (B - D' s))) ∧
    (∀ (c : ComputeLiquidityCapitalCallEquilibrium.CapitalCall ι),
      ∑ i, c.share i = 1 →
      (∀ i, c.paid i = min (c.share i * c.need) (c.liquid i)) →
      (ComputeLiquidityCapitalCallEquilibrium.CallClears c
          ↔ ∀ i, c.share i * c.need ≤ c.liquid i) ∧
        c.need - ∑ i, c.paid i
          = ∑ i, max (c.share i * c.need - c.liquid i) 0 ∧
        ∀ i, c.liquid i = 0 → c.paid i ≤ 0) ∧
    (∀ {κ I T : ℝ}, 0 < κ → κ < 1 → 0 < I → 0 < T → T * κ ≤ I →
      ∃ pol : OptimalComputeRetentionPayout.RetentionPolicy,
        OptimalComputeRetentionPayout.payoutShare pol
          = SustainablePayout.best κ I T ∧
        T ≤ SustainablePayout.fund κ I
          (OptimalComputeRetentionPayout.payoutShare pol) ∧
        (∀ pol' : OptimalComputeRetentionPayout.RetentionPolicy,
          T ≤ SustainablePayout.fund κ I
              (OptimalComputeRetentionPayout.payoutShare pol') →
          pol.r ≤ pol'.r ∧
          SustainablePayout.pay κ I
              (OptimalComputeRetentionPayout.payoutShare pol')
            ≤ SustainablePayout.pay κ I
              (OptimalComputeRetentionPayout.payoutShare pol)) ∧
        (∀ pol' : OptimalComputeRetentionPayout.RetentionPolicy,
          T ≤ SustainablePayout.fund κ I
              (OptimalComputeRetentionPayout.payoutShare pol') →
          SustainablePayout.pay κ I
              (OptimalComputeRetentionPayout.payoutShare pol')
            = SustainablePayout.pay κ I
              (OptimalComputeRetentionPayout.payoutShare pol) →
          pol'.r = pol.r) ∧
        (∀ r : ℝ, 0 ≤ r → r < pol.r → r ≤ 1 →
          SustainablePayout.fund κ I (1 - r) < T) ∧
        ∀ (A α γ δ K L C δc p q F : ℝ), 0 < F →
          ((∃ x, 0 < x ∧ x < F ∧ ∀ y, 0 ≤ y → y ≤ F →
              HouseholdPortfolioComputeEquilibrium.portfolioValue
                  (PartialDepreciationHouseholdSaving.grossReturn
                    A α γ δ K L C)
                  (HouseholdPortfolioComputeEquilibrium.computeReturn
                    δc p q) F y
                ≤ HouseholdPortfolioComputeEquilibrium.portfolioValue
                  (PartialDepreciationHouseholdSaving.grossReturn
                    A α γ δ K L C)
                  (HouseholdPortfolioComputeEquilibrium.computeReturn
                    δc p q) F x)
            ↔ PartialDepreciationHouseholdSaving.grossReturn
                A α γ δ K L C
              = HouseholdPortfolioComputeEquilibrium.computeReturn
                δc p q)) ∧
    (∀ (m : ComputeSecondaryOwnershipMarket.SecondaryMarket ι),
      ∑ i, m.trade i = 0 →
      ∀ {savings retained invGoods invComputeCash : ℝ},
      FirmComputeInvestmentFunding.Funding savings retained
          invGoods invComputeCash →
      (∑ i, m.price * m.trade i) = 0 ∧
        invGoods + invComputeCash = savings + retained ∧
        (∀ Δ : ℝ, 0 < Δ →
          ¬ FirmComputeInvestmentFunding.Funding savings retained
            invGoods (invComputeCash + Δ)) ∧
        ∀ t p : ℝ,
          ∃ m' : ComputeSecondaryOwnershipMarket.SecondaryMarket
              (Fin 2),
            ComputeSecondaryOwnershipMarket.grossVolume m'
                = 2 * |t| ∧
              m'.price = p ∧
              (∑ i, m'.price * m'.trade i) = 0) ∧
    (∀ (w : ComputeSupplierOwnerLossPriority.Waterfall),
      0 ≤ w.receipts → 0 ≤ w.supplierDue →
      0 ≤ w.replacementDue → 0 ≤ w.ownerDue →
      ComputeSupplierOwnerLossPriority.paySupplier w
          + ComputeSupplierOwnerLossPriority.payReplacement w
          + ComputeSupplierOwnerLossPriority.payOwner w
        = min w.receipts
            (w.supplierDue + w.replacementDue + w.ownerDue) ∧
      (w.supplierDue
            - ComputeSupplierOwnerLossPriority.paySupplier w)
          + (w.replacementDue
            - ComputeSupplierOwnerLossPriority.payReplacement w)
          + (w.ownerDue
            - ComputeSupplierOwnerLossPriority.payOwner w)
        = max (w.supplierDue + w.replacementDue + w.ownerDue
            - w.receipts) 0 ∧
      ∀ {S' : Type*} [Fintype S'] (R : S' → ℝ),
        ComputeLossIncidence.Exhausts
          (fun s => max (w.supplierDue + w.replacementDue
            + w.ownerDue - R s) 0)
          (ComputeSupplierOwnerLossPriority.shortfallLeg w R)) ∧
    ∀ (assets dues : ℝ) (L B out N : Unit → ℝ) (R : ℝ)
      (hR : 0 ≤ R) (w : ComputeSupplierOwnerLossPriority.Waterfall),
      0 ≤ w.receipts → 0 ≤ w.supplierDue →
      0 ≤ w.replacementDue → 0 ≤ w.ownerDue →
      CycleResolution.limitedLoss L B out N R hR ()
          ≤ N () * out () ∧
        CycleResolution.limitedLoss L B out N R hR ()
            + CycleResolution.writeOff L B out N R hR ()
          = CycleWaterfall.ownerLoss L B R hR () ∧
        (CycleResolution.writeOff L B out N R hR () = 0 ↔
          CycleWaterfall.ownerLoss L B R hR ()
            ≤ N () * out ()) ∧
        assets + max (dues - assets) 0
          = dues + max (assets - dues) 0 ∧
        (w.supplierDue
              - ComputeSupplierOwnerLossPriority.paySupplier w)
            + (w.replacementDue
              - ComputeSupplierOwnerLossPriority.payReplacement w)
            + (w.ownerDue
              - ComputeSupplierOwnerLossPriority.payOwner w)
          = max (w.supplierDue + w.replacementDue + w.ownerDue
              - w.receipts) 0 := by
  refine ⟨fun m hagg =>
      EndogenousComputeSubscriptions.subscription_clearing_exists
        (ι := ι) m hagg,
    fun e hgi hlam hlam1 hcash =>
      ComputeEquityIssueClearing.issue_clears_at_pstar e hgi hlam
        hlam1 hcash,
    fun f Kc I δw δr δo q t hcompute hpath =>
      ComputeInvestmentFundingClearing.replacement_funded_at_clearing
        f Kc I δw δr δo q t hcompute hpath,
    fun ψ p q δh c B α hα D' hD =>
      RiskAdjustedComputeEquityValuation.value_state_price
        (S := S) (H := ι) ψ p q δh c B α hα D' hD,
    fun c hshare hpaid =>
      ComputeLiquidityCapitalCallEquilibrium.call_clears_iff_liquid
        (ι := ι) c hshare hpaid,
    fun {_ _ _} hκ0 hκ1 hI hT hTI =>
      OptimalComputeRetentionPayout.optimal_retention_exists
        hκ0 hκ1 hI hT hTI,
    fun m htrade {_ _ _ _} hfund =>
      ComputeSecondaryOwnershipMarket.secondary_creates_no_funding
        (ι := ι) m htrade hfund,
    fun w hr hs hp ho =>
      ComputeSupplierOwnerLossPriority.waterfall_exhausts w hr hs
        hp ho,
    fun assets dues L B out N R hR w hr hs hp ho =>
      ComputeEnterpriseResolution.limited_liability_accounting
        assets dues L B out N R hR w hr hs hp ho⟩

/-- **Regressions.** One project recovers the Stage 1209 funding
clearing object with its identity and the single-project
aggregate identity. The Stage 1186 reproducing economy is
recovered at its worked aggregates: goods capital 8, compute
services 4, compute capital 4, consumption 8, saving plus
retained 6. Zero saving and zero retained cash fund exactly zero
investment in both legs (`no_external_funds`): the multi-project
assembly creates no funds at any project count. -/
theorem regressions :
    (∀ e : MultiProjectGE ι (Fin 1), Clears e →
      ∃ f : ComputeInvestmentFundingClearing.FundingClearing,
        f.invGoods = e.invGoods 0 ∧
        f.invComputeCash = e.invComputeCash 0 ∧
        f.savings = ∑ i, e.alloc i 0 ∧
        f.retained = e.retained 0 ∧
        e.invGoods 0 + e.invComputeCash 0
          = (∑ i, e.saving i) + e.retained 0) ∧
    (∃ econ : EndogenousReproducingEconomy.ReproducingEconomy
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1 2
        (1 / 4) (fun _ => 1) (fun _ => 1)
        (fun b : Bool => if b then 5 / 6 else 1 / 2)
        (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 0)
        (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1),
      econ.eq.K = 8 ∧ econ.eq.C = 4 ∧ econ.eq.Kc = 4 ∧
        econ.eq.cons = 8 ∧ econ.eq.savings + econ.eq.retained = 6)
      ∧
    ∀ invGoods invComputeCash : ℝ,
      FirmComputeInvestmentFunding.Funding 0 0 invGoods
          invComputeCash →
        0 ≤ invGoods → 0 ≤ invComputeCash →
        invGoods = 0 ∧ invComputeCash = 0 := by
  refine ⟨fun e hclear => ?_,
    by
      obtain ⟨econ, hK, hC, hKc, hcons, hsav, -, -, -, -⟩ :=
        EndogenousReproducingEconomy.worked_example_wave4.2.2.2.2.2.2
      exact ⟨econ, hK, hC, hKc, hcons, hsav⟩,
    fun invGoods invComputeCash hfund hgoods hcompute =>
      (FirmComputeInvestmentFunding.no_external_funds
        (savings := 0) (retained := 0) (invGoods := invGoods)
        (invComputeCash := invComputeCash) hfund hgoods
        hcompute).2 rfl rfl⟩
  obtain ⟨-, halloc, -, hfund⟩ := hclear
  refine ⟨⟨e.invGoods 0, e.invComputeCash 0, ∑ i, e.alloc i 0,
    e.retained 0, hfund 0⟩, rfl, rfl, rfl, rfl, ?_⟩
  rw [(hfund 0).identity]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    have hi := halloc i
    rwa [Fin.sum_univ_one] at hi

/-- **Worked example: two projects, two households.** Aggregate
saving plus retained is 6, the Stage 1186 worked aggregate.
Clearing prices are 2 and 3; each household allocates 1 to each
project out of saving 2; retained cash is 1 per project;
subscribed and sought funds are 3 per project; goods investment
1 and compute investment 2 per project satisfy Stage 1173, and
compute investment exactly funds replacement of a stock of 4 at
outflow rate `1 / 2`. A discounted issue at price `3 / 2` against
value 3 transfers exactly `3 / 16` to subscribers. A liquidity
call of 1 on two owners with equal shares is met exactly.
Everything is exact rational arithmetic. -/
theorem worked_example_multi_project :
    ∃ e : MultiProjectGE (Fin 2) (Fin 2), Clears e ∧
      e.price 0 = 2 ∧ e.price 1 = 3 ∧
      (∀ j, e.subscribed j = 3) ∧
      (∑ j, (e.invGoods j + e.invComputeCash j)) = 6 ∧
      (∑ i, e.saving i) + (∑ j, e.retained j) = 6 ∧
      (∀ j, e.invComputeCash j
        = ComputeReplacementPolicy.required (fun _ => 4)
            (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) 0) ∧
      StrategicIssuance.buyerGain 3 1 (1 / 2) (3 / 2) = 3 / 16 ∧
      0 < StrategicIssuance.buyerGain 3 1 (1 / 2) (3 / 2) ∧
      ∃ c : ComputeLiquidityCapitalCallEquilibrium.CapitalCall
          (Fin 2),
        ComputeLiquidityCapitalCallEquilibrium.CallClears c ∧
          c.need = 1 ∧ ∀ i, c.paid i = 1 / 2 := by
  refine ⟨⟨![2, 3], fun _ _ => 1, fun _ => 3, fun _ => 2,
      fun _ => 1, fun _ => 3, fun _ => 1, fun _ => 2⟩,
    ⟨fun j => rfl, fun i => by norm_num [Finset.sum_const, Fintype.card_fin],
      fun j => by norm_num [Finset.sum_const, Fintype.card_fin],
      fun j => ⟨by norm_num [Finset.sum_const, Fintype.card_fin],
        by norm_num [Finset.sum_const, Fintype.card_fin], zero_le_one⟩⟩,
    by norm_num, by norm_num, fun j => rfl,
    by norm_num [Finset.sum_const, Fintype.card_fin],
    by norm_num [Finset.sum_const, Fintype.card_fin],
    fun j => by
      unfold ComputeReplacementPolicy.required
      norm_num,
    by
      unfold StrategicIssuance.buyerGain
        NoArbitrageIssue.unitValue
      norm_num,
    by
      unfold StrategicIssuance.buyerGain
        NoArbitrageIssue.unitValue
      norm_num,
    ⟨1, fun _ => 1 / 2, fun _ => 1, fun _ => 1 / 2,
      fun i => by norm_num⟩,
    by
      unfold ComputeLiquidityCapitalCallEquilibrium.CallClears
      norm_num [Finset.sum_const, Fintype.card_fin],
    rfl, fun i => rfl⟩

/-- **Wave 7 boundaries (NEGATIVE, bundled).** What no choice of
the wave's supplied rules can achieve: subscriptions cannot
exceed saving plus retained cash (1207); a monopoly issuer has
no optimal price and extraction is bounded by subscriber budgets
(1208); funding clearing does not create physical capacity
(1209); discounting at expected cash flow overstates value by
exactly the covariance term (1210); capital calls cannot extract
beyond liquid wealth and fail together in the common state
(1211); full payout liquidates replacement in finite time
(1212); secondary volume funds nothing (1213); a senior fixed
claim reintroduces default states that share claims do not have
(1214); resolution shifts loss to write-offs and never deletes
it (1215); diversification is floored by common mode (1202); and
state prices are not unique under incomplete markets (1200).
Retained opens are named in the module header; no complete
endogenous-finance claim is made. -/
theorem boundaries_wave7 [DecidableEq J] :
    (∀ (m : EndogenousComputeSubscriptions.SubscriptionMarket ι),
      (∀ i, 0 ≤ m.saving i) → (∀ i, m.alloc i ≤ 1) →
      ∀ (α : ι → ℝ), ∑ i, α i = 1 →
      EndogenousComputeSubscriptions.subscribed m
          ≤ (∑ i, m.saving i) + m.retained ∧
        ((∑ i, m.saving i) + m.retained < m.sought →
          ¬ EndogenousComputeSubscriptions.Clears m) ∧
        (∀ g c, 0 ≤ g → 0 ≤ c →
          FirmComputeInvestmentFunding.Funding
              (∑ i, m.saving i) m.retained g c →
            g + c ≤ (∑ i, m.saving i) + m.retained) ∧
        (∀ g c, (∑ i, m.saving i) + m.retained < g + c →
          ¬ FirmComputeInvestmentFunding.Funding
              (∑ i, m.saving i) m.retained g c ∧
            (∑ i, α i * ((∑ j, m.saving j) + m.retained))
              = (∑ i, m.saving i) + m.retained ∧
            (∑ i, α i * ((∑ j, m.saving j) + m.retained))
              < g + c)) ∧
    (∀ (e : ComputeEquityIssueClearing.EquityIssue) (b : ι → ℝ),
      0 < e.gi → 0 < e.lam → e.lam ≤ 1 →
      (¬ ∃ p, ∀ q, StrategicIssuance.holderGain e.V0 e.gi e.lam q
          ≤ StrategicIssuance.holderGain e.V0 e.gi e.lam p) ∧
        PricedVote.clearPrice e.gi e.lam b * (e.lam * e.gi)
          = ∑ j, b j ∧
        (0 < -StrategicIssuance.buyerGain e.V0 e.gi e.lam
            (PricedVote.clearPrice e.gi e.lam b) ↔
          e.lam * e.gi * NoArbitrageIssue.pstar e.V0 e.gi e.lam
            < ∑ j, b j)) ∧
    (∀ (f : ComputeInvestmentFundingClearing.FundingClearing)
      {κ J' : Type*} [Fintype κ] [Fintype J'] [DecidableEq J']
      (cap : J' → ℝ) (a : J' → κ → ℝ) (X : κ → ℝ) (C : ℝ),
      ∑ j, cap j < C →
      ∀ (A α γ K L w r p cons invG Mh : ℝ) (qq aa : κ → ℝ),
      0 < A → 0 < K → 0 < L → 0 < γ → 0 < p →
      JointGoodsLabourComputeClearing.JointClearing
          A α γ K L C w r p cons invG Mh qq aa →
      f.invGoods + f.invComputeCash = f.savings + f.retained ∧
        (∀ x : J' → ℝ,
          ¬ CostBasedComputeDispatch.FeasibleDispatch cap a X C x)
          ∧
        ¬ FirmComputeInvestmentFunding.Funding 0 0 invG (p * C))
      ∧
    (∀ (μ g cf : S → ℝ) (β : ℝ), 0 < β →
      MarkovStationary.Law μ → ∑ s, μ s * g s = 1 →
      RiskAdjustedComputeEquityValuation.equityValue
          (fun s => β * (μ s * g s)) cf
        = β * ((∑ s, μ s * cf s)
            + CorrelatedComputeShockLaw.cov μ cf g) ∧
        (CorrelatedComputeShockLaw.cov μ cf g < 0 →
          RiskAdjustedComputeEquityValuation.equityValue
              (fun s => β * (μ s * g s)) cf
            < β * (∑ s, μ s * cf s) ∧
          β * (∑ s, μ s * cf s)
              - RiskAdjustedComputeEquityValuation.equityValue
                (fun s => β * (μ s * g s)) cf
            = -β * CorrelatedComputeShockLaw.cov μ cf g)) ∧
    (∀ (c : ComputeLiquidityCapitalCallEquilibrium.CapitalCall ι),
      ∑ i, c.share i = 1 →
      (∀ p : ι → ℝ, (∀ i, p i ≤ c.liquid i)
          → ∑ i, p i ≤ ∑ i, c.liquid i) ∧
        (∑ i, c.liquid i < c.need → ∀ p : ι → ℝ,
          (∀ i, p i ≤ c.liquid i) → ∑ i, p i ≠ c.need) ∧
        ∑ i, c.paid i ≤ c.need ∧
        ComputeLiquidityCapitalCallEquilibrium.cappedCapacity c
          ≤ ∑ i, c.liquid i) ∧
    (∀ {J' : Type*} [Fintype J'] [DecidableEq J']
      (needS : S → ℝ) (liquidS : ι → S → ℝ) (sstar : S),
      (∀ i s, liquidS i sstar ≤ liquidS i s) →
      ∑ i, liquidS i sstar < needS sstar →
      ∀ {cap : J' → ℝ} {g μ : S → ℝ} {M0 _c0 : ℝ},
      (∀ j, 0 ≤ cap j) → MarkovStationary.Law μ →
      (∀ s, g s ≤ g sstar) → 0 < μ sstar →
      0 < CommonModeComputeFailures.shortCommon cap g
          (fun _ => M0) sstar →
      (∀ p : ι → ℝ, (∀ i, p i ≤ liquidS i sstar)
          → ∑ i, p i < needS sstar) ∧
        (∀ s, ∑ i, liquidS i sstar ≤ ∑ i, liquidS i s) ∧
        (∀ s, CommonModeComputeFailures.shortCommon cap g
            (fun _ => M0) s
          ≤ CommonModeComputeFailures.shortCommon cap g
            (fun _ => M0) sstar) ∧
        0 < StochasticComputeDispatch.shortfallMass μ
          (CommonModeComputeFailures.aggCommon cap g)
          (fun _ => M0)) ∧
    (∀ {P : Type*} {b : RecognisedReceipts.DatedBook P}
      {lines : ComputeFirmBudgetPath.Budget} {c Q : ℝ},
      0 < c → 0 ≤ Q → ∀ k n : ℕ,
      (∀ t, lines.distributions t
        = EscReplacementAndDistribution.operatingSurplus b lines t)
        →
      (∀ t, c ≤ lines.capex t) →
      (∀ t, lines.financeIn t = 0) →
      (∀ t, lines.resaleProceeds t = 0) →
      ∀ {Kc I δw δr δo : ℕ → ℝ},
      (∀ t, Kc (t + 1)
        = (1 - (δw t + δr t + δo t)) * Kc t + I t) →
      ∀ {s : ℝ}, 0 < s →
      (∀ t, s ≤ ComputeReplacementPolicy.required Kc δw δr δo t)
        →
      (∀ t, I t = 0) → ∀ L : ℝ,
      (∀ R : ℝ, R ≠ 0 →
          OptimalComputeRetentionPayout.retentionRate R R = 0) ∧
        (∀ T : ℕ, (EscFinancedProject.escBudget b lines).cash T
            ≤ lines.cash0 - T * c) ∧
        (∃ T : ℕ, ¬ (EscFinancedProject.escBudget b lines).Solvent T)
          ∧
        FormationLedgerCore.bufferNeeded
            (ComputeLifecycleFinance.life k 0 Q n) = n * Q ∧
        ∃ T : ℕ, Kc T ≤ L) ∧
    (∀ (m : ComputeSecondaryOwnershipMarket.SecondaryMarket ι),
      ∑ i, m.trade i = 0 →
      ∀ {savings retained invGoods invComputeCash : ℝ},
      FirmComputeInvestmentFunding.Funding savings retained
          invGoods invComputeCash →
      (∑ i, m.price * m.trade i) = 0 ∧
        invGoods + invComputeCash = savings + retained ∧
        (∀ Δ : ℝ, 0 < Δ →
          ¬ FirmComputeInvestmentFunding.Funding savings retained
            invGoods (invComputeCash + Δ)) ∧
        ∀ t p : ℝ,
          ∃ m' : ComputeSecondaryOwnershipMarket.SecondaryMarket
              (Fin 2),
            ComputeSecondaryOwnershipMarket.grossVolume m'
                = 2 * |t| ∧
              m'.price = p ∧
              (∑ i, m'.price * m'.trade i) = 0) ∧
    (∀ {S' ι' : Type*} [Fintype S'] [Fintype ι'] (D : ℝ)
      (R : S' → ℝ) (s : S'), R s < D →
      ∀ (b : ι' → ℝ), R s < ∑ i, b i →
      ∀ pay : ι' → ℝ, ∑ i, pay i ≤ R s →
      0 < ShockIncidence.shortfall D (R s) ∧
        s ∈ ShockIncidence.defaults D R ∧
        (∃ i, pay i < b i) ∧
        (∀ share : ℝ, share ≤ 1 → 0 ≤ R s →
          ShockIncidence.shortfall (share * R s) (R s) = 0) ∧
        ∀ share : ℝ, 0 < share → (∀ t, 0 < R t) →
          0 < share * R s) ∧
    (∀ {assets dues loss equity : ℝ}, assets < dues →
      equity < loss →
      (∀ _ : ComputeEnterpriseResolution.ResolutionOutcome,
          0 < max (dues - assets) 0) ∧
        (∀ pay : ℝ, pay ≤ assets → pay < dues) ∧
        max (loss - equity) 0 = loss - equity ∧
        min loss equity = equity ∧
        ∃ (inc : Unit → ℝ) (net : Unit → ℝ)
          (a : Unit → Unit → ℝ),
          (∀ i, 0 < inc i) ∧ (∀ i j, 0 ≤ a i j) ∧
            CycleIterate.next inc net a () ≤ 0) ∧
    (∀ {n : ℕ}, 0 < n → ∀ {σ2 ρ : ℝ}, 0 ≤ σ2 → ρ ≤ 1 →
      ρ * σ2 ≤ CorrelatedPool.share n σ2 ρ ∧
        CorrelatedPool.share n σ2 ρ
          = ρ * σ2 + (1 - ρ) * σ2 / n ∧
        CorrelatedPool.share n σ2 ρ - ρ * σ2 ≤ (1 - ρ) * σ2) ∧
    (∀ (d : Fin 1 → StateContingentComputeClaims.Claim (Fin 2))
      (ψ η : Fin 2 → ℝ),
      (∀ j, StateContingentComputeClaims.priceOf η (d j) = 0) →
      ∀ j, StateContingentComputeClaims.priceOf
          (fun s => ψ s + η s) (d j)
        = StateContingentComputeClaims.priceOf ψ (d j)) ∧
      (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0)
        ∉ StateContingentComputeClaims.Span
          (fun _ _ => (1 : ℝ) : Fin 1
            → StateContingentComputeClaims.Claim (Fin 2)) := by
  refine ⟨fun m hsav halloc α hα =>
      EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving (ι := ι) m hsav halloc
        α hα,
    fun e b hgi hlam hlam1 =>
      ComputeEquityIssueClearing.monopoly_issuer_bounded (ι := ι)
        e b hgi hlam hlam1,
    fun f {_ _} [_] [_] [_] cap a X C hcap A α γ K L w r p cons
        invG Mh qq aa hA hK hL hγ hp hjoint =>
      ComputeInvestmentFundingClearing.clearing_not_capacity f cap a
        X C hcap A α γ K L w r p cons invG Mh qq aa hA hK hL hγ hp
        hjoint,
    fun μ g cf β hβ hμ hg =>
      RiskAdjustedComputeEquityValuation.expected_discounting_overstates (S := S) μ g cf β hβ hμ hg,
    fun c hshare =>
      ComputeLiquidityCapitalCallEquilibrium.call_cannot_extract_beyond_liquid (ι := ι) c hshare,
    fun {J'} [_] [_] needS liquidS sstar hliqmin hfail
        {cap g μ M0 c0} hcap hμ hgmax hμs hshort =>
      ComputeLiquidityCapitalCallEquilibrium.calls_fail_together
        (ι := ι) (S := S) (J := J') (cap := cap) (g := g) (μ := μ)
        (M0 := M0) (c0 := c0) needS liquidS sstar hliqmin hfail hcap
        hμ hgmax hμs hshort,
    fun {_ _ _ _ _} hc hQ k n hdist hcapex hfin hresale
        {_ _ _ _ _} hKc {_} hs hreq hI0 L =>
      OptimalComputeRetentionPayout.full_payout_unfunds_replacement hc hQ k n hdist hcapex
        hfin hresale hKc hs hreq hI0 L,
    fun m htrade {_ _ _ _} hfund =>
      ComputeSecondaryOwnershipMarket.secondary_creates_no_funding
        (ι := ι) m htrade hfund,
    fun {_ _} [_] [_] D R s hD b hB pay hfeas =>
      ComputeSupplierOwnerLossPriority.senior_fixed_claim_reintroduces_default D R s hD b hB pay
        hfeas,
    fun {_ _ _ _} hshort hexcess =>
      ComputeEnterpriseResolution.resolution_not_restoration
        hshort hexcess,
    fun {_} hn {_ _} hσ hρ =>
      ⟨(CommonModeComputeFailures.redundancy_bounded_by_correlation
          (S := S) (J := J) hn hσ hρ).1,
        (CommonModeComputeFailures.redundancy_bounded_by_correlation (S := S) (J := J) hn
          hσ hρ).2.1,
        (CommonModeComputeFailures.redundancy_bounded_by_correlation (S := S) (J := J) hn
          hσ hρ).2.2.1⟩,
    IncompleteMarketsComputeGE.price_indeterminacy_real
      (S := Fin 2) (J := Fin 1)⟩

end MultiProjectComputePortfolioGE

#print axioms MultiProjectComputePortfolioGE.MultiProjectGE
#print axioms MultiProjectComputePortfolioGE.Clears
#print axioms MultiProjectComputePortfolioGE.multi_project_clearing_exists
#print axioms MultiProjectComputePortfolioGE.aggregate_funding_identity
#print axioms MultiProjectComputePortfolioGE.relative_prices_risk_adjusted
#print axioms MultiProjectComputePortfolioGE.diversification_floor
#print axioms MultiProjectComputePortfolioGE.acceptance_tests_wave7
#print axioms MultiProjectComputePortfolioGE.regressions
#print axioms MultiProjectComputePortfolioGE.worked_example_multi_project
#print axioms MultiProjectComputePortfolioGE.boundaries_wave7
