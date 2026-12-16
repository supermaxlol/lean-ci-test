/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeMarketClearingMap
import DynamicComputeEquilibriumState
import ComputeFeasibleStateInvariant
import HouseholdBestResponseCorrespondence
import OperatorBestResponseCorrespondence
import ComputeFirmBudgetPath
import FirmComputeInvestmentFunding
import JointGoodsLabourComputeClearing
import DynamicOperatorMarketClearing
import EscFinancedProject
import ComputeClaimsFinanceabilityBridge
import ComputeEscrowReserveWaterfall
import ComputeSystemViability
import MultiProjectComputePortfolioGE
import ComputeSecondaryOwnershipMarket
import ComputeEquityIssueClearing
import RecognisedReceipts
import ComputeAugmentedProduction
import JointComputeFactorChoice
import GoodsComputeResourceConstraint
import FirmOptimalComputeDemand
import PrimaryEscrow
import FrontierResults

/-!
# Compute budget and Walras consistency (Stage 1243)

Stage 1242 assembled the excess-demand correspondence; this stage
prices it. The Walras inequality for the Stage 1242 map is derived
from the dated budget identities — households exhaust budgets
(Stage 1172, through Stage 1240), the firm spends compute's Euler
share (Stage 1169), factor payments exhaust output (Stage 1167),
operator receipts are compute sales, retained cash is read off
Stage 1149's lines (Stage 1173), funding is saving plus retained —
instead of assuming it as a Walras hypothesis on the
correspondence. The derivation is an exact identity first
(`walras_identity`): the value of excess demand is the household
income excess, less the resale-absorption slack, less the
price-over-unit-cost rent on firm compute quantity. The inequality
is then exactly the two budget clauses of `BudgetConsistent` plus
price at or above unit cost, and equality holds exactly when both
clauses bind and price is unit cost. Nothing is hidden in the
sign: the funding component enters at par with a minus sign
because Stage 1242 defines it as investment less funds, so its
contribution is saving plus retained less investment, the excess
supply of funds (`funding_walras_leg`).

`BudgetConsistent` ties every Stage 1149 line that the map touches
to a clearing quantity at a date, price, firm quantity, dispatch
and portfolio split: receipts are the book's settled receipts and
equal compute sales, retained cash is Stage 1173's `retainedOf`,
finance-in is saving less goods investment, capex is the compute
allocation of portfolio funds, expenditure plus saving does not
exceed factor income plus distributions, and resale proceeds are
absorbed by operating and capital outlays. The last two clauses
are inequalities with named slacks; `par_accounting_breaks_walras`
prices their failure exactly. The ties are stated at a selection
because receipts and factor income only meet clearing quantities
there; that is an adaptation of the design sketch, flagged here.

**Results.**
* `walras_identity`: exact decomposition of the value of a
  best-response selection's excess-demand point into income
  excess, resale-absorption slack and price-cost rent, from
  household exhaustion, firm expenditure `p * C = γ * Y`, factor
  shares and the retained-cash definition. Supply and portfolio
  membership are not needed for the identity; they enter through
  the ties.
* `walras_inequality`: for every boxed price at or above unit
  cost and every point of the Stage 1242 map at a
  budget-consistent selection, `walrasValue p z ≤ 0`, with
  equality exactly when income and absorption both bind and price
  is unit cost. This is the `hwal` hypothesis shape of the
  set-valued GND engine Stage 1244 will choose — value
  non-positive at every price in the domain and every point of
  the correspondence — with price vector `(1, p, p, -1)` in goods
  numéraire, not simplex-normalised; no GND module is imported
  here, one lineage enters at Stage 1244.
* `budget_consistency_telescope`: along a Stage 1237 `Step` path
  with per-date budget consistency, budget and book persist, so
  the per-date identities telescope into Stage 1149 horizon and
  reserve accounting and the cumulative solvency form Stages
  1238/1246 consume; receipts enter through the settled book
  only, par booking overstates by exactly the receivables change
  (Stage 1225), the shared reserve is counted once at system
  level (Stage 1204), escrow conservation joins operating-phase
  accounting across release (Stage 1223), and operator receipts
  aggregate to spending with capex aggregating to the investment
  bill (Stage 1155).
* `walras_redundancy_joined`: if the Walras value vanishes and
  three components vanish, the fourth vanishes too, at positive
  compute price — one market redundant, stated for the Stage
  1242 components, with Stage 1174 `walras_redundancy` and the
  finite-economy last-market form carried as legs.
* `funding_walras_leg`: the funding component priced at par
  contributes exactly saving plus retained less investment;
  aggregated over Stage 1216 projects the identity is Stage
  1216's aggregate form; secondary volume contributes zero at
  any volume (Stage 1213 through Stage 1242); and a higher issue
  value mark at fixed cash leaves proceeds unchanged (Stage
  1208) — Walras cannot be satisfied by churn or by issue price
  alone.
* `walras_not_clearing` (NEGATIVE): the Walras value is a linear
  functional with nontrivial kernel at every price; value zero,
  and value negative, both occur at nonzero excess-demand
  vectors. Walras is necessary, not sufficient; existence needs
  the fixed point of Stage 1244, not the identity.
* `par_accounting_breaks_walras` (NEGATIVE): violating either
  budget clause by a gap `g` makes the Walras value exactly `g`,
  so the derived inequality fails by exactly the gap; booking
  receivables at par overstates cash by exactly the receivables
  change and passes a financeability test that settled cash
  fails by exactly the haircut (Stage 1225); counting escrowed
  cash as both budget cash and reserve drives closing cash to
  minus the escrow balance (Stage 1223). Budget consistency is a
  real hypothesis with a priced failure mode, not bookkeeping
  taste.

* `income_clause_dropped_walras_positive_NEGATIVE` (NEGATIVE):
  dropping the income clause by a positive gap makes the Walras
  value exactly that gap. The inequality conclusion fails.

**Built on.** Stage 1242 (`excessDemand`, `ClearingContext`,
`ClearingSelection`, `funding_component`); Stage 1240
(`householdDemandBR` budget exhaustion through Stage 1172);
Stage 1239 (`firmDemandBR`); Stage 1169 (`demand_derived`,
`cstar_pos`); Stage 1167 (`Y`, `wageC`, `rentC`,
`factor_shares`); Stage 1171 (`resourceCostOf`); Stage 1149
(`Budget`, `budget_identity`, `horizon_accounting`,
`reserve_accounting`, `solvent_iff_cumulative`); Stage 1173
(`retainedOf`, `Funding`); Stage 1174 (`walras_redundancy`);
Stage 1155 (`clearing_identities`, `operator_budget_path`);
Stage B2 (`escBudget`, `receivables_overstate` through Stage
1225); Stage 1225 (`par_accounting_overstates`,
`haircut_cannot_be_waived`); Stage 1223
(`conservation_across_containers`, `escrow_not_reserve`); Stage
1204 (`sysBudget`, `sysBudget_cash`, `sysBudget_reserve`); Stage
1216 (`aggregate_funding_identity` through Stage 1242); Stage
1213 (`secondary_creates_no_funding` through Stage 1242); Stage
1208 (`issue_price_not_funding`); Stage 1237 (`Step`, state and
parameters); Stage 1238 (`Truncation`, `PriceBox`); the
finite-economy `Walras.walras_last_market` form.

**Status: PARTIAL.** Fixed rule and supplied context, as in
Stage 1242; budget consistency is a named hypothesis whose two
inequality clauses are exactly the content of the inequality
once the identity is proved, and their failure is priced rather
than assumed away; the price regime is price at or above unit
cost, with the rent term explicit. Integrated in the integrated library, compiled in the library; CI
compiles the integrated library. Manifest, lakefile and axiom-log entries
follow CI confirmation.

**Not claimed.** Any existence, uniqueness, identification or
viability theorem (Stages 1244–1246); Walras at prices below
unit cost; that budget consistency holds at an arbitrary state
or selection — deriving the context from the state is Stage
1244's content; any number about a real economy.
-/

noncomputable section

namespace ComputeBudgetWalrasConsistency

open Finset

variable {I κ J P ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Fintype ι]

/-- The Walras value of an excess-demand point at compute price
`p`: goods excess at numéraire price one, both compute legs at
`p`, and the funding component at par with a minus sign, since
Stage 1242 defines it as investment less funds and its
contribution is therefore the excess supply of funds, saving plus
retained less investment. -/
def walrasValue (p : ℝ) (z : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  z.1 + p * z.2.1 + p * z.2.2.1 - z.2.2.2

#print axioms ComputeBudgetWalrasConsistency.walrasValue

/-- Budget consistency at a date, price, firm quantity, dispatch
and portfolio split: every Stage 1149 line the Stage 1242 map
touches is tied to a clearing quantity, with no free lines.
Receipts are the book's settled receipts and equal compute
sales; retained cash is Stage 1173's `retainedOf`; finance-in is
saving less goods investment; capex is the compute allocation of
portfolio funds; expenditure plus saving does not exceed factor
income plus distributions; resale proceeds are absorbed by
operating and capital outlays. Each field carries its own type
on its own line. -/
structure BudgetConsistent
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (t : ℕ) (p C : ℝ) (x : J → ℝ) (alloc : ℝ) : Prop where
  receipts_settled :
    s.budget.receipts = RecognisedReceipts.receipts s.book
  receipts_eq : s.budget.receipts t = p * ∑ j, x j
  retained_eq :
    ctx.retained = FirmComputeInvestmentFunding.retainedOf s.budget t
  financeIn_eq : s.budget.financeIn t = ctx.savings - ctx.invGoods
  capex_eq : s.budget.capex t = ctx.funds - alloc
  income_le :
    ctx.expenditure + ctx.savings
      ≤ ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
          ctx.labour C * ctx.labour
        + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K
          ctx.labour C * s.K
        + s.budget.distributions t
  resale_le :
    s.budget.resaleProceeds t
      ≤ (s.budget.inputCost t + s.budget.wages t
          + s.budget.maintenance t) + s.budget.capex t

#print axioms ComputeBudgetWalrasConsistency.BudgetConsistent

omit [DecidableEq I] [DecidableEq J] [Fintype ι] in
/-- **The Walras identity.** At a household and firm best
response tied to the budget lines, the value of the selection's
excess-demand point is exactly the household income excess, less
the resale-absorption slack, less the price-over-unit-cost rent
on firm compute quantity. Household exhaustion, firm expenditure
`p * C = γ * Y`, factor shares and the retained-cash definition
are the only inputs; supply and portfolio membership enter
through the ties, not the algebra. -/
theorem walras_identity
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (t : ℕ) (p : ℝ)
    (hA : 0 < par.A) (hK : 0 < s.K) (hL : 0 < ctx.labour)
    (hγ : 0 < par.γ) (hγ1 : par.γ < 1) (hp : 0 < p)
    (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc : ℝ)
    (hgc : gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
      par.θ p ctx.expenditure)
    (hC : C ∈ OperatorBestResponseCorrespondence.firmDemandBR
      par.A par.α par.γ s.K ctx.labour p)
    (hreceipts : s.budget.receipts t = p * ∑ j, x j)
    (hretained :
      ctx.retained = FirmComputeInvestmentFunding.retainedOf s.budget t)
    (hcapex : s.budget.capex t = ctx.funds - alloc) :
    walrasValue p
        (gc.1 + ctx.invGoods
            + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C
            - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                ctx.labour C,
          gc.2 - C,
          C - ∑ j, x j,
          ctx.invGoods + (ctx.funds - alloc)
            - (ctx.savings + ctx.retained))
      = (ctx.expenditure + ctx.savings
          - (ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
              ctx.labour C * ctx.labour
            + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K
              ctx.labour C * s.K
            + s.budget.distributions t))
        - ((s.budget.inputCost t + s.budget.wages t
              + s.budget.maintenance t) + s.budget.capex t
            - s.budget.resaleProceeds t)
        - (p - JointComputeFactorChoice.unitCost par.q par.a) * C := by
  have hbudget : gc.1 + p * gc.2 = ctx.expenditure := hgc.1.budget
  have hCeq : C = FirmOptimalComputeDemand.Cstar par.A par.α par.γ
      s.K ctx.labour p := by
    have h := hC
    rw [OperatorBestResponseCorrespondence.firmDemandBR,
      Set.mem_singleton_iff] at h
    exact h
  have hCpos : 0 < C := by
    rw [hCeq]
    exact FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ s.K
      ctx.labour p hA hK hL hγ hp
  have hpC : p * C
      = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K
          ctx.labour C := by
    have hd := FirmOptimalComputeDemand.demand_derived par.A par.α
      par.γ s.K ctx.labour p hA hK hL hγ hγ1 hp
    rw [← hCeq] at hd
    exact hd
  have hfactor := ComputeAugmentedProduction.factor_shares par.A
    par.α par.γ s.K ctx.labour C hK hL hCpos
  have hret : ctx.retained
      = p * ∑ j, x j + s.budget.resaleProceeds t
        - s.budget.inputCost t - s.budget.wages t
        - s.budget.maintenance t - s.budget.distributions t := by
    have h := hretained
    unfold FirmComputeInvestmentFunding.retainedOf at h
    rw [hreceipts] at h
    linarith [h]
  have hrc : GoodsComputeResourceConstraint.resourceCostOf par.q par.a C
      = JointComputeFactorChoice.unitCost par.q par.a * C := rfl
  have hmul : (p - JointComputeFactorChoice.unitCost par.q par.a) * C
      = p * C - JointComputeFactorChoice.unitCost par.q par.a * C := by
    ring
  have hvalue : walrasValue p
        (gc.1 + ctx.invGoods
            + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C
            - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                ctx.labour C,
          gc.2 - C,
          C - ∑ j, x j,
          ctx.invGoods + (ctx.funds - alloc)
            - (ctx.savings + ctx.retained))
      = (gc.1 + p * gc.2)
        + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C
        - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
            ctx.labour C
        - p * ∑ j, x j + alloc - ctx.funds
        + ctx.savings + ctx.retained := by
    unfold walrasValue
    dsimp only
    ring
  rw [hvalue]
  linarith [hbudget, hpC, hfactor.1, hfactor.2.1, hret, hcapex, hrc,
    hmul]

#print axioms ComputeBudgetWalrasConsistency.walras_identity

omit [DecidableEq I] [DecidableEq J] in
/-- **The Walras inequality.** For every boxed price at or above
unit cost and every point of the Stage 1242 map whose realising
selections are budget-consistent, the Walras value is
non-positive, with equality exactly when income and absorption
both bind and price is unit cost at a realising selection. This
is the `hwal` shape Stage 1244's fixed-point engine consumes,
derived leg by leg rather than assumed. -/
theorem walras_inequality
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (t : ℕ)
    (hA : 0 < par.A) (hK : 0 < s.K) (hL : 0 < ctx.labour)
    (hγ : 0 < par.γ) (hγ1 : par.γ < 1) (hpmin : 0 < tr.pmin) :
    ∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
      JointComputeFactorChoice.unitCost par.q par.a ≤ p →
      ∀ z ∈ ComputeMarketClearingMap.excessDemand par ctx s p,
        (∀ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc : ℝ),
          gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
            par.θ p ctx.expenditure →
          C ∈ OperatorBestResponseCorrespondence.firmDemandBR
            par.A par.α par.γ s.K ctx.labour p →
          x ∈ OperatorBestResponseCorrespondence.supplyBR
            ctx.inputPrice ctx.req ctx.cap p →
          alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
            ctx.Rg ctx.Rc ctx.funds →
          BudgetConsistent par ctx s t p C x alloc) →
        walrasValue p z ≤ 0 ∧
          (walrasValue p z = 0 ↔
            ∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc : ℝ),
              gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
                par.θ p ctx.expenditure ∧
              C ∈ OperatorBestResponseCorrespondence.firmDemandBR
                par.A par.α par.γ s.K ctx.labour p ∧
              x ∈ OperatorBestResponseCorrespondence.supplyBR
                ctx.inputPrice ctx.req ctx.cap p ∧
              alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
                ctx.Rg ctx.Rc ctx.funds ∧
              z = (gc.1 + ctx.invGoods
                    + GoodsComputeResourceConstraint.resourceCostOf
                        par.q par.a C
                    - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                        ctx.labour C,
                  gc.2 - C,
                  C - ∑ j, x j,
                  ctx.invGoods + (ctx.funds - alloc)
                    - (ctx.savings + ctx.retained)) ∧
              ctx.expenditure + ctx.savings
                = ComputeAugmentedProduction.wageC par.A par.α par.γ
                    s.K ctx.labour C * ctx.labour
                  + ComputeAugmentedProduction.rentC par.A par.α par.γ
                    s.K ctx.labour C * s.K
                  + s.budget.distributions t ∧
              s.budget.resaleProceeds t
                = (s.budget.inputCost t + s.budget.wages t
                    + s.budget.maintenance t) + s.budget.capex t ∧
              p = JointComputeFactorChoice.unitCost par.q par.a) := by
  intro p hpbox hprice z hz hcons
  have hp : 0 < p := lt_of_lt_of_le hpmin hpbox.1
  obtain ⟨gc, C, x, alloc, hgc, hC, hx, halloc, hz_eq⟩ := hz
  have hc := hcons gc C x alloc hgc hC hx halloc
  have hCeq : C = FirmOptimalComputeDemand.Cstar par.A par.α par.γ
      s.K ctx.labour p := by
    have h := hC
    rw [OperatorBestResponseCorrespondence.firmDemandBR,
      Set.mem_singleton_iff] at h
    exact h
  have hCpos : 0 < C := by
    rw [hCeq]
    exact FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ s.K
      ctx.labour p hA hK hL hγ hp
  have hid := walras_identity par ctx s t p hA hK hL hγ hγ1 hp
    gc C x alloc hgc hC hc.receipts_eq hc.retained_eq hc.capex_eq
  have hrent : 0
      ≤ (p - JointComputeFactorChoice.unitCost par.q par.a) * C :=
    mul_nonneg (by linarith [hprice]) hCpos.le
  rw [hz_eq]
  refine ⟨by linarith [hid, hc.income_le, hc.resale_le, hrent], ?_⟩
  constructor
  · intro hzero
    have hinc : ctx.expenditure + ctx.savings
        = ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
            ctx.labour C * ctx.labour
          + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K
            ctx.labour C * s.K
          + s.budget.distributions t := by
      linarith [hid, hc.income_le, hc.resale_le, hrent, hzero]
    have habs : s.budget.resaleProceeds t
        = (s.budget.inputCost t + s.budget.wages t
            + s.budget.maintenance t) + s.budget.capex t := by
      linarith [hid, hc.income_le, hc.resale_le, hrent, hzero]
    have hrent0 : (p - JointComputeFactorChoice.unitCost par.q par.a)
        * C = 0 := by
      linarith [hid, hc.income_le, hc.resale_le, hrent, hzero]
    have hpuc : p = JointComputeFactorChoice.unitCost par.q par.a := by
      have h := (mul_eq_zero.mp hrent0).resolve_right hCpos.ne'
      linarith [h]
    exact ⟨gc, C, x, alloc, hgc, hC, hx, halloc, rfl, hinc, habs,
      hpuc⟩
  · rintro ⟨gc', C', x', alloc', hgc', hC', hx', halloc', hz_eq',
      hinc, habs, hpuc⟩
    have hc' := hcons gc' C' x' alloc' hgc' hC' hx' halloc'
    have hid' := walras_identity par ctx s t p hA hK hL hγ hγ1 hp
      gc' C' x' alloc' hgc' hC' hc'.receipts_eq hc'.retained_eq
      hc'.capex_eq
    rw [hz_eq']
    have hrent0 : (p - JointComputeFactorChoice.unitCost par.q par.a)
        * C' = 0 := by
      rw [hpuc, sub_self, zero_mul]
    linarith [hid', hinc, habs, hrent0]

#print axioms ComputeBudgetWalrasConsistency.walras_inequality

omit [DecidableEq I] [Fintype κ] [DecidableEq J] [Fintype ι] in
/-- **Budget consistency telescopes.** Along a Stage 1237 `Step`
path with per-date budget consistency, budget and book persist,
so the dated identities accumulate into Stage 1149 horizon and
reserve accounting and cumulative solvency; receipts enter
through the settled book only; par booking overstates by exactly
the receivables change; the shared reserve is counted once at
system level; escrow conservation joins operating-phase
accounting across release; operator receipts aggregate to
spending and capex to the investment bill. -/
theorem budget_consistency_telescope
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (σ : ℕ → DynamicComputeEquilibriumState.DynamicState I P)
    (hstep : ∀ t, DynamicComputeEquilibriumState.Step par (σ t)
      (σ (t + 1)))
    (hcons : ∀ t, ∃ (ctx : ComputeMarketClearingMap.ClearingContext
        J ι) (p C : ℝ) (x : J → ℝ) (alloc : ℝ),
      BudgetConsistent par ctx (σ t) t p C x alloc)
    (T : ℕ) :
    (∀ t, (σ t).budget = (σ 0).budget ∧ (σ t).book = (σ 0).book) ∧
    (σ 0).budget.cash T + ∑ t ∈ Finset.range T,
        ((σ 0).budget.inputCost t + (σ 0).budget.wages t
          + (σ 0).budget.maintenance t + (σ 0).budget.capex t
          + (σ 0).budget.distributions t)
      = (σ 0).budget.cash0 + ∑ t ∈ Finset.range T,
          ((σ 0).budget.receipts t + (σ 0).budget.resaleProceeds t
            + (σ 0).budget.financeIn t) ∧
    (σ 0).budget.reserve T
        + ∑ t ∈ Finset.range T, (σ 0).budget.reserveDraw t
      = (σ 0).budget.reserve0
        + ∑ t ∈ Finset.range T, (σ 0).budget.reserveIn t ∧
    ((σ 0).budget.Solvent T ↔
      ∀ t ≤ T, 0 ≤ (σ 0).budget.cash0
        + ∑ s ∈ Finset.range t, (σ 0).budget.net s) ∧
    (∀ t, (σ 0).budget.cash (t + 1)
      = (σ 0).budget.cash t + RecognisedReceipts.receipts (σ 0).book t
        + (σ 0).budget.resaleProceeds t + (σ 0).budget.financeIn t
        - (σ 0).budget.inputCost t - (σ 0).budget.wages t
        - (σ 0).budget.maintenance t - (σ 0).budget.capex t
        - (σ 0).budget.distributions t) ∧
    (∀ {P' : Type*} (b : RecognisedReceipts.DatedBook P')
        (lines : ComputeFirmBudgetPath.Budget) (T' : ℕ),
      ({ lines with
          receipts := EscFinancedProject.owedReceipts b } :
          ComputeFirmBudgetPath.Budget).cash T'
          - (EscFinancedProject.escBudget b lines).cash T'
        = RecognisedReceipts.receivables b T'
          - RecognisedReceipts.receivables b 0 ∧
      (({ lines with
            receipts := EscFinancedProject.owedReceipts b } :
            ComputeFirmBudgetPath.Budget).cash T'
          < RecognisedReceipts.receivables b T'
            - RecognisedReceipts.receivables b 0 →
        ¬ (EscFinancedProject.escBudget b lines).Solvent T')) ∧
    (∀ {J' : Type*} [Fintype J']
        (b : J' → ComputeFirmBudgetPath.Budget) (R : ℝ) (t : ℕ),
      (ComputeSystemViability.sysBudget b R).cash t
          = R + ∑ j, (b j).cash t ∧
        (ComputeSystemViability.sysBudget b R).reserve t
          = R + ∑ j, (b j).reserve t) ∧
    (∀ {A : Type*} [Fintype A]
        (X : ComputeEscrowReserveWaterfall.EscrowReserveState A),
      X.escrow.phase = .released → ∀ Th : ℕ,
        (∑ a, X.escrow.funds.wallet a) + X.escrow.funds.escrow
            + X.escrow.funds.operating + X.escrow.funds.builderPaid
          = ∑ a, X.cash a ∧
        X.budget.cash Th + ∑ t ∈ Finset.range Th,
            (X.budget.inputCost t + X.budget.wages t
              + X.budget.maintenance t + X.budget.capex t
              + X.budget.distributions t)
          = X.budget.cash0 + ∑ t ∈ Finset.range Th,
              (X.budget.receipts t + X.budget.resaleProceeds t
                + X.budget.financeIn t) ∧
        X.budget.reserve Th
            + ∑ t ∈ Finset.range Th, X.budget.reserveDraw t
          = X.budget.reserve0
            + ∑ t ∈ Finset.range Th, X.budget.reserveIn t) ∧
    (∀ {J' ι' : Type*} [Fintype J'] [Fintype ι'] [DecidableEq J']
        {c : J' → ℕ → ℝ} {a : J' → ι' → ℝ} {X : ι' → ℕ → ℝ}
        {M I' : ℕ → ℝ} {q : ℝ} {serv : J' → ℕ → ℝ}
        (E : DynamicOperatorMarketClearing.DynamicEq c a X M q I' serv)
        (T' : ℕ),
      (∑ j, ∑ t ∈ Finset.range T', (E.budget j).receipts t)
          = ∑ t ∈ Finset.range T', M t ∧
        (∑ j, ∑ t ∈ Finset.range T', (E.budget j).capex t)
          = q * ∑ t ∈ Finset.range T', I' t) := by
  have hpersist : ∀ t, (σ t).budget = (σ 0).budget
      ∧ (σ t).book = (σ 0).book := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      obtain ⟨sel, hsel⟩ := hstep n
      have hb := hsel.2.2.2.2.2.1
      have hk := hsel.2.2.2.2.2.2.1
      rw [ih.1] at hb
      rw [ih.2] at hk
      exact ⟨hb, hk⟩
  obtain ⟨ctx0, p0, C0, x0, alloc0, hc0⟩ := hcons 0
  refine ⟨hpersist,
    ComputeFirmBudgetPath.horizon_accounting (b := (σ 0).budget) T,
    ComputeFirmBudgetPath.reserve_accounting (b := (σ 0).budget) T,
    ComputeFirmBudgetPath.solvent_iff_cumulative (b := (σ 0).budget) T,
    fun t => ?_,
    fun b lines T' =>
      ComputeClaimsFinanceabilityBridge.par_accounting_overstates.{_, 0,
        0, 0}.1 b lines T',
    fun b R t => ⟨ComputeSystemViability.sysBudget_cash b R t,
      ComputeSystemViability.sysBudget_reserve b R t⟩,
    fun X hp Th => ?_,
    fun E T' => DynamicOperatorMarketClearing.operator_budget_path
      E T'⟩
  · have hstep_id := ComputeFirmBudgetPath.budget_identity
      (b := (σ 0).budget) t
    have hrec : (σ 0).budget.receipts t
        = RecognisedReceipts.receipts (σ 0).book t := by
      rw [hc0.receipts_settled]
    linarith [hstep_id, hrec]
  · have h := ComputeEscrowReserveWaterfall.conservation_across_containers
      X hp Th
    exact ⟨h.1, h.2.1, h.2.2.1⟩

#print axioms ComputeBudgetWalrasConsistency.budget_consistency_telescope

/-- **Walras redundancy, joined.** If the Walras value vanishes
and three components vanish, the fourth vanishes too, at
positive compute price: one market is redundant given the
budgets. Stage 1174's goods-leg redundancy and the
finite-economy last-market form are carried as legs. -/
theorem walras_redundancy_joined (p : ℝ) (hp : 0 < p)
    (z : ℝ × ℝ × ℝ × ℝ) (hval : walrasValue p z = 0) :
    (z.2.1 = 0 → z.2.2.1 = 0 → z.2.2.2 = 0 → z.1 = 0) ∧
    (z.1 = 0 → z.2.2.1 = 0 → z.2.2.2 = 0 → z.2.1 = 0) ∧
    (z.1 = 0 → z.2.1 = 0 → z.2.2.2 = 0 → z.2.2.1 = 0) ∧
    (z.1 = 0 → z.2.1 = 0 → z.2.2.1 = 0 → z.2.2.2 = 0) ∧
    (∀ (A α γ K L C w r p' cons invG : ℝ) (q a : κ → ℝ),
      0 < K → 0 < L → 0 < C →
      w = ComputeAugmentedProduction.wageC A α γ K L C →
      r = ComputeAugmentedProduction.rentC A α γ K L C →
      ComputeAugmentedProduction.rC A α γ K L C = p' →
      p' * C = GoodsComputeResourceConstraint.resourceCostOf q a C →
      ((cons + invG
          + GoodsComputeResourceConstraint.resourceCostOf q a C
        = ComputeAugmentedProduction.Y A α γ K L C)
        ↔ cons + invG = w * L + r * K)) ∧
    (∀ {S : Type*} [Fintype S] (p' z' : S → ℝ),
      (∑ s, p' s * z' s) = 0 → ∀ s0 : S, 0 < p' s0 →
      (∀ s, s ≠ s0 → z' s = 0) → z' s0 = 0) := by
  unfold walrasValue at hval
  refine ⟨fun h1 h2 h3 => by
      simp only [h1, h2, h3, mul_zero, add_zero, sub_zero] at hval
      linarith [hval],
    fun h1 h2 h3 => by
      have h : p * z.2.1 = 0 := by
        simp only [h1, h2, h3, mul_zero, add_zero, zero_add, sub_zero]
          at hval
        linarith [hval]
      exact (mul_eq_zero.mp h).resolve_left hp.ne',
    fun h1 h2 h3 => by
      have h : p * z.2.2.1 = 0 := by
        simp only [h1, h2, h3, mul_zero, add_zero, zero_add, sub_zero]
          at hval
        linarith [hval]
      exact (mul_eq_zero.mp h).resolve_left hp.ne',
    fun h1 h2 h3 => by
      simp only [h1, h2, h3, mul_zero, add_zero, zero_sub] at hval
      linarith [hval],
    fun A α γ K L C w r p' cons invG q a hK hL hC hw hr hprice hbill =>
      JointGoodsLabourComputeClearing.walras_redundancy A α γ K L C
        w r p' cons invG q a hK hL hC hw hr hprice hbill,
    fun p' z' hwal s0 hp0 hclear =>
      Walras.walras_last_market p' z' hwal s0 hp0 hclear⟩

#print axioms ComputeBudgetWalrasConsistency.walras_redundancy_joined

omit [DecidableEq J] in
/-- **The funding leg at par.** The funding component contributes
exactly saving plus retained less investment; aggregated over
Stage 1216 projects that is the aggregate funding identity;
secondary volume contributes zero at any volume; a higher issue
value mark at fixed cash leaves proceeds unchanged. Walras
cannot be satisfied by churn or by issue price alone. -/
theorem funding_walras_leg
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (hsav : 0 ≤ ctx.savings) (hret : 0 ≤ ctx.retained) :
    (∀ alloc : ℝ,
      -(ctx.invGoods + (ctx.funds - alloc)
          - (ctx.savings + ctx.retained))
        = ctx.savings + ctx.retained
          - (ctx.invGoods + (ctx.funds - alloc))) ∧
    (∀ (p : ℝ) (z : ℝ × ℝ × ℝ × ℝ),
      walrasValue p z
        = (z.1 + p * z.2.1 + p * z.2.2.1) - z.2.2.2) ∧
    (∀ (e : MultiProjectComputePortfolioGE.MultiProjectGE ι J),
      MultiProjectComputePortfolioGE.Clears e →
      (∀ i, 0 ≤ e.saving i) → (∀ j, 0 ≤ e.retained j) →
      ∀ (m : ComputeSecondaryOwnershipMarket.SecondaryMarket ι),
        ∑ i, m.trade i = 0 →
        (∑ j, (e.invGoods j + e.invComputeCash j))
            = (∑ i, e.saving i) + ∑ j, e.retained j ∧
          (∑ j, e.subscribed j) = ∑ j, e.sought j ∧
          (∑ i, m.price * m.trade i) = 0 ∧
          ∀ Δ : ℝ, 0 < Δ →
            ¬ FirmComputeInvestmentFunding.Funding (∑ i, e.saving i)
              (∑ j, e.retained j) (∑ j, e.invGoods j)
              ((∑ j, e.invComputeCash j) + Δ)) ∧
    (∀ (m : ComputeSecondaryOwnershipMarket.SecondaryMarket ι),
      ∑ i, m.trade i = 0 →
      ∀ (savings retained invGoods invComputeCash : ℝ),
        FirmComputeInvestmentFunding.Funding savings retained invGoods
          invComputeCash →
        (∑ i, m.price * m.trade i) = 0 ∧
          invGoods + invComputeCash = savings + retained ∧
          (∀ Δ : ℝ, 0 < Δ →
            ¬ FirmComputeInvestmentFunding.Funding savings retained
              invGoods (invComputeCash + Δ)) ∧
          ∀ t p : ℝ, ∃ m' :
              ComputeSecondaryOwnershipMarket.SecondaryMarket (Fin 2),
            ComputeSecondaryOwnershipMarket.grossVolume m' = 2 * |t| ∧
            m'.price = p ∧ (∑ i, m'.price * m'.trade i) = 0) ∧
    (∀ (e e' : ComputeEquityIssueClearing.EquityIssue),
      0 < e.gi → 0 < e.lam → e.lam ≤ 1 →
      e'.gi = e.gi → e'.lam = e.lam → e'.cash = e.cash →
      e.V0 < e'.V0 →
      e.cash < e.lam * e.gi
        * NoArbitrageIssue.pstar e.V0 e.gi e.lam →
      e'.cash < e'.lam * e'.gi
        * NoArbitrageIssue.pstar e'.V0 e'.gi e'.lam →
      ComputeEquityIssueClearing.proceeds e = e.cash ∧
        ComputeEquityIssueClearing.proceeds e' = e.cash ∧
        ComputeEquityIssueClearing.proceeds e'
          = ComputeEquityIssueClearing.proceeds e ∧
        ComputeEquityIssueClearing.proceeds e ≤ e.cash) := by
  have hfund := ComputeMarketClearingMap.funding_component ctx hsav hret
  refine ⟨fun alloc => by ring,
    fun p z => by unfold walrasValue; ring,
    hfund.2.1, hfund.2.2,
    fun e e' hgi hlam hlam1 hgi' hlam' hcash' hV hshort hshort' =>
      ComputeEquityIssueClearing.issue_price_not_funding e e' hgi hlam
        hlam1 hgi' hlam' hcash' hV hshort hshort'⟩

#print axioms ComputeBudgetWalrasConsistency.funding_walras_leg

omit [DecidableEq I] [DecidableEq J] in
/-- **NEGATIVE: Walras is not clearing.** The Walras value is a
linear functional with nontrivial kernel at every price: value
zero and value negative both occur at nonzero excess-demand
vectors, while a clearing selection has value zero. The identity
is necessary, not sufficient; existence needs the fixed point,
not the identity. -/
theorem walras_not_clearing :
    (∀ p : ℝ, ∃ z : ℝ × ℝ × ℝ × ℝ,
      z ≠ 0 ∧ walrasValue p z = 0) ∧
    (∀ p : ℝ, ∃ z : ℝ × ℝ × ℝ × ℝ,
      z ≠ 0 ∧ walrasValue p z < 0) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          I κ J)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (ctx : ComputeMarketClearingMap.ClearingContext J ι)
        (s : DynamicComputeEquilibriumState.DynamicState I P)
        (p : ℝ),
      ComputeMarketClearingMap.ClearingSelection par tr ctx s p →
      walrasValue p (0, 0, 0, 0) = 0) := by
  refine ⟨fun p => ⟨(1, 0, 0, 1), ?_, by
      unfold walrasValue; norm_num⟩,
    fun p => ⟨(0, 0, 0, 1), ?_, by
      unfold walrasValue; norm_num⟩,
    fun par tr ctx s p _ => by unfold walrasValue; norm_num⟩
  · intro h
    have h1 := congrArg Prod.fst h
    norm_num at h1
  · intro h
    have h1 := congrArg (fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2) h
    norm_num at h1

#print axioms ComputeBudgetWalrasConsistency.walras_not_clearing

omit [DecidableEq I] [DecidableEq J] [Fintype ι] in
/-- **NEGATIVE: par accounting breaks Walras by exactly the
gap.** Violating either budget clause by `g` makes the Walras
value exactly `g`; booking receivables at par overstates cash by
exactly the receivables change and passes a financeability test
settled cash fails by exactly the haircut; counting escrowed
cash as both budget cash and reserve drives closing cash to
minus the escrow balance. Budget consistency is a real
hypothesis with a priced failure mode. -/
theorem par_accounting_breaks_walras
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (t : ℕ) (p : ℝ)
    (hA : 0 < par.A) (hK : 0 < s.K) (hL : 0 < ctx.labour)
    (hγ : 0 < par.γ) (hγ1 : par.γ < 1) (hp : 0 < p) :
    (∀ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc g : ℝ),
      gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
        par.θ p ctx.expenditure →
      C ∈ OperatorBestResponseCorrespondence.firmDemandBR
        par.A par.α par.γ s.K ctx.labour p →
      s.budget.receipts t = p * ∑ j, x j →
      ctx.retained
        = FirmComputeInvestmentFunding.retainedOf s.budget t →
      s.budget.capex t = ctx.funds - alloc →
      ctx.expenditure + ctx.savings
        = ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
            ctx.labour C * ctx.labour
          + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K
            ctx.labour C * s.K
          + s.budget.distributions t + g →
      s.budget.resaleProceeds t
        = (s.budget.inputCost t + s.budget.wages t
            + s.budget.maintenance t) + s.budget.capex t →
      p = JointComputeFactorChoice.unitCost par.q par.a →
      walrasValue p
          (gc.1 + ctx.invGoods
              + GoodsComputeResourceConstraint.resourceCostOf
                  par.q par.a C
              - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                  ctx.labour C,
            gc.2 - C,
            C - ∑ j, x j,
            ctx.invGoods + (ctx.funds - alloc)
              - (ctx.savings + ctx.retained)) = g) ∧
    (∀ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc g : ℝ),
      gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
        par.θ p ctx.expenditure →
      C ∈ OperatorBestResponseCorrespondence.firmDemandBR
        par.A par.α par.γ s.K ctx.labour p →
      s.budget.receipts t = p * ∑ j, x j →
      ctx.retained
        = FirmComputeInvestmentFunding.retainedOf s.budget t →
      s.budget.capex t = ctx.funds - alloc →
      ctx.expenditure + ctx.savings
        = ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
            ctx.labour C * ctx.labour
          + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K
            ctx.labour C * s.K
          + s.budget.distributions t →
      s.budget.resaleProceeds t
        = (s.budget.inputCost t + s.budget.wages t
            + s.budget.maintenance t) + s.budget.capex t + g →
      p = JointComputeFactorChoice.unitCost par.q par.a →
      walrasValue p
          (gc.1 + ctx.invGoods
              + GoodsComputeResourceConstraint.resourceCostOf
                  par.q par.a C
              - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                  ctx.labour C,
            gc.2 - C,
            C - ∑ j, x j,
            ctx.invGoods + (ctx.funds - alloc)
              - (ctx.savings + ctx.retained)) = g) ∧
    (∀ {P' : Type*} (b : RecognisedReceipts.DatedBook P')
        (lines : ComputeFirmBudgetPath.Budget) (T' : ℕ),
      ({ lines with
          receipts := EscFinancedProject.owedReceipts b } :
          ComputeFirmBudgetPath.Budget).cash T'
          - (EscFinancedProject.escBudget b lines).cash T'
        = RecognisedReceipts.receivables b T'
          - RecognisedReceipts.receivables b 0 ∧
      (({ lines with
            receipts := EscFinancedProject.owedReceipts b } :
            ComputeFirmBudgetPath.Budget).cash T'
          < RecognisedReceipts.receivables b T'
            - RecognisedReceipts.receivables b 0 →
        ¬ (EscFinancedProject.escBudget b lines).Solvent T')) ∧
    (∃ f : ComputeClaimsFinanceabilityBridge.ClaimsFinanceability,
      f.construction + f.reserve ≤ f.subscriptions ∧
      ¬ ComputeClaimsFinanceabilityBridge.financeable f ∧
      ComputeClaimsFinanceabilityBridge.haircut f = 2 ∧
      f.construction + f.reserve
          + ComputeClaimsFinanceabilityBridge.haircut f
          - f.subscriptions = 1) ∧
    (∀ {A : Type*} [Fintype A] (T : PrimaryEscrow.Terms A)
        (cash : A → ℝ) (st : PrimaryEscrow.State A),
      PrimaryEscrow.Valid T cash st →
      (st.phase = .collecting ∨ st.phase = .funded) →
      0 < PrimaryEscrow.totalUnits st.funds →
      ∀ (a : A), 0 < st.funds.units a →
      ∀ (lines : ComputeFirmBudgetPath.Budget),
        st.funds.operating = 0 ∧
        st.funds.escrow
          = T.price * (PrimaryEscrow.totalUnits st.funds : ℝ) ∧
        (ComputeEscrowReserveWaterfall.seedBudget st.funds.operating
            lines).reserve0 = 0 ∧
        ∀ budget : ComputeFirmBudgetPath.Budget,
          budget.cash0 = st.funds.escrow →
          budget.reserve0 = st.funds.escrow →
          budget.distributions 0
            = budget.cash 0 + budget.reserve 0 + budget.receipts 0
              + budget.resaleProceeds 0 + budget.financeIn 0
              - budget.inputCost 0 - budget.wages 0
              - budget.maintenance 0 - budget.capex 0 →
          budget.cash 0 = st.funds.escrow ∧
            budget.cash 1 = -st.funds.escrow ∧
            ¬ budget.Solvent 1) := by
  refine ⟨fun gc C x alloc g hgc hC hreceipts hretained hcapex hinc
      habs hpuc => ?_,
    fun gc C x alloc g hgc hC hreceipts hretained hcapex hinc habs
      hpuc => ?_,
    fun b lines T' =>
      ComputeClaimsFinanceabilityBridge.par_accounting_overstates.{_, 0,
        0, 0}.1 b lines T',
    ComputeClaimsFinanceabilityBridge.haircut_cannot_be_waived.2.2.1,
    fun T cash st hv hphase hunits a ha lines => ?_⟩
  · have hid := walras_identity par ctx s t p hA hK hL hγ hγ1 hp
      gc C x alloc hgc hC hreceipts hretained hcapex
    have hrent0 : (p - JointComputeFactorChoice.unitCost par.q par.a)
        * C = 0 := by
      rw [hpuc, sub_self, zero_mul]
    linarith [hid, hinc, habs, hrent0]
  · have hid := walras_identity par ctx s t p hA hK hL hγ hγ1 hp
      gc C x alloc hgc hC hreceipts hretained hcapex
    have hrent0 : (p - JointComputeFactorChoice.unitCost par.q par.a)
        * C = 0 := by
      rw [hpuc, sub_self, zero_mul]
    linarith [hid, hinc, habs, hrent0]
  · have h := ComputeEscrowReserveWaterfall.escrow_not_reserve T cash
      st hv hphase hunits a ha lines
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

#print axioms ComputeBudgetWalrasConsistency.par_accounting_breaks_walras

omit [DecidableEq I] [DecidableEq J] [Fintype ι] in
/-- **NEGATIVE: dropping the income clause breaks Walras.**
`walras_inequality` needs budget consistency. Here the
`income_le` clause is dropped by a positive gap `g`. Best
responses, the receipts, retained and capex ties, exact resale
absorption and price at unit cost are retained. The Walras value
is exactly `g`. The non-positive conclusion fails. -/
theorem income_clause_dropped_walras_positive_NEGATIVE
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (t : ℕ) (p : ℝ)
    (hA : 0 < par.A) (hK : 0 < s.K) (hL : 0 < ctx.labour)
    (hγ : 0 < par.γ) (hγ1 : par.γ < 1) (hp : 0 < p)
    (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc g : ℝ) (hg : 0 < g)
    (hgc : gc ∈
      HouseholdBestResponseCorrespondence.householdDemandBR
        par.θ p ctx.expenditure)
    (hC : C ∈ OperatorBestResponseCorrespondence.firmDemandBR
      par.A par.α par.γ s.K ctx.labour p)
    (hreceipts : s.budget.receipts t = p * ∑ j, x j)
    (hretained :
      ctx.retained = FirmComputeInvestmentFunding.retainedOf
        s.budget t)
    (hcapex : s.budget.capex t = ctx.funds - alloc)
    (hinc : ctx.expenditure + ctx.savings
      = ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
          ctx.labour C * ctx.labour
        + ComputeAugmentedProduction.rentC par.A par.α par.γ s.K
            ctx.labour C * s.K
        + s.budget.distributions t + g)
    (habs : s.budget.resaleProceeds t
      = (s.budget.inputCost t + s.budget.wages t
          + s.budget.maintenance t) + s.budget.capex t)
    (hpuc : p = JointComputeFactorChoice.unitCost par.q par.a) :
    walrasValue p
        (gc.1 + ctx.invGoods
            + GoodsComputeResourceConstraint.resourceCostOf
                par.q par.a C
            - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                ctx.labour C,
          gc.2 - C,
          C - ∑ j, x j,
          ctx.invGoods + (ctx.funds - alloc)
            - (ctx.savings + ctx.retained)) = g ∧
    ¬ walrasValue p
        (gc.1 + ctx.invGoods
            + GoodsComputeResourceConstraint.resourceCostOf
                par.q par.a C
            - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                ctx.labour C,
          gc.2 - C,
          C - ∑ j, x j,
          ctx.invGoods + (ctx.funds - alloc)
            - (ctx.savings + ctx.retained)) ≤ 0 := by
  have hid := walras_identity par ctx s t p hA hK hL hγ hγ1 hp
    gc C x alloc hgc hC hreceipts hretained hcapex
  have hrent0 : (p - JointComputeFactorChoice.unitCost par.q par.a)
      * C = 0 := by
    rw [hpuc, sub_self, zero_mul]
  have h : walrasValue p
        (gc.1 + ctx.invGoods
            + GoodsComputeResourceConstraint.resourceCostOf
                par.q par.a C
            - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                ctx.labour C,
          gc.2 - C,
          C - ∑ j, x j,
          ctx.invGoods + (ctx.funds - alloc)
            - (ctx.savings + ctx.retained)) = g := by
    linarith [hid, hinc, habs, hrent0]
  exact ⟨h, by rw [h]; exact not_le_of_gt hg⟩

#print axioms ComputeBudgetWalrasConsistency.income_clause_dropped_walras_positive_NEGATIVE

end ComputeBudgetWalrasConsistency

end
