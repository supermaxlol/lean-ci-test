/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeOperatorEntryExit
import EndogenousComputeSubscriptions
import HouseholdPortfolioComputeEquilibrium

/-!
# Competitive ownership-finance equilibrium (Stage 1386)

Roadmap 1367--1416, Milestone 14 (1382--1386), Stage 1386, the milestone capstone:
competition among intermediaries and financing instruments for real savings and productive
opportunities. The landed base already makes the active set of operators an equilibrium
object, with entry lowering the clearing price and possibly pushing an incumbent below its
exit threshold (`ComputeOperatorEntryExit.entry_lowers_price`,
`ComputeOperatorEntryExit.entry_can_cause_exit`, Stage 1157), bounds subscriptions by the
saving that backs them (`EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving`,
Stage 1207), and characterises corner portfolio allocation when one return dominates
(`HouseholdPortfolioComputeEquilibrium.corner_characterisation`). Competition bounding rent
by entry cost, and zero rent failing to imply viability, are landed at Stage 1166 (prose-
cited, not imported). No landed stage puts the instruments themselves in competition:
ownership-based and fixed-claim intermediaries bidding, by fee and by ownership share, for
one finite pool of real savings and for the productive projects that pool can fund, with
free entry driving intermediary profit to its zero boundary. This stage builds that market
and proves where ownership financing is viable, competitive, efficient or inferior -- with
no assumption that one contract is optimal everywhere, and a proof that neither ranking
holds in general.

A `CompetitiveMarket` has a finite savings pool, a project return rate, gross ownership and
fixed-claim return rates to savers, the two instruments' intermediary fees, their real
resource costs (screening, monitoring and enforcement for ownership; administration for the
fixed claim), the fixed claim's default loss, an intermediary entry cost, a marginal
intermediation cost, a protection-reserve rate, savers' outside return, an ownership share,
a gross project payoff and the capital one project needs. The allocation variable is the
share of the pool placed in ownership instruments; entry is a (real-valued) count of
intermediaries.

**Results.**

* `allocation_exhaustion_and_crowding`: a feasible share places non-negative amounts in each
  instrument exhausting the pool; raising the ownership share moves exactly that share of
  the pool out of fixed-claim funding into ownership funding. Crowding out is one-for-one in
  a finite pool.
* `saver_returns_and_portfolio`: net returns are gross minus fee; the portfolio return is
  the weighted average, between the two net returns, rising in the ownership share exactly
  when ownership net return dominates.
* `fee_and_share_competition`: excess is the fee margin on the pool minus entry costs; a fee
  above the zero-profit fee profits, below it loses, so undercutting toward the boundary
  pays savers more while still profiting; a larger ownership share pays savers more, leaves
  the entrepreneur less, exhausts project payoff with the residual, and equals a fee cut of
  the share increase times the payoff.
* `free_entry_zero_profit`: the zero-profit fee earns exactly zero excess; excess falls
  strictly with entry; at a fee above marginal cost the zero-profit count is positive and
  unique, excess positive below it and negative above it. The free-entry boundary is a point
  in this restricted class, not a band.
* `equilibrium_existence_uniqueness_restricted`: a competitive equilibrium -- feasible
  allocation, saver-optimal portfolio, zero intermediary excess -- exists at any fee above
  marginal cost; the intermediary count is unique, and the allocation is the ownership
  corner when ownership net return dominates, the fixed corner when dominated.
* `efficiency_regions_both_ways`: surplus per unit is project return minus real cost for
  ownership, minus real cost and default loss for the fixed claim; ownership is strictly
  more efficient exactly when its cost is below fixed cost plus default loss, strictly less
  exactly when above, and both regions are inhabited by explicit markets.
* `welfare_corner_and_ties`: welfare is linear in the allocation, maximised at the corner of
  the more efficient instrument; an interior optimum forces equal surpluses, in which case
  every allocation gives the same welfare.
* `viability_conditions`: ownership financing is viable exactly when its fee is at most
  gross return minus outside return and its share at least capital grown at the outside
  return over project payoff: the exact fee ceiling and share floor.
* `crowding_out_projects`: funded projects are allocation over capital need; a higher
  ownership share funds more ownership projects and fewer fixed-claim projects, total
  projects are pool over capital need, and capital demand above the pool leaves a strictly
  positive shortfall.
* `reserve_under_competition`: the reserve requirement, zero excess at the zero-profit fee,
  and the exact fee funding entry costs and the full reserve together.
* `competitive_ownership_finance_equilibrium` (headline, Milestone 14 package): exhaustion
  with one-for-one crowding, equilibrium with the unique zero-profit count and saver-optimal
  corner, the efficiency sign, viability as ceiling and floor, and the reserve shortfall at
  zero profit -- joining the contract family (1382), screening and monitoring cost (1383),
  effort and enforcement cost inside the real costs (1384) and intermediation with its
  reserve (1385) in one tuple, neighbouring stages prose-cited only, not imported.
* `no_general_ranking_NEGATIVE` (NEGATIVE): ownership surplus is neither at least nor at
  most fixed-claim surplus in every market. No general ranking of ownership against debt
  exists in this class; the ranking is a parameter region, not a theorem about contract
  labels.
* `competition_dissipates_reserve_NEGATIVE` (NEGATIVE): at the free-entry zero-profit
  boundary excess is exactly zero, so any positive reserve requirement is unfunded by its
  whole amount unless priced into the fee above the boundary. Competition not charged for
  protection dissipates the reserve protection needs.
* `entry_destroys_incumbent_NEGATIVE` (NEGATIVE): entry past the zero-profit count turns
  excess strictly negative, incumbents viable before entry unviable after it; and at tied
  net returns every allocation is saver-optimal -- the mix is not pinned.
* `cited_competition_legs`: landed legs cited whole --
  `ComputeOperatorEntryExit.entry_lowers_price`, `entry_can_cause_exit`, `hysteresis_band`
  (1157), `EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving` (1207),
  `HouseholdPortfolioComputeEquilibrium.corner_characterisation`.
* `witness_concrete`: pool `1000`, returns `1 / 5`, `3 / 25`, `2 / 25`, fees `1 / 100`, `1 /
  200`, costs `3 / 100`, `1 / 100`, default loss `1 / 25`, entry cost `1`, marginal cost and
  reserve rate `1 / 200`, outside return `1 / 20`, share `1 / 4`, payoff `560`, capital need
  `100`: net returns `11 / 100`, `3 / 40`; allocation `3 / 5` places `600`, `400`; portfolio
  `12 / 125`; surpluses `17 / 100`, `3 / 20`; welfare `162` against corners `170`, `150`;
  zero-profit count `5`, excess `1` at four intermediaries, `-1` at six; reserve `5`
  unfunded at the boundary, reserve-funding fee `3 / 200`; share payoff `140` against
  capital grown to `105`, floor `3 / 16`; inferior surpluses `3 / 20`, `19 / 100`; tie net
  returns both `11 / 100`.

**Supplied:** the savings pool, project and instrument return rates, fees, real costs,
default loss, entry and marginal intermediation costs, reserve rate, outside return,
ownership share, project payoff, capital need. **Derived:** allocation exhaustion and
crowding, portfolio return and monotonicity, fee and share competition, the zero-profit
boundary and unique entry count, equilibrium existence and restricted uniqueness, both
efficiency regions, welfare corners and ties, viability ceiling and floor, project crowding
and shortfall, reserve funding and dissipation, and all three NEGATIVEs.

**Built on.** `ComputeOperatorEntryExit` (1157), `EndogenousComputeSubscriptions` (1207),
`HouseholdPortfolioComputeEquilibrium`, cited as proved there, not re-derived. Stages 1158--
1163, 1208--1216, Stage 1166 and the Stage 1351 draft are prose-cited only, not imported;
neighbouring Milestone 14 stages 1382--1385 likewise.

**Status: PARTIAL.** The restricted class is complete as stated: one finite pool, two
instruments, homogeneous intermediaries, linear returns, real-valued entry count. Not yet
joined: heterogeneous intermediaries and savers with risk aversion (interior portfolios from
curvature, not ties), integer entry with its hysteresis band as in Stage 1157, strategic
fee-setting and differentiation, screening and monitoring technology behind the real costs
(1383), effort response to the share (1384), pooling and reserve dynamics over time (1385),
default and resolution inside the fixed claim beyond a loss rate, many projects with
correlated returns, join to landed GE.

**Not claimed.** Neither instrument is claimed optimal, fair or preferable in general -- the
NEGATIVE proves no such ranking exists in this class; the zero-profit fee is an accounting
boundary under free entry, not a prediction that fees reach it; efficiency is total surplus
per unit at supplied costs, not welfare under risk aversion or distribution weights; no
number about any real economy, intermediary or contract.
-/

namespace CompetitiveOwnershipFinanceEquilibrium

open scoped BigOperators

/-- A finite savings pool contested by ownership-based and fixed-claim
intermediaries. Each field on its own line with its own type. -/
structure CompetitiveMarket where
  savingsPool : ℝ
  projectReturn : ℝ
  ownershipReturn : ℝ
  fixedReturn : ℝ
  ownershipFee : ℝ
  fixedFee : ℝ
  ownershipCost : ℝ
  fixedCost : ℝ
  defaultLoss : ℝ
  entryCost : ℝ
  unitCost : ℝ
  reserveRate : ℝ
  outsideReturn : ℝ
  ownershipShare : ℝ
  projectPayoff : ℝ
  capitalNeed : ℝ

#print axioms CompetitiveOwnershipFinanceEquilibrium.CompetitiveMarket

/-- Savings placed in ownership instruments at allocation share `α`. -/
def allocOwn (m : CompetitiveMarket) (α : ℝ) : ℝ := α * m.savingsPool

#print axioms CompetitiveOwnershipFinanceEquilibrium.allocOwn

/-- Savings placed in fixed-claim instruments at allocation share `α`. -/
def allocFixed (m : CompetitiveMarket) (α : ℝ) : ℝ := (1 - α) * m.savingsPool

#print axioms CompetitiveOwnershipFinanceEquilibrium.allocFixed

/-- Net return to savers from ownership: gross return minus fee. -/
def netOwn (m : CompetitiveMarket) : ℝ := m.ownershipReturn - m.ownershipFee

#print axioms CompetitiveOwnershipFinanceEquilibrium.netOwn

/-- Net return to savers from the fixed-claim instrument. -/
def netFixed (m : CompetitiveMarket) : ℝ := m.fixedReturn - m.fixedFee

#print axioms CompetitiveOwnershipFinanceEquilibrium.netFixed

/-- Portfolio return to savers at allocation share `α`. -/
def portfolioReturn (m : CompetitiveMarket) (α : ℝ) : ℝ :=
  α * netOwn m + (1 - α) * netFixed m

#print axioms CompetitiveOwnershipFinanceEquilibrium.portfolioReturn

/-- Surplus per unit under ownership: project return minus real
screening, monitoring and enforcement cost. -/
def surplusOwn (m : CompetitiveMarket) : ℝ := m.projectReturn - m.ownershipCost

#print axioms CompetitiveOwnershipFinanceEquilibrium.surplusOwn

/-- Surplus per unit under the fixed claim: project return minus real
administration cost and default loss. -/
def surplusFixed (m : CompetitiveMarket) : ℝ :=
  m.projectReturn - m.fixedCost - m.defaultLoss

#print axioms CompetitiveOwnershipFinanceEquilibrium.surplusFixed

/-- Total surplus of the pool at allocation share `α`. -/
def welfare (m : CompetitiveMarket) (α : ℝ) : ℝ :=
  m.savingsPool * (α * surplusOwn m + (1 - α) * surplusFixed m)

#print axioms CompetitiveOwnershipFinanceEquilibrium.welfare

/-- Intermediary excess at fee `f` with `n` intermediaries: fee margin
over marginal cost on the whole pool, minus total entry costs. -/
def excess (m : CompetitiveMarket) (f : ℝ) (n : ℝ) : ℝ :=
  (f - m.unitCost) * m.savingsPool - n * m.entryCost

#print axioms CompetitiveOwnershipFinanceEquilibrium.excess

/-- Zero-profit fee at count `n`: marginal cost plus entry costs spread
over the pool. -/
noncomputable def zeroProfitFee (m : CompetitiveMarket) (n : ℝ) : ℝ :=
  m.unitCost + n * m.entryCost / m.savingsPool

#print axioms CompetitiveOwnershipFinanceEquilibrium.zeroProfitFee

/-- Zero-profit intermediary count at fee `f`. -/
noncomputable def zeroProfitCount (m : CompetitiveMarket) (f : ℝ) : ℝ :=
  (f - m.unitCost) * m.savingsPool / m.entryCost

#print axioms CompetitiveOwnershipFinanceEquilibrium.zeroProfitCount

/-- Protection reserve required at the reserve rate on the pool. -/
def reserveRequirement (m : CompetitiveMarket) : ℝ :=
  m.reserveRate * m.savingsPool

#print axioms CompetitiveOwnershipFinanceEquilibrium.reserveRequirement

/-- Saver payoff from an ownership share `σ` of one project's payoff. -/
def sharePayoff (m : CompetitiveMarket) (σ : ℝ) : ℝ := σ * m.projectPayoff

#print axioms CompetitiveOwnershipFinanceEquilibrium.sharePayoff

/-- Entrepreneur residual from one project at share `σ` sold. -/
def entrepreneurResidual (m : CompetitiveMarket) (σ : ℝ) : ℝ :=
  (1 - σ) * m.projectPayoff

#print axioms CompetitiveOwnershipFinanceEquilibrium.entrepreneurResidual

/-- Ownership-financed projects funded at allocation share `α`. -/
noncomputable def ownProjects (m : CompetitiveMarket) (α : ℝ) : ℝ :=
  allocOwn m α / m.capitalNeed

#print axioms CompetitiveOwnershipFinanceEquilibrium.ownProjects

/-- Fixed-claim-financed projects funded at allocation share `α`. -/
noncomputable def fixedProjects (m : CompetitiveMarket) (α : ℝ) : ℝ :=
  allocFixed m α / m.capitalNeed

#print axioms CompetitiveOwnershipFinanceEquilibrium.fixedProjects

/-- Ownership financing is viable when net ownership return covers the
outside return and the share of payoff covers capital grown at it. -/
def OwnViable (m : CompetitiveMarket) : Prop :=
  m.outsideReturn ≤ netOwn m ∧
  m.capitalNeed * (1 + m.outsideReturn) ≤ sharePayoff m m.ownershipShare

#print axioms CompetitiveOwnershipFinanceEquilibrium.OwnViable

/-- Competitive equilibrium of the restricted class at allocation `α`,
fee `f`, count `n`: feasible allocation, positive entry, zero excess,
saver-optimal portfolio. -/
def IsCompetitiveEq (m : CompetitiveMarket) (α : ℝ) (f : ℝ) (n : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ 0 < n ∧ excess m f n = 0 ∧
  ∀ β : ℝ, 0 ≤ β → β ≤ 1 → portfolioReturn m β ≤ portfolioReturn m α

#print axioms CompetitiveOwnershipFinanceEquilibrium.IsCompetitiveEq

/-- **Allocation exhaustion and one-for-one crowding.** A feasible share
places non-negative amounts in each instrument exhausting the pool;
raising the ownership share moves exactly that share of the pool out of
fixed-claim funding into ownership funding. -/
theorem allocation_exhaustion_and_crowding {m : CompetitiveMarket}
    (hS : 0 < m.savingsPool) :
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ allocOwn m α ∧ 0 ≤ allocFixed m α ∧
      allocOwn m α + allocFixed m α = m.savingsPool ∧
      allocOwn m α ≤ m.savingsPool ∧ allocFixed m α ≤ m.savingsPool) ∧
    (∀ α : ℝ, ∀ δ : ℝ, allocOwn m (α + δ) - allocOwn m α = δ * m.savingsPool ∧
      allocFixed m (α + δ) - allocFixed m α = -δ * m.savingsPool ∧
      (allocOwn m (α + δ) - allocOwn m α) +
        (allocFixed m (α + δ) - allocFixed m α) = 0) ∧
    allocOwn m 0 = 0 ∧ allocFixed m 0 = m.savingsPool ∧
    allocOwn m 1 = m.savingsPool ∧ allocFixed m 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα0 hα1
    unfold allocOwn allocFixed
    refine ⟨mul_nonneg hα0 hS.le, mul_nonneg (by linarith) hS.le, by ring, ?_, ?_⟩
    · have h := mul_le_mul_of_nonneg_right hα1 hS.le
      simpa using h
    · have h : (1 - α) * m.savingsPool ≤ 1 * m.savingsPool :=
        mul_le_mul_of_nonneg_right (by linarith) hS.le
      simpa using h
  · intro α δ
    unfold allocOwn allocFixed
    exact ⟨by ring, by ring, by ring⟩
  · unfold allocOwn; ring
  · unfold allocFixed; ring
  · unfold allocOwn; ring
  · unfold allocFixed; ring

#print axioms CompetitiveOwnershipFinanceEquilibrium.allocation_exhaustion_and_crowding

/-- **Saver returns and the portfolio.** Net returns are gross minus fee;
the portfolio return is the weighted average, between the two net returns
at a feasible allocation, rising in the ownership share exactly when
ownership net return dominates. -/
theorem saver_returns_and_portfolio {m : CompetitiveMarket} :
    netOwn m = m.ownershipReturn - m.ownershipFee ∧
    netFixed m = m.fixedReturn - m.fixedFee ∧
    (∀ α : ℝ, portfolioReturn m α = netFixed m + α * (netOwn m - netFixed m)) ∧
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      min (netOwn m) (netFixed m) ≤ portfolioReturn m α ∧
      portfolioReturn m α ≤ max (netOwn m) (netFixed m)) ∧
    (∀ α : ℝ, ∀ β : ℝ, α < β → netFixed m < netOwn m →
      portfolioReturn m α < portfolioReturn m β) ∧
    (∀ α : ℝ, ∀ β : ℝ, α < β → netOwn m < netFixed m →
      portfolioReturn m β < portfolioReturn m α) ∧
    (netOwn m = netFixed m → ∀ α : ℝ, portfolioReturn m α = netOwn m) := by
  have hform : ∀ α : ℝ, portfolioReturn m α
      = netFixed m + α * (netOwn m - netFixed m) := by
    intro α; unfold portfolioReturn; ring
  refine ⟨rfl, rfl, hform, ?_, ?_, ?_, ?_⟩
  · intro α hα0 hα1
    rw [hform α]
    constructor
    · rcases le_total (netOwn m) (netFixed m) with h | h
      · rw [min_eq_left h]
        have h1 : 0 ≤ (1 - α) * (netFixed m - netOwn m) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      · rw [min_eq_right h]
        have h1 : 0 ≤ α * (netOwn m - netFixed m) := mul_nonneg hα0 (by linarith)
        linarith
    · rcases le_total (netOwn m) (netFixed m) with h | h
      · rw [max_eq_right h]
        have h1 : α * (netOwn m - netFixed m) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hα0 (by linarith)
        linarith
      · rw [max_eq_left h]
        have h1 : 0 ≤ (1 - α) * (netOwn m - netFixed m) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
  · intro α β hαβ hdom
    rw [hform α, hform β]
    have h := mul_lt_mul_of_pos_right hαβ
      (show 0 < netOwn m - netFixed m by linarith)
    linarith
  · intro α β hαβ hdom
    rw [hform α, hform β]
    have h : β * (netOwn m - netFixed m) < α * (netOwn m - netFixed m) :=
      mul_lt_mul_of_neg_right hαβ (show netOwn m - netFixed m < 0 by linarith)
    linarith
  · intro heq α
    rw [hform α, heq]; ring

#print axioms CompetitiveOwnershipFinanceEquilibrium.saver_returns_and_portfolio

/-- **Fee and share competition.** Excess is the fee margin on the pool
minus entry costs; a fee above the zero-profit fee profits, below it
loses, so undercutting toward the boundary pays savers more while still
profiting. A larger share pays savers more, leaves the entrepreneur less,
exhausts payoff with the residual, and equals a fee cut of the share
increase times the payoff. -/
theorem fee_and_share_competition {m : CompetitiveMarket}
    (hS : 0 < m.savingsPool) (hP : 0 < m.projectPayoff) :
    (∀ f : ℝ, ∀ n : ℝ, excess m f n = (f - zeroProfitFee m n) * m.savingsPool) ∧
    (∀ f : ℝ, ∀ n : ℝ, zeroProfitFee m n < f → 0 < excess m f n) ∧
    (∀ f : ℝ, ∀ n : ℝ, f < zeroProfitFee m n → excess m f n < 0) ∧
    (∀ f₁ : ℝ, ∀ f₂ : ℝ, ∀ n : ℝ, zeroProfitFee m n < f₂ → f₂ < f₁ →
      0 < excess m f₂ n ∧ m.ownershipReturn - f₁ < m.ownershipReturn - f₂) ∧
    (∀ σ : ℝ, sharePayoff m σ + entrepreneurResidual m σ = m.projectPayoff) ∧
    (∀ σ : ℝ, ∀ τ : ℝ, σ < τ → sharePayoff m σ < sharePayoff m τ ∧
      entrepreneurResidual m τ < entrepreneurResidual m σ) ∧
    (∀ σ : ℝ, ∀ τ : ℝ, ∀ fee : ℝ, sharePayoff m τ - fee =
      sharePayoff m σ - (fee - (τ - σ) * m.projectPayoff)) ∧
    (∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → 0 ≤ sharePayoff m σ ∧
      sharePayoff m σ ≤ m.projectPayoff ∧ 0 ≤ entrepreneurResidual m σ) := by
  have hSne : m.savingsPool ≠ 0 := hS.ne'
  have hid : ∀ f : ℝ, ∀ n : ℝ,
      excess m f n = (f - zeroProfitFee m n) * m.savingsPool := by
    intro f n; unfold excess zeroProfitFee; field_simp; ring
  refine ⟨hid, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f n hf; rw [hid f n]; exact mul_pos (by linarith) hS
  · intro f n hf; rw [hid f n]; exact mul_neg_of_neg_of_pos (by linarith) hS
  · intro f₁ f₂ n hf₂ hf₁₂
    refine ⟨?_, by linarith⟩
    rw [hid f₂ n]; exact mul_pos (by linarith) hS
  · intro σ; unfold sharePayoff entrepreneurResidual; ring
  · intro σ τ hστ
    unfold sharePayoff entrepreneurResidual
    exact ⟨mul_lt_mul_of_pos_right hστ hP,
      mul_lt_mul_of_pos_right (by linarith) hP⟩
  · intro σ τ fee; unfold sharePayoff; ring
  · intro σ hσ0 hσ1
    unfold sharePayoff entrepreneurResidual
    refine ⟨mul_nonneg hσ0 hP.le, ?_, mul_nonneg (by linarith) hP.le⟩
    have h := mul_le_mul_of_nonneg_right hσ1 hP.le
    simpa using h

#print axioms CompetitiveOwnershipFinanceEquilibrium.fee_and_share_competition

/-- **Free entry and the zero-profit boundary.** The zero-profit fee earns
exactly zero excess; excess falls strictly with entry; at a fee above
marginal cost the zero-profit count is positive and unique, excess
positive below it and negative above it. -/
theorem free_entry_zero_profit {m : CompetitiveMarket}
    (hS : 0 < m.savingsPool) (hF : 0 < m.entryCost) :
    (∀ n : ℝ, excess m (zeroProfitFee m n) n = 0) ∧
    (∀ f : ℝ, ∀ n₁ : ℝ, ∀ n₂ : ℝ, n₁ < n₂ → excess m f n₂ < excess m f n₁) ∧
    (∀ f : ℝ, ∀ n : ℝ, excess m f n = 0 → n = zeroProfitCount m f) ∧
    (∀ f : ℝ, m.unitCost < f → 0 < zeroProfitCount m f ∧
      excess m f (zeroProfitCount m f) = 0 ∧
      (∀ n : ℝ, n < zeroProfitCount m f → 0 < excess m f n) ∧
      (∀ n : ℝ, zeroProfitCount m f < n → excess m f n < 0)) := by
  have hcount : ∀ f : ℝ, ∀ n : ℝ, excess m f n = 0 → n = zeroProfitCount m f := by
    intro f n hn
    unfold excess at hn
    unfold zeroProfitCount
    have h : n * m.entryCost = (f - m.unitCost) * m.savingsPool := by linarith
    rw [← h]
    have hFne : m.entryCost ≠ 0 := hF.ne'
    field_simp
  refine ⟨?_, ?_, hcount, ?_⟩
  · intro n
    unfold excess zeroProfitFee
    have hSne : m.savingsPool ≠ 0 := hS.ne'
    field_simp; ring
  · intro f n₁ n₂ hn
    unfold excess
    have h := mul_lt_mul_of_pos_right hn hF
    linarith
  · intro f hf
    have hpos : 0 < zeroProfitCount m f := by
      unfold zeroProfitCount
      exact div_pos (mul_pos (by linarith) hS) hF
    have hzero : excess m f (zeroProfitCount m f) = 0 := by
      unfold excess zeroProfitCount
      have hFne : m.entryCost ≠ 0 := hF.ne'
      field_simp; ring
    have hkey : zeroProfitCount m f * m.entryCost
        = (f - m.unitCost) * m.savingsPool := by
      unfold zeroProfitCount
      exact div_mul_cancel₀ _ hF.ne'
    refine ⟨hpos, hzero, ?_, ?_⟩
    · intro n hn
      unfold excess
      have h := mul_lt_mul_of_pos_right hn hF
      linarith
    · intro n hn
      unfold excess
      have h := mul_lt_mul_of_pos_right hn hF
      linarith

#print axioms CompetitiveOwnershipFinanceEquilibrium.free_entry_zero_profit

/-- **Equilibrium existence and restricted uniqueness.** At any fee above
marginal cost a competitive equilibrium exists; its count is the unique
zero-profit count, its allocation the ownership corner when ownership net
return dominates, the fixed corner when dominated. Uniqueness is for this
restricted class only. -/
theorem equilibrium_existence_uniqueness_restricted {m : CompetitiveMarket}
    (hS : 0 < m.savingsPool) (hF : 0 < m.entryCost) :
    (∀ f : ℝ, m.unitCost < f → ∃ α : ℝ, ∃ n : ℝ, IsCompetitiveEq m α f n ∧
      n = zeroProfitCount m f ∧ (netFixed m < netOwn m → α = 1) ∧
      (netOwn m < netFixed m → α = 0)) ∧
    (∀ f : ℝ, ∀ α₁ : ℝ, ∀ n₁ : ℝ, ∀ α₂ : ℝ, ∀ n₂ : ℝ,
      IsCompetitiveEq m α₁ f n₁ → IsCompetitiveEq m α₂ f n₂ → n₁ = n₂) ∧
    (∀ f : ℝ, ∀ α : ℝ, ∀ n : ℝ, IsCompetitiveEq m α f n →
      netFixed m < netOwn m → α = 1) ∧
    (∀ f : ℝ, ∀ α : ℝ, ∀ n : ℝ, IsCompetitiveEq m α f n →
      netOwn m < netFixed m → α = 0) := by
  have hform : ∀ α : ℝ, portfolioReturn m α
      = netFixed m + α * (netOwn m - netFixed m) := by
    intro α; unfold portfolioReturn; ring
  have hcornerOwn : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → netFixed m < netOwn m →
      (∀ β : ℝ, 0 ≤ β → β ≤ 1 → portfolioReturn m β ≤ portfolioReturn m α) →
      α = 1 := by
    intro α hα0 hα1 hdom hopt
    by_contra hα
    have hlt : α < 1 := lt_of_le_of_ne hα1 hα
    have h := hopt 1 zero_le_one le_rfl
    rw [hform 1, hform α] at h
    have hpos : 0 < (1 - α) * (netOwn m - netFixed m) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hcornerFixed : ∀ α : ℝ, 0 ≤ α → α ≤ 1 → netOwn m < netFixed m →
      (∀ β : ℝ, 0 ≤ β → β ≤ 1 → portfolioReturn m β ≤ portfolioReturn m α) →
      α = 0 := by
    intro α hα0 hα1 hdom hopt
    by_contra hα
    have hposα : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    have h := hopt 0 le_rfl zero_le_one
    rw [hform 0, hform α] at h
    have hpos : 0 < α * (netFixed m - netOwn m) := mul_pos hposα (by linarith)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    have hentry := free_entry_zero_profit (m := m) hS hF
    obtain ⟨hpos, hzero, -, -⟩ := hentry.2.2.2 f hf
    rcases le_total (netFixed m) (netOwn m) with hdom | hdom
    · refine ⟨1, zeroProfitCount m f, ⟨zero_le_one, le_rfl, hpos, hzero, ?_⟩,
        rfl, fun _ => rfl, ?_⟩
      · intro β hβ0 hβ1
        rw [hform β, hform 1]
        have h1 : β * (netOwn m - netFixed m) ≤ 1 * (netOwn m - netFixed m) :=
          mul_le_mul_of_nonneg_right hβ1 (by linarith)
        linarith
      · intro hlt; linarith
    · refine ⟨0, zeroProfitCount m f, ⟨le_rfl, zero_le_one, hpos, hzero, ?_⟩,
        rfl, ?_, fun _ => rfl⟩
      · intro β hβ0 hβ1
        rw [hform β, hform 0]
        have h1 : β * (netOwn m - netFixed m) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hβ0 (by linarith)
        simp only [zero_mul, add_zero]
        linarith
      · intro hlt; linarith
  · intro f α₁ n₁ α₂ n₂ h₁ h₂
    have hentry := free_entry_zero_profit (m := m) hS hF
    have e₁ := hentry.2.2.1 f n₁ h₁.2.2.2.1
    have e₂ := hentry.2.2.1 f n₂ h₂.2.2.2.1
    rw [e₁, e₂]
  · intro f α n hEq hdom
    exact hcornerOwn α hEq.1 hEq.2.1 hdom hEq.2.2.2.2
  · intro f α n hEq hdom
    exact hcornerFixed α hEq.1 hEq.2.1 hdom hEq.2.2.2.2

#print axioms CompetitiveOwnershipFinanceEquilibrium.equilibrium_existence_uniqueness_restricted

/-- Witness market: pool `1000`, project return `1 / 5`, ownership return
`3 / 25`, fixed return `2 / 25`, fees `1 / 100` and `1 / 200`, costs
`3 / 100` and `1 / 100`, default loss `1 / 25`, entry cost `1`, marginal
cost `1 / 200`, reserve rate `1 / 200`, outside return `1 / 20`, share
`1 / 4`, payoff `560`, capital need `100`. Ownership is efficient here. -/
noncomputable def witnessMarket : CompetitiveMarket where
  savingsPool := 1000
  projectReturn := 1 / 5
  ownershipReturn := 3 / 25
  fixedReturn := 2 / 25
  ownershipFee := 1 / 100
  fixedFee := 1 / 200
  ownershipCost := 3 / 100
  fixedCost := 1 / 100
  defaultLoss := 1 / 25
  entryCost := 1
  unitCost := 1 / 200
  reserveRate := 1 / 200
  outsideReturn := 1 / 20
  ownershipShare := 1 / 4
  projectPayoff := 560
  capitalNeed := 100

#print axioms CompetitiveOwnershipFinanceEquilibrium.witnessMarket

/-- Inferior-region market: ownership cost `1 / 20`, no default loss, so
the fixed claim is the efficient instrument. -/
noncomputable def inferiorMarket : CompetitiveMarket where
  savingsPool := 1000
  projectReturn := 1 / 5
  ownershipReturn := 3 / 25
  fixedReturn := 2 / 25
  ownershipFee := 1 / 100
  fixedFee := 1 / 200
  ownershipCost := 1 / 20
  fixedCost := 1 / 100
  defaultLoss := 0
  entryCost := 1
  unitCost := 1 / 200
  reserveRate := 1 / 200
  outsideReturn := 1 / 20
  ownershipShare := 1 / 4
  projectPayoff := 560
  capitalNeed := 100

#print axioms CompetitiveOwnershipFinanceEquilibrium.inferiorMarket

/-- Tie market: fixed gross return `23 / 200`, so both net saver returns
equal `11 / 100` and every allocation is saver-optimal. -/
noncomputable def tieMarket : CompetitiveMarket where
  savingsPool := 1000
  projectReturn := 1 / 5
  ownershipReturn := 3 / 25
  fixedReturn := 23 / 200
  ownershipFee := 1 / 100
  fixedFee := 1 / 200
  ownershipCost := 3 / 100
  fixedCost := 1 / 100
  defaultLoss := 1 / 25
  entryCost := 1
  unitCost := 1 / 200
  reserveRate := 1 / 200
  outsideReturn := 1 / 20
  ownershipShare := 1 / 4
  projectPayoff := 560
  capitalNeed := 100

#print axioms CompetitiveOwnershipFinanceEquilibrium.tieMarket

/-- **Efficiency is regime-dependent, both regions inhabited.** Ownership
surplus exceeds fixed surplus exactly when ownership cost is below fixed
cost plus default loss, falls short exactly when above, and the witness
and inferior markets realise the two strict regions. -/
theorem efficiency_regions_both_ways {m : CompetitiveMarket} :
    surplusOwn m - surplusFixed m
      = m.fixedCost + m.defaultLoss - m.ownershipCost ∧
    (surplusFixed m < surplusOwn m ↔
      m.ownershipCost < m.fixedCost + m.defaultLoss) ∧
    (surplusOwn m < surplusFixed m ↔
      m.fixedCost + m.defaultLoss < m.ownershipCost) ∧
    (surplusOwn m = surplusFixed m ↔
      m.ownershipCost = m.fixedCost + m.defaultLoss) ∧
    surplusOwn witnessMarket = 17 / 100 ∧ surplusFixed witnessMarket = 3 / 20 ∧
    surplusFixed witnessMarket < surplusOwn witnessMarket ∧
    surplusOwn inferiorMarket = 3 / 20 ∧ surplusFixed inferiorMarket = 19 / 100 ∧
    surplusOwn inferiorMarket < surplusFixed inferiorMarket := by
  unfold surplusOwn surplusFixed
  refine ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessMarket, inferiorMarket]

#print axioms CompetitiveOwnershipFinanceEquilibrium.efficiency_regions_both_ways

/-- **Welfare corners and ties.** Welfare is linear in the allocation,
maximised at the ownership corner when ownership is more efficient, at
the fixed corner when less; an interior optimum forces equal surpluses,
and at equal surpluses every allocation yields the same welfare. -/
theorem welfare_corner_and_ties {m : CompetitiveMarket} (hS : 0 < m.savingsPool) :
    (∀ α : ℝ, welfare m α = m.savingsPool *
      (surplusFixed m + α * (surplusOwn m - surplusFixed m))) ∧
    welfare m 1 = m.savingsPool * surplusOwn m ∧
    welfare m 0 = m.savingsPool * surplusFixed m ∧
    (surplusFixed m < surplusOwn m → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      welfare m α ≤ welfare m 1 ∧ (welfare m α = welfare m 1 → α = 1)) ∧
    (surplusOwn m < surplusFixed m → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      welfare m α ≤ welfare m 0 ∧ (welfare m α = welfare m 0 → α = 0)) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      (∀ β : ℝ, 0 ≤ β → β ≤ 1 → welfare m β ≤ welfare m α) →
      surplusOwn m = surplusFixed m) ∧
    (surplusOwn m = surplusFixed m →
      ∀ α : ℝ, welfare m α = m.savingsPool * surplusOwn m) := by
  have hform : ∀ α : ℝ, welfare m α = m.savingsPool *
      (surplusFixed m + α * (surplusOwn m - surplusFixed m)) := by
    intro α; unfold welfare; ring
  refine ⟨hform, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hform 1]; ring
  · rw [hform 0]; ring
  · intro hdom α hα0 hα1
    rw [hform α, hform 1]
    have hdiff : m.savingsPool *
          (surplusFixed m + α * (surplusOwn m - surplusFixed m)) ≤
        m.savingsPool *
          (surplusFixed m + 1 * (surplusOwn m - surplusFixed m)) := by
      apply mul_le_mul_of_nonneg_left _ hS.le
      have h1 : α * (surplusOwn m - surplusFixed m)
          ≤ 1 * (surplusOwn m - surplusFixed m) :=
        mul_le_mul_of_nonneg_right hα1 (by linarith)
      linarith
    refine ⟨hdiff, ?_⟩
    intro heq
    by_contra hα
    have hlt : α < 1 := lt_of_le_of_ne hα1 hα
    have hpos : 0 < m.savingsPool *
        ((1 - α) * (surplusOwn m - surplusFixed m)) :=
      mul_pos hS (mul_pos (by linarith) (by linarith))
    have h3 : m.savingsPool *
        ((1 - α) * (surplusOwn m - surplusFixed m)) = 0 := by
      linear_combination -heq
    linarith
  · intro hdom α hα0 hα1
    rw [hform α, hform 0]
    have hdiff : m.savingsPool *
          (surplusFixed m + α * (surplusOwn m - surplusFixed m)) ≤
        m.savingsPool *
          (surplusFixed m + 0 * (surplusOwn m - surplusFixed m)) := by
      apply mul_le_mul_of_nonneg_left _ hS.le
      have h1 : α * (surplusOwn m - surplusFixed m) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hα0 (by linarith)
      simp only [zero_mul, add_zero]
      linarith
    refine ⟨hdiff, ?_⟩
    intro heq
    by_contra hα
    have hposα : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hα)
    have hpos : 0 < m.savingsPool * (α * (surplusFixed m - surplusOwn m)) :=
      mul_pos hS (mul_pos hposα (by linarith))
    have h3 : m.savingsPool * (α * (surplusFixed m - surplusOwn m)) = 0 := by
      linear_combination -heq
    linarith
  · intro α hα0 hα1 hopt
    rcases lt_trichotomy (surplusOwn m) (surplusFixed m) with h | h | h
    · have h0 := hopt 0 le_rfl zero_le_one
      rw [hform 0, hform α] at h0
      have hpos : 0 < m.savingsPool * (α * (surplusFixed m - surplusOwn m)) :=
        mul_pos hS (mul_pos hα0 (by linarith))
      nlinarith
    · exact h
    · have h1 := hopt 1 zero_le_one le_rfl
      rw [hform 1, hform α] at h1
      have hpos : 0 < m.savingsPool *
          ((1 - α) * (surplusOwn m - surplusFixed m)) :=
        mul_pos hS (mul_pos (by linarith) (by linarith))
      nlinarith
  · intro heq α
    rw [hform α, heq]; ring

#print axioms CompetitiveOwnershipFinanceEquilibrium.welfare_corner_and_ties

/-- **Viability: fee ceiling and share floor.** Ownership financing is
viable exactly when its fee is at most gross return minus outside return
and its share at least capital grown at the outside return over payoff.
Above the ceiling savers take the outside option however efficient the
instrument; below the floor the share does not repay capital. -/
theorem viability_conditions {m : CompetitiveMarket} (hP : 0 < m.projectPayoff) :
    (OwnViable m ↔ m.ownershipFee ≤ m.ownershipReturn - m.outsideReturn ∧
      m.capitalNeed * (1 + m.outsideReturn) / m.projectPayoff
        ≤ m.ownershipShare) ∧
    (m.ownershipReturn - m.outsideReturn < m.ownershipFee →
      netOwn m < m.outsideReturn ∧ ¬ OwnViable m) ∧
    (m.ownershipShare < m.capitalNeed * (1 + m.outsideReturn) / m.projectPayoff →
      sharePayoff m m.ownershipShare
        < m.capitalNeed * (1 + m.outsideReturn) ∧ ¬ OwnViable m) := by
  have hshare : m.capitalNeed * (1 + m.outsideReturn) / m.projectPayoff
        ≤ m.ownershipShare ↔
      m.capitalNeed * (1 + m.outsideReturn)
        ≤ sharePayoff m m.ownershipShare := by
    unfold sharePayoff
    rw [div_le_iff₀ hP]
  refine ⟨?_, ?_, ?_⟩
  · unfold OwnViable netOwn
    constructor
    · intro h; exact ⟨by linarith [h.1], hshare.mpr h.2⟩
    · intro h; exact ⟨by linarith [h.1], hshare.mp h.2⟩
  · intro hfee
    have hnet : netOwn m < m.outsideReturn := by unfold netOwn; linarith
    exact ⟨hnet, fun hv => by linarith [hv.1]⟩
  · intro hσ
    have hpay : sharePayoff m m.ownershipShare
        < m.capitalNeed * (1 + m.outsideReturn) := by
      unfold sharePayoff
      have h := mul_lt_mul_of_pos_right hσ hP
      rw [div_mul_cancel₀ _ hP.ne'] at h
      linarith
    exact ⟨hpay, fun hv => by linarith [hv.2]⟩

#print axioms CompetitiveOwnershipFinanceEquilibrium.viability_conditions

/-- **Crowding out in project space.** Funded projects are allocation over
capital need; a higher ownership share funds more ownership projects and
fewer fixed-claim projects, total projects are pool over capital need,
and capital demand above the pool cannot be funded. -/
theorem crowding_out_projects {m : CompetitiveMarket}
    (hS : 0 < m.savingsPool) (hK : 0 < m.capitalNeed) :
    (∀ α : ℝ, ownProjects m α + fixedProjects m α
      = m.savingsPool / m.capitalNeed) ∧
    (∀ α : ℝ, ∀ β : ℝ, α < β → ownProjects m α < ownProjects m β ∧
      fixedProjects m β < fixedProjects m α ∧
      ownProjects m β - ownProjects m α
        = (β - α) * m.savingsPool / m.capitalNeed ∧
      fixedProjects m α - fixedProjects m β
        = (β - α) * m.savingsPool / m.capitalNeed) ∧
    (∀ D : ℝ, m.savingsPool < D → ∀ α : ℝ,
      allocOwn m α + allocFixed m α < D ∧
      0 < D - (allocOwn m α + allocFixed m α)) ∧
    ownProjects m 1 = m.savingsPool / m.capitalNeed ∧ fixedProjects m 1 = 0 ∧
    ownProjects m 0 = 0 ∧ fixedProjects m 0 = m.savingsPool / m.capitalNeed := by
  have halloc : ∀ α : ℝ, allocOwn m α + allocFixed m α = m.savingsPool := by
    intro α; unfold allocOwn allocFixed; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    unfold ownProjects fixedProjects
    rw [← add_div, halloc α]
  · intro α β hαβ
    unfold ownProjects fixedProjects allocOwn allocFixed
    have hKne : m.capitalNeed ≠ 0 := hK.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (div_lt_div_iff_of_pos_right hK).mpr (mul_lt_mul_of_pos_right hαβ hS)
    · exact (div_lt_div_iff_of_pos_right hK).mpr
        (mul_lt_mul_of_pos_right (by linarith) hS)
    · field_simp <;> ring
    · field_simp <;> ring
  · intro D hD α
    rw [halloc α]
    exact ⟨hD, by linarith⟩
  · unfold ownProjects allocOwn
    have hKne : m.capitalNeed ≠ 0 := hK.ne'
    field_simp
  · unfold fixedProjects allocFixed; simp
  · unfold ownProjects allocOwn; simp
  · unfold fixedProjects allocFixed
    have hKne : m.capitalNeed ≠ 0 := hK.ne'
    field_simp
    norm_num

#print axioms CompetitiveOwnershipFinanceEquilibrium.crowding_out_projects

/-- **Reserve funding under competition.** The requirement is the reserve
rate on the pool; excess at the zero-profit fee funds none of it; excess
covers the reserve exactly at or above marginal cost plus entry costs and
reserve requirement over the pool. -/
theorem reserve_under_competition {m : CompetitiveMarket} (hS : 0 < m.savingsPool) :
    reserveRequirement m = m.reserveRate * m.savingsPool ∧
    (∀ n : ℝ, excess m (zeroProfitFee m n) n = 0) ∧
    (∀ f : ℝ, ∀ n : ℝ, reserveRequirement m ≤ excess m f n ↔
      m.unitCost + (n * m.entryCost + reserveRequirement m) / m.savingsPool ≤ f) ∧
    (∀ n : ℝ, excess m (m.unitCost +
        (n * m.entryCost + reserveRequirement m) / m.savingsPool) n
      = reserveRequirement m) := by
  have hSne : m.savingsPool ≠ 0 := hS.ne'
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro n; unfold excess zeroProfitFee; field_simp; ring
  · intro f n
    have h1 : (m.unitCost +
          (n * m.entryCost + reserveRequirement m) / m.savingsPool) *
          m.savingsPool
        = m.unitCost * m.savingsPool + (n * m.entryCost + reserveRequirement m) := by
      field_simp
    constructor
    · intro h
      unfold excess at h
      have h2 : (m.unitCost +
            (n * m.entryCost + reserveRequirement m) / m.savingsPool) *
            m.savingsPool ≤ f * m.savingsPool := by
        rw [h1]; nlinarith
      exact le_of_mul_le_mul_right h2 hS
    · intro h
      have h2 := mul_le_mul_of_nonneg_right h hS.le
      rw [h1] at h2
      unfold excess
      nlinarith
  · intro n; unfold excess; field_simp; ring

#print axioms CompetitiveOwnershipFinanceEquilibrium.reserve_under_competition

/-- **NEGATIVE: no general ranking of ownership against debt.** Ownership
surplus is neither at least nor at most fixed-claim surplus in every
market: the inferior market refutes the first universal, the witness
market the second. Efficiency is decided by real costs and default loss,
not by the contract label. -/
theorem no_general_ranking_NEGATIVE :
    ¬ (∀ m : CompetitiveMarket, surplusFixed m ≤ surplusOwn m) ∧
    ¬ (∀ m : CompetitiveMarket, surplusOwn m ≤ surplusFixed m) ∧
    surplusOwn inferiorMarket < surplusFixed inferiorMarket ∧
    surplusFixed witnessMarket < surplusOwn witnessMarket := by
  have hregions := efficiency_regions_both_ways (m := witnessMarket)
  refine ⟨?_, ?_, hregions.2.2.2.2.2.2.2.2.2, hregions.2.2.2.2.2.2.1⟩
  · intro h
    have hle := h inferiorMarket
    have hlt := hregions.2.2.2.2.2.2.2.2.2
    linarith
  · intro h
    have hle := h witnessMarket
    have hlt := hregions.2.2.2.2.2.2.1
    linarith

#print axioms CompetitiveOwnershipFinanceEquilibrium.no_general_ranking_NEGATIVE

/-- **NEGATIVE: competition dissipates the protection reserve.** At any
zero-profit fee, and at any equilibrium of the restricted class, excess is
exactly zero; a positive reserve requirement is unfunded from excess by
its whole amount. Funding it requires a fee strictly above the
zero-profit fee. -/
theorem competition_dissipates_reserve_NEGATIVE {m : CompetitiveMarket}
    (hS : 0 < m.savingsPool) (hR : 0 < m.reserveRate) :
    0 < reserveRequirement m ∧
    (∀ n : ℝ, excess m (zeroProfitFee m n) n = 0 ∧
      excess m (zeroProfitFee m n) n < reserveRequirement m ∧
      reserveRequirement m - excess m (zeroProfitFee m n) n
        = reserveRequirement m ∧
      0 < reserveRequirement m - excess m (zeroProfitFee m n) n) ∧
    (∀ α : ℝ, ∀ f : ℝ, ∀ n : ℝ, IsCompetitiveEq m α f n →
      excess m f n < reserveRequirement m ∧
      zeroProfitFee m n < m.unitCost +
        (n * m.entryCost + reserveRequirement m) / m.savingsPool) := by
  have hreq : 0 < reserveRequirement m := by
    unfold reserveRequirement; exact mul_pos hR hS
  have hzero : ∀ n : ℝ, excess m (zeroProfitFee m n) n = 0 := by
    intro n
    unfold excess zeroProfitFee
    have hSne : m.savingsPool ≠ 0 := hS.ne'
    field_simp; ring
  refine ⟨hreq, ?_, ?_⟩
  · intro n
    rw [hzero n]
    exact ⟨rfl, hreq, by ring, by simpa using hreq⟩
  · intro α f n hEq
    refine ⟨by rw [hEq.2.2.2.1]; exact hreq, ?_⟩
    unfold zeroProfitFee
    have hdiv : 0 < reserveRequirement m / m.savingsPool := div_pos hreq hS
    have hsplit : (n * m.entryCost + reserveRequirement m) / m.savingsPool
        = n * m.entryCost / m.savingsPool
          + reserveRequirement m / m.savingsPool := by rw [add_div]
    rw [hsplit]; linarith

#print axioms CompetitiveOwnershipFinanceEquilibrium.competition_dissipates_reserve_NEGATIVE

/-- **NEGATIVE: entry destroys incumbent viability, and ties do not pin
the allocation.** Excess is strictly positive below the zero-profit count
and strictly negative above it, so entry past the boundary makes
incumbents unviable who were viable before it, as in Stage 1157. At tied
net returns every feasible allocation is saver-optimal at the same
portfolio return: equilibrium pins the return and the count, not the mix. -/
theorem entry_destroys_incumbent_NEGATIVE {m : CompetitiveMarket}
    (hS : 0 < m.savingsPool) (hF : 0 < m.entryCost) :
    (∀ f : ℝ, m.unitCost < f → ∀ n₁ : ℝ, ∀ n₂ : ℝ,
      n₁ < zeroProfitCount m f → zeroProfitCount m f < n₂ →
      0 < excess m f n₁ ∧ excess m f n₂ < 0 ∧ excess m f n₂ < excess m f n₁) ∧
    (netOwn m = netFixed m → ∀ α : ℝ, ∀ β : ℝ, 0 ≤ α → α ≤ 1 →
      0 ≤ β → β ≤ 1 → portfolioReturn m α = portfolioReturn m β ∧
      portfolioReturn m β ≤ portfolioReturn m α) ∧
    netOwn tieMarket = 11 / 100 ∧ netFixed tieMarket = 11 / 100 ∧
    portfolioReturn tieMarket 0 = 11 / 100 ∧ portfolioReturn tieMarket (1 / 2) = 11 / 100 ∧
    portfolioReturn tieMarket 1 = 11 / 100 := by
  have hentry := free_entry_zero_profit (m := m) hS hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf n₁ n₂ hn₁ hn₂
    obtain ⟨-, -, hbelow, habove⟩ := hentry.2.2.2 f hf
    have hdec := hentry.2.1 f n₁ n₂ (by linarith)
    exact ⟨hbelow n₁ hn₁, habove n₂ hn₂, hdec⟩
  · intro htie α β hα0 hα1 hβ0 hβ1
    have hport := saver_returns_and_portfolio (m := m)
    have eα := hport.2.2.2.2.2.2 htie α
    have eβ := hport.2.2.2.2.2.2 htie β
    rw [eα, eβ]
    exact ⟨rfl, le_rfl⟩
  · norm_num [tieMarket, netOwn]
  · norm_num [tieMarket, netFixed]
  · norm_num [tieMarket, portfolioReturn, netOwn, netFixed]
  · norm_num [tieMarket, portfolioReturn, netOwn, netFixed]
  · norm_num [tieMarket, portfolioReturn, netOwn, netFixed]

#print axioms CompetitiveOwnershipFinanceEquilibrium.entry_destroys_incumbent_NEGATIVE

/-- **Headline package: Milestone 14 capstone.** With positive pool, entry
cost, payoff and reserve rate, at a fee above marginal cost: allocation
exhausts the pool with one-for-one crowding; share payoff and residual
exhaust project payoff; a competitive equilibrium exists with the unique
zero-profit count and saver-optimal corner; the efficiency ranking is
exactly the cost comparison; viability is exactly the fee ceiling and
share floor; and at equilibrium the reserve is unfunded from excess.
This joins the contract family of Stage 1382, screening and monitoring
cost of Stage 1383 and effort and enforcement cost of Stage 1384 (inside
`ownershipCost`), and intermediation and reserve of Stage 1385 --
neighbouring stages prose-cited only, not imported. -/
theorem competitive_ownership_finance_equilibrium {m : CompetitiveMarket}
    (hS : 0 < m.savingsPool) (hF : 0 < m.entryCost) (hP : 0 < m.projectPayoff)
    (hR : 0 < m.reserveRate) (f : ℝ) (hf : m.unitCost < f) :
    (∀ α : ℝ, 0 ≤ α → α ≤ 1 → allocOwn m α + allocFixed m α = m.savingsPool) ∧
    (∀ α : ℝ, ∀ δ : ℝ,
      allocFixed m (α + δ) - allocFixed m α = -δ * m.savingsPool) ∧
    (∀ σ : ℝ, sharePayoff m σ + entrepreneurResidual m σ = m.projectPayoff) ∧
    (∃ α : ℝ, ∃ n : ℝ, IsCompetitiveEq m α f n ∧ n = zeroProfitCount m f ∧
      excess m f n = 0 ∧ excess m f n < reserveRequirement m ∧
      (netFixed m < netOwn m → α = 1) ∧ (netOwn m < netFixed m → α = 0)) ∧
    (surplusFixed m < surplusOwn m ↔
      m.ownershipCost < m.fixedCost + m.defaultLoss) ∧
    (surplusOwn m < surplusFixed m ↔
      m.fixedCost + m.defaultLoss < m.ownershipCost) ∧
    (OwnViable m ↔ m.ownershipFee ≤ m.ownershipReturn - m.outsideReturn ∧
      m.capitalNeed * (1 + m.outsideReturn) / m.projectPayoff
        ≤ m.ownershipShare) ∧
    0 < reserveRequirement m := by
  have halloc := allocation_exhaustion_and_crowding (m := m) hS
  have hfee := fee_and_share_competition (m := m) hS hP
  have heq := equilibrium_existence_uniqueness_restricted (m := m) hS hF
  have heff := efficiency_regions_both_ways (m := m)
  have hvia := viability_conditions (m := m) hP
  have hres := competition_dissipates_reserve_NEGATIVE (m := m) hS hR
  obtain ⟨α, n, hEq, hn, hown, hfixed⟩ := heq.1 f hf
  refine ⟨fun α hα0 hα1 => (halloc.1 α hα0 hα1).2.2.1,
    fun α δ => (halloc.2.1 α δ).2.1, hfee.2.2.2.2.1,
    ⟨α, n, hEq, hn, hEq.2.2.2.1, ?_, hown, hfixed⟩,
    heff.2.1, heff.2.2.1, hvia.1, hres.1⟩
  rw [hEq.2.2.2.1]
  exact hres.1

#print axioms CompetitiveOwnershipFinanceEquilibrium.competitive_ownership_finance_equilibrium

/-- **Landed legs, cited whole.** Entry lowers the full-regime price and
can push an incumbent below its exit threshold, with a hysteresis band
between salvage and entry cost (Stage 1157); subscriptions cannot exceed
the saving backing them (Stage 1207); corner portfolio allocation under a
dominant return (`corner_characterisation`). -/
theorem cited_competition_legs {J ι : Type*} [Fintype J] [Fintype ι]
    [DecidableEq J] {F S : J → ℝ} {T : ℕ} {j : J}
    (hSF : S j < F j) (hT : 0 < T) {M : ℝ} (hM : 0 < M)
    {s capj : ℝ} (hs : 0 < s) (hcap : 0 < capj)
    (mk : EndogenousComputeSubscriptions.SubscriptionMarket ι)
    (hsav : ∀ i : ι, 0 ≤ mk.saving i) (halloc : ∀ i : ι, mk.alloc i ≤ 1)
    (w : ι → ℝ) (hw : ∑ i, w i = 1) (Rg Rc Fp repG repC : ℝ) :
    (∃ r : ℝ, S j / T < r ∧ r < F j / T ∧ ¬ F j / T < r ∧ ¬ r < S j / T) ∧
    M / (s + capj) < M / s ∧
    (∃ M' s' capj' ci capi thresh : ℝ, 0 < M' ∧ 0 < s' ∧ 0 < capj' ∧
      thresh ≤ (M' / s' - ci) * capi ∧ (M' / (s' + capj') - ci) * capi < thresh) ∧
    (EndogenousComputeSubscriptions.subscribed mk
        ≤ (∑ i, mk.saving i) + mk.retained ∧
      ((∑ i, mk.saving i) + mk.retained < mk.sought →
        ¬ EndogenousComputeSubscriptions.Clears mk) ∧
      (∀ g : ℝ, ∀ c : ℝ, 0 ≤ g → 0 ≤ c →
        FirmComputeInvestmentFunding.Funding (∑ i, mk.saving i) mk.retained g c →
        g + c ≤ (∑ i, mk.saving i) + mk.retained) ∧
      (∀ g : ℝ, ∀ c : ℝ, (∑ i, mk.saving i) + mk.retained < g + c →
        ¬ FirmComputeInvestmentFunding.Funding (∑ i, mk.saving i) mk.retained g c ∧
        (∑ i, w i * ((∑ j, mk.saving j) + mk.retained))
          = (∑ i, mk.saving i) + mk.retained ∧
        (∑ i, w i * ((∑ j, mk.saving j) + mk.retained)) < g + c)) ∧
    ((Rc > Rg → ∀ x : ℝ, 0 ≤ x → x ≤ Fp →
        HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp x ≤
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp 0 ∧
        (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp x =
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp 0 →
          x = 0)) ∧ (Rg > Rc → ∀ x : ℝ, 0 ≤ x → x ≤ Fp →
        HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp x ≤
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp Fp ∧
        (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp x =
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp Fp →
          x = Fp)) ∧ (Rc > Rg → repG ≤ Fp → ∀ x : ℝ, repG ≤ x → x ≤ Fp →
        HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp x ≤
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp repG ∧
        (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp x =
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp repG →
          x = repG)) ∧ (Rg > Rc → repC ≤ Fp → ∀ x : ℝ, 0 ≤ x → x ≤ Fp - repC →
        HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp x ≤
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp (Fp - repC) ∧
        (HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp x =
          HouseholdPortfolioComputeEquilibrium.portfolioValue Rg Rc Fp (Fp - repC) →
          x = Fp - repC))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ComputeOperatorEntryExit.hysteresis_band
      (F := F) (S := S) (T := T) (j := j) hSF hT
  · exact ComputeOperatorEntryExit.entry_lowers_price
      (M := M) (s := s) (capj := capj) hM hs hcap
  · exact ComputeOperatorEntryExit.entry_can_cause_exit
  · exact EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving
      (m := mk) (hsav := hsav) (halloc := halloc) (α := w) (hα := hw)
  · exact HouseholdPortfolioComputeEquilibrium.corner_characterisation
      (Rg := Rg) (Rc := Rc) (F := Fp) (repG := repG) (repC := repC)

#print axioms CompetitiveOwnershipFinanceEquilibrium.cited_competition_legs

/-- **Non-vacuity witness.** Every headline quantity at the witness
numbers, headline hypotheses discharged in the statement: ownership
efficient and dominant here, inferior in the inferior market, tied in the
tie market, zero-profit count five, reserve unfunded at the boundary. -/
theorem witness_concrete :
    0 < witnessMarket.savingsPool ∧ 0 < witnessMarket.entryCost ∧
    0 < witnessMarket.projectPayoff ∧ 0 < witnessMarket.reserveRate ∧
    witnessMarket.unitCost < witnessMarket.ownershipFee ∧
    netOwn witnessMarket = 11 / 100 ∧ netFixed witnessMarket = 3 / 40 ∧
    netFixed witnessMarket < netOwn witnessMarket ∧
    witnessMarket.outsideReturn < netOwn witnessMarket ∧
    allocOwn witnessMarket (3 / 5) = 600 ∧ allocFixed witnessMarket (3 / 5) = 400 ∧
    allocOwn witnessMarket (3 / 5) + allocFixed witnessMarket (3 / 5) = 1000 ∧
    portfolioReturn witnessMarket (3 / 5) = 12 / 125 ∧ portfolioReturn witnessMarket 1 = 11 / 100 ∧
    portfolioReturn witnessMarket 0 = 3 / 40 ∧
    surplusOwn witnessMarket = 17 / 100 ∧ surplusFixed witnessMarket = 3 / 20 ∧
    surplusFixed witnessMarket < surplusOwn witnessMarket ∧
    welfare witnessMarket (3 / 5) = 162 ∧ welfare witnessMarket 1 = 170 ∧
    welfare witnessMarket 0 = 150 ∧
    surplusOwn inferiorMarket = 3 / 20 ∧ surplusFixed inferiorMarket = 19 / 100 ∧
    surplusOwn inferiorMarket < surplusFixed inferiorMarket ∧
    welfare inferiorMarket 1 = 150 ∧ welfare inferiorMarket 0 = 190 ∧
    netOwn tieMarket = 11 / 100 ∧ netFixed tieMarket = 11 / 100 ∧
    portfolioReturn tieMarket (1 / 2) = 11 / 100 ∧
    zeroProfitCount witnessMarket witnessMarket.ownershipFee = 5 ∧
    zeroProfitFee witnessMarket 5 = 1 / 100 ∧
    excess witnessMarket witnessMarket.ownershipFee 5 = 0 ∧
    excess witnessMarket witnessMarket.ownershipFee 4 = 1 ∧
    excess witnessMarket witnessMarket.ownershipFee 6 = -1 ∧ reserveRequirement witnessMarket = 5 ∧
    reserveRequirement witnessMarket -
      excess witnessMarket witnessMarket.ownershipFee 5 = 5 ∧
    witnessMarket.unitCost + (5 * witnessMarket.entryCost +
      reserveRequirement witnessMarket) / witnessMarket.savingsPool = 3 / 200 ∧
    excess witnessMarket (3 / 200) 5 = 5 ∧
    sharePayoff witnessMarket witnessMarket.ownershipShare = 140 ∧
    entrepreneurResidual witnessMarket witnessMarket.ownershipShare = 420 ∧
    witnessMarket.capitalNeed * (1 + witnessMarket.outsideReturn) = 105 ∧
    witnessMarket.capitalNeed * (1 + witnessMarket.outsideReturn) /
      witnessMarket.projectPayoff = 3 / 16 ∧ witnessMarket.ownershipFee
      ≤ witnessMarket.ownershipReturn - witnessMarket.outsideReturn ∧
    ownProjects witnessMarket (3 / 5) = 6 ∧ fixedProjects witnessMarket (3 / 5) = 4 ∧
    ownProjects witnessMarket (3 / 5) + fixedProjects witnessMarket (3 / 5) = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessMarket, inferiorMarket, tieMarket, netOwn, netFixed,
      allocOwn, allocFixed, portfolioReturn, surplusOwn, surplusFixed, welfare,
      zeroProfitCount, zeroProfitFee, excess, reserveRequirement, sharePayoff,
      entrepreneurResidual, ownProjects, fixedProjects]

#print axioms CompetitiveOwnershipFinanceEquilibrium.witness_concrete

end CompetitiveOwnershipFinanceEquilibrium
