/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipLiquidityEfficiency
import IntegratedOwnershipEconomy
import SequentialEconomy
import ComputeFirmBudgetPath
import ComputeReserveOptimization
import VoluntaryComputeRiskPool
import NoBorrowingComputeEquilibrium
import CashLimitedIssue
import NoArbitrageIssue
import StochasticComputeSolvency
import CommonModeComputeFailures
import StochasticComputeDispatch
import UnequalPatienceComputeGE
import VotedOwnership
import StateContingentComputeClaims
import EndogenousComputeSubscriptions
import RiskAdjustedComputeEquityValuation
import MarkovStationary
import LossReserve
import ComputeEquityIssueClearing

/-!
# Compute liquidity and capital-call equilibrium (Stage 1211)

Through Stage 1210 the compute enterprise can be subscribed (Stage 1207),
valued risk-adjusted (Stage 1210), reserved against (Stage 1199) and pooled
(Stage 1198), but a dated cash need — upkeep, replacement, a shortfall state —
still has no financing leg of its own. This stage adds it: owners under a
prior commitment meet a pro-rata capital call, each payment capped by that
owner's liquid wealth in that state. The liquidity stack is reserve first,
pool payout second, capital call last; non-payment dilutes at the issue
price; and the failure states are characterised statewise, not in
expectation (Stage 1192 quantifier discipline). Liquidity is not solvency:
a pathwise-solvent project with positive Stage 1210 value can still fail at
a date for want of cash, and no call schedule, penalty or dilution threat
extracts more than owners' liquid wealth in that state.

**Supplied:** the call commitment rule (pro-rata on shares), the dated need,
owners' statewise liquid wealth, the stack ordering, the dilution issue
price, and the parameters of every cited leg. **Derived:** the clearing
criterion and exact shortfall, the liquidity equilibrium with individual
rationality, the stack criterion with the reserve/pool legs priced, dilution
accounting, the participation bound, the illiquidity failure criterion, and
the two NEGATIVE boundaries.

* `call_clears_iff_liquid`: maximal pro-rata payments (each owner pays the
  smaller of their share of the need and their liquid wealth) clear the call
  exactly when every owner's liquid wealth covers their share of the need.
  The shortfall is exactly the sum of the binding liquidity caps,
  `∑ i, max (share i * need - liquid i) 0`, statewise. An owner with no
  liquid wealth — the hand-to-mouth case of Stage 1183 — pays nothing.
* `liquidity_equilibrium_exists`: an `OwnershipEconomy` with semistrictly
  quasi-concave utilities admits a liquid ownership equilibrium
  (`liquid_ownership_equilibrium`) that is individually rational against
  autarky (`liquid_individually_rational`). Exact clearing under strict
  monotonicity is `liquid_strict_monotone_clearing`; its conclusion is a
  let-bound conjunction and is cited, not restated.
* `reserve_pool_call_stack`: the stack criterion — residual need after
  reserve and pool layers is met exactly when it fits inside capped call
  capacity. The reserve layer is sized by Stage 1199: an optimal reserve
  exists (`optimal_reserve_exists`), but an expected-cost-optimal reserve
  with positive tail mass leaves positive insolvent mass, at most `κ`, and
  fails law-solvency (`expected_cost_optimum_not_solvent`), while a
  pathwise reserve covering every state's loss leaves insolvent mass zero.
  The pool layer pays out statewise at most premiums plus pool reserve
  (Stage 1198 `Pool.hfund`): the pool is a funded layer, not a promise.
* `nonpayment_dilutes`: call payments buy new units at the issue price.
  Post-call shares sum to one, a non-paying owner with positive share is
  strictly diluted when anyone pays, and share gains and losses sum to zero
  — dilution reallocates ownership, it creates no cash. When subscriber
  cash binds, the forced issue price is the cash-limited price below the
  no-arbitrage price (`cash_short_price`), so the shortfall is issued at a
  discount to those who pay. Repeated issuance keeps shares on the simplex
  (Stage 1181 `share_dynamics`).
* `dilution_at_cash_limited_issue_price` (composition): Stage 1208
  `cash_limited_discount` gives the forced issue price, its discount
  to the no-arbitrage price and proceeds equal to subscriber cash.
  Call payments buy units at that same price. Post-call shares sum
  to one. A non-payer with positive share is strictly diluted when
  anyone pays.
* `participation_in_commitment`: owners commit ex ante exactly when the
  commitment benefit covers the state-price value of the call obligation
  (Stage 1197 `priceOf`, additive over obligation components); the pool
  participation form is Stage 1198 `participation_iff_premium_bound`. An
  uncommitted spot call is a voluntary subscription (Stage 1207) and does
  not clear above aggregate saving plus retained cash
  (`subscriptions_cannot_exceed_saving`).
* `solvent_but_illiquid`: a budget solvent through the horizon in Stage
  1149's cumulative sense, with strictly positive Stage 1210 equity value,
  still cannot meet a dated need above reserve plus pool plus callable
  capacity. Liquidity failure is a dated cash event, not a value event.
* `call_cannot_extract_beyond_liquid` (NEGATIVE): every payment schedule
  bounded by liquid wealth collects at most aggregate liquid wealth; a need
  above that bound is unmeetable by any schedule, penalty or dilution
  threat. Penalties reallocate shares; they do not create cash (Stage 1201
  incidence discipline). Capped pro-rata payments also never exceed the
  need itself.
* `calls_fail_together` (NEGATIVE): in a common-mode bad state where need
  is maximal and every owner's liquid wealth is minimal, callable capacity
  is minimal exactly when need is maximal, and a need above aggregate
  liquid wealth there fails under every payment schedule. The dispatch
  shortfall is likewise maximal in that state with positive shortfall mass
  (Stage 1202 `pool_and_dispatch_fail_together`). Capital calls are not
  insurance against aggregate risk.

**Built on.** `OwnershipLiquidityEfficiency`
(`liquid_ownership_equilibrium`, `liquid_individually_rational`,
`liquid_strict_monotone_clearing` cited), Stage 1149
(`Budget.cash`, `Budget.reserve`, `Budget.freeCash`,
`solvent_iff_cumulative`), Stage 1199 (`optimal_reserve_exists`,
`expected_cost_optimum_not_solvent`, `reserveCost`), Stage 1198 (`Pool`,
`participation_iff_premium_bound`), Stage 1183 (hand-to-mouth owners as
the zero-liquidity case), `CashLimitedIssue` (`cash_short_price`),
Stage 1208 (`EquityIssue`, `issuePrice`, `proceeds`,
`cash_limited_discount`), Stage 1192 (`insolventMass`, `LawSolvent`), Stage
1202 (`pool_and_dispatch_fail_together`), Stage 1181 (`sharePath`,
`share_dynamics`), Stage 1197 (`priceOf`), Stage 1207
(`subscriptions_cannot_exceed_saving`), Stage 1210 (`equityValue`,
`value_not_liquidity`).

**Status: PARTIAL.** One project, one dated need at a time, supplied
commitment rule and stack ordering; enforcement, appeals and the governance
of the commitment rule are Waves 8/9. The participation criterion is an
accounting bound at supplied state prices, not a derived preference over
commitment contracts. No debt instrument and no interest payment appears:
a capital call is equity paid in under prior commitment, and non-payment
dilutes rather than defaults.

**Not claimed.** Any number about a real economy; almost-sure ruin or any
measure on histories.
-/

namespace ComputeLiquidityCapitalCallEquilibrium

open Finset

variable {ι S : Type*} [Fintype ι] [Fintype S]

/-- A capital call at one date in one state: a dated liquidity `need`,
ownership `share`s as the pro-rata base, owners' `liquid` wealth in that
state, and `paid` call payments, each capped by both the owner's share of
the need and their liquid wealth. The commitment rule and the liquid wealth
process are supplied; clearing is derived. -/
structure CapitalCall (ι : Type*) [Fintype ι] where
  need : ℝ
  share : ι → ℝ
  liquid : ι → ℝ
  paid : ι → ℝ
  hpaid : ∀ i, paid i ≤ min (share i * need) (liquid i)

/-- The call clears when payments meet the dated need exactly. -/
def CallClears (c : CapitalCall ι) : Prop := ∑ i, c.paid i = c.need

/-- Aggregate callable capacity: the sum of owners' capped pro-rata
payments. This is a statewise quantity, not an expectation. -/
def cappedCapacity (c : CapitalCall ι) : ℝ :=
  ∑ i, min (c.share i * c.need) (c.liquid i)

/-- Post-call ownership share when call payments buy new units at issue
price `π` against `N` existing units: existing units plus units bought,
over total units after the call. -/
noncomputable def postCallShare (share paid : ι → ℝ) (N π : ℝ) (i : ι) : ℝ :=
  (share i * N + paid i / π) / (N + (∑ j, paid j) / π)

/-- **A pro-rata call clears exactly when liquid wealth covers every share
of the need.** Maximal capped payments clear iff no liquidity cap binds;
the shortfall is exactly the sum of binding caps; a zero-liquidity owner
pays nothing. -/
theorem call_clears_iff_liquid (c : CapitalCall ι)
    (hshare : ∑ i, c.share i = 1)
    (hpaid : ∀ i, c.paid i = min (c.share i * c.need) (c.liquid i)) :
    (CallClears c ↔ ∀ i, c.share i * c.need ≤ c.liquid i) ∧
    c.need - ∑ i, c.paid i
      = ∑ i, max (c.share i * c.need - c.liquid i) 0 ∧
    (∀ i, c.liquid i = 0 → c.paid i ≤ 0) := by
  have hsumneed : ∑ i, c.share i * c.need = c.need := by
    rw [← Finset.sum_mul, hshare, one_mul]
  have hpaid_sum : ∑ i, c.paid i
      = ∑ i, min (c.share i * c.need) (c.liquid i) :=
    Finset.sum_congr rfl fun i _ => hpaid i
  refine ⟨?_, ?_, fun i hi => by rw [hpaid i, hi]; exact min_le_right _ _⟩
  · constructor
    · intro hclear i
      have hsum : ∑ i, min (c.share i * c.need) (c.liquid i)
          = ∑ i, c.share i * c.need := by
        rw [← hpaid_sum, hsumneed]
        exact hclear
      by_contra hgt
      push Not at hgt
      have hlt : ∑ i, min (c.share i * c.need) (c.liquid i)
          < ∑ i, c.share i * c.need :=
        Finset.sum_lt_sum
          (fun j _ => min_le_left (c.share j * c.need) (c.liquid j))
          ⟨i, Finset.mem_univ i, by rw [min_eq_right hgt.le]; exact hgt⟩
      linarith
    · intro hliq
      unfold CallClears
      have hmin : (∑ i, min (c.share i * c.need) (c.liquid i))
          = ∑ i, c.share i * c.need :=
        Finset.sum_congr rfl fun i _ => min_eq_left (hliq i)
      rw [hpaid_sum, hmin, hsumneed]
  · have hterm : ∀ i : ι, c.share i * c.need
        - min (c.share i * c.need) (c.liquid i)
        = max (c.share i * c.need - c.liquid i) 0 := by
      intro i
      rcases le_total (c.share i * c.need) (c.liquid i) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith), sub_self]
      · rw [min_eq_right h, max_eq_left (by linarith)]
    calc c.need - ∑ i, c.paid i
        = (∑ i, c.share i * c.need)
          - ∑ i, min (c.share i * c.need) (c.liquid i) := by
          rw [hsumneed, hpaid_sum]
      _ = ∑ i, (c.share i * c.need
          - min (c.share i * c.need) (c.liquid i)) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ i, max (c.share i * c.need - c.liquid i) 0 :=
          Finset.sum_congr rfl fun i _ => hterm i

/-- **Liquidity equilibrium exists and is individually rational.** The
liquid ownership equilibrium of `OwnershipLiquidityEfficiency`, with every
household weakly preferring equilibrium consumption to any non-negative
autarkic plan financed from endowment and founding shares. -/
theorem liquidity_equilibrium_exists {I J F D G : Type*} [Fintype I]
    [Fintype J] [Fintype F] [Fintype D] [Fintype G] [Nonempty I]
    [Nonempty J] [Nonempty F] [Nonempty G] [DecidableEq D] [DecidableEq G]
    [DecidableEq J]
    (E : IntegratedOwnershipEconomy.OwnershipEconomy I J F D G)
    (hss : ∀ (i : I) (x x' : D × G → ℝ), E.U i x < E.U i x' →
      ∀ t : ℝ, 0 < t → t < 1 → E.U i x < E.U i ((1 - t) • x + t • x')) :
    ∃ z : OwnershipLiquidityEfficiency.LiqEqTuple I J F D G,
      OwnershipLiquidityEfficiency.IsLiquidEq E z ∧
      ∀ (i : I) (x' : D × G → ℝ), (∀ dg, 0 ≤ x' dg) →
        (∀ d, SequentialEconomy.vd (IntegratedOwnershipEconomy.pg z.1) d x'
          ≤ SequentialEconomy.vd (IntegratedOwnershipEconomy.pg z.1) d
              (E.ω i)
            + ∑ j, E.θ₀ i j
              * SequentialEconomy.vd (IntegratedOwnershipEconomy.pg z.1) d
                  (z.2.2.2.2.1 j)) →
        E.U i x' ≤ E.U i (z.2.1 i) := by
  obtain ⟨z, hz⟩ := OwnershipLiquidityEfficiency.liquid_ownership_equilibrium
    (I := I) (J := J) (F := F) (D := D) (G := G) E hss
  exact ⟨z, hz, fun i x' hx' hbud =>
    OwnershipLiquidityEfficiency.liquid_individually_rational
      (I := I) (J := J) (F := F) (D := D) (G := G) E hz i x' hx' hbud⟩

/-- **The liquidity stack: reserve, then pool, then call.** Residual need
after the reserve and pool layers is met exactly when it fits inside capped
call capacity. The reserve layer has an expected-cost optimum (Stage 1199)
which, with positive tail mass, leaves positive insolvent mass and fails
law-solvency, while a pathwise reserve leaves none. The pool layer pays at
most premiums plus pool reserve in every state (Stage 1198). -/
theorem reserve_pool_call_stack (c : CapitalCall ι) (R P : ℝ)
    (pool : VoluntaryComputeRiskPool.Pool S ι)
    {μ L : S → ℝ} (hμ : MarkovStationary.Law μ)
    {κ B Rstar : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hκpos : 0 < κ)
    (hL0 : ∀ s, 0 ≤ L s) (hLB : ∀ s, L s ≤ B) (hB : 0 ≤ B)
    (hRstar : 0 < Rstar)
    (hmin : ∀ r, ComputeReserveOptimization.reserveCost μ L κ Rstar
      ≤ ComputeReserveOptimization.reserveCost μ L κ r)
    (htail : 0 < LossReserve.tailp μ L Rstar) :
    (c.need ≤ R + P + cappedCapacity c
      ↔ c.need - R - P ≤ cappedCapacity c) ∧
    (∃ Ropt, 0 ≤ Ropt ∧ Ropt ≤ B ∧
      ∀ r, ComputeReserveOptimization.reserveCost μ L κ Ropt
        ≤ ComputeReserveOptimization.reserveCost μ L κ r) ∧
    (0 < StochasticComputeSolvency.insolventMass μ (fun s => Rstar - L s) ∧
      StochasticComputeSolvency.insolventMass μ (fun s => Rstar - L s) ≤ κ ∧
      ¬ StochasticComputeSolvency.LawSolvent μ (fun s => Rstar - L s)) ∧
    ((∀ s, L s ≤ R) →
      StochasticComputeSolvency.insolventMass μ (fun s => R - L s) = 0) ∧
    (∀ s, ∑ i, pool.payout i s ≤ ∑ i, pool.prem i + pool.reserve) := by
  have hopt := ComputeReserveOptimization.optimal_reserve_exists
    (μ := μ) (L := L) (κ := κ) (B := B) hμ hκ0 hκ1 hL0 hLB hB
  have hnotsolv := ComputeReserveOptimization.expected_cost_optimum_not_solvent
    (μ := μ) (L := L) (κ := κ) (Rstar := Rstar) hμ hκpos hRstar hmin htail
  refine ⟨by constructor <;> intro h <;> linarith, hopt,
    ⟨hnotsolv.1, hnotsolv.2.1, hnotsolv.2.2.1⟩, ?_, pool.hfund⟩
  intro hpath
  unfold StochasticComputeSolvency.insolventMass
  apply Finset.sum_eq_zero
  intro s _
  rw [ite_eq_right (by linarith [hpath s] : ¬ R - L s < 0)]

/-- **Non-payment dilutes.** Call payments buy new units at the issue price:
post-call shares sum to one, a non-payer with positive share is strictly
diluted when anyone pays, and share gains and losses sum to zero. Cash-bound
forced issuance prices below the no-arbitrage price (`cash_short_price`),
and repeated issuance keeps shares on the simplex (Stage 1181). -/
theorem nonpayment_dilutes [Nonempty ι] (share paid β : ι → ℝ) (N π : ℝ)
    (hN : 0 < N) (hπ : 0 < π) (hshare : ∑ i, share i = 1)
    (hpaid0 : ∀ i, 0 ≤ paid i)
    (V0 γi frac C : ℝ) (hγi : 0 < γi) (hfrac : 0 < frac)
    (hC : C < frac * γi * NoArbitrageIssue.pstar V0 γi frac)
    (γd fracd : ℝ) (hγd : 0 ≤ γd) (hfracd0 : 0 ≤ fracd) (hfracd1 : fracd ≤ 1)
    (hβ : ∀ i, 0 < β i) (hx0 : VotedOwnership.Simplex share) :
    (∑ i, postCallShare share paid N π i = 1) ∧
    (∀ i, paid i = 0 → 0 < share i → 0 < ∑ j, paid j →
      postCallShare share paid N π i < share i) ∧
    (∑ i, (postCallShare share paid N π i - share i) = 0) ∧
    (CashLimitedIssue.cashPrice V0 γi frac C = C / (frac * γi) ∧
      C / (frac * γi) < NoArbitrageIssue.pstar V0 γi frac) ∧
    (∀ t, VotedOwnership.Simplex
      (UnequalPatienceComputeGE.sharePath γd fracd β share t)) := by
  have hP0 : 0 ≤ ∑ j, paid j := Finset.sum_nonneg fun j _ => hpaid0 j
  have hden : 0 < N + (∑ j, paid j) / π :=
    add_pos_of_pos_of_nonneg hN (div_nonneg hP0 hπ.le)
  have hnum : ∑ i, (share i * N + paid i / π) = N + (∑ j, paid j) / π := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hshare, one_mul,
      ← Finset.sum_div]
  have hsum_post : ∑ i, postCallShare share paid N π i = 1 := by
    unfold postCallShare
    rw [← Finset.sum_div, hnum]
    exact div_self (ne_of_gt hden)
  refine ⟨hsum_post, ?_, ?_,
    CashLimitedIssue.cash_short_price V0 γi frac C hγi hfrac hC,
    (UnequalPatienceComputeGE.share_dynamics
      (γ := γd) (lam := fracd) (β := β) (x0 := share)
      hγd hfracd0 hfracd1 hβ hx0).1⟩
  · intro i hpaid_i hshare_i hP
    unfold postCallShare
    rw [hpaid_i]
    simp only [zero_div, add_zero]
    rw [div_lt_iff₀ hden]
    have hgain : 0 < share i * ((∑ j, paid j) / π) :=
      mul_pos hshare_i (div_pos hP hπ)
    linarith
  · rw [Finset.sum_sub_distrib, hsum_post, hshare, sub_self]

/-- **Participation in the commitment.** Owners commit exactly when the
commitment benefit covers the state-price value of the call obligation
(Stage 1197 `priceOf`, additive over components); pool participation has
the Stage 1198 premium-bound form; an uncommitted spot call is a voluntary
subscription and does not clear above saving plus retained cash (Stage
1207). -/
theorem participation_in_commitment (ψ x : S → ℝ) (B : ℝ)
    (u : ℝ → ℝ) (μ y pay : S → ℝ) (F prem : ℝ)
    (hfull : ∀ s, y s + pay s = F)
    (hμnn : ∀ s, 0 ≤ μ s) (hμ1 : ∑ s, μ s = 1)
    (m : EndogenousComputeSubscriptions.SubscriptionMarket ι)
    (hsav : ∀ i, 0 ≤ m.saving i) (halloc : ∀ i, m.alloc i ≤ 1)
    (α : ι → ℝ) (hα : ∑ i, α i = 1) :
    (StateContingentComputeClaims.priceOf ψ x ≤ B
      ↔ 0 ≤ B - StateContingentComputeClaims.priceOf ψ x) ∧
    (StateContingentComputeClaims.priceOf ψ (fun s => x s + pay s)
      = StateContingentComputeClaims.priceOf ψ x
        + StateContingentComputeClaims.priceOf ψ pay) ∧
    (VoluntaryComputeRiskPool.Participates u μ y prem pay
      ↔ ∑ s, μ s * u (y s) ≤ u (F - prem)) ∧
    ((∑ i, m.saving i) + m.retained < m.sought
      → ¬ EndogenousComputeSubscriptions.Clears m) := by
  refine ⟨by constructor <;> intro h <;> linarith, ?_,
    (VoluntaryComputeRiskPool.participation_iff_premium_bound
      u μ y pay F prem hfull hμnn hμ1).1,
    (EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving
      m hsav halloc α hα).2.1⟩
  unfold StateContingentComputeClaims.priceOf
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- **Solvent but illiquid.** A budget solvent through the horizon in Stage
1149's cumulative sense, with strictly positive Stage 1210 equity value,
cannot meet a dated need above reserve plus pool plus callable capacity.
Liquidity failure is a dated cash event, not a value event. -/
theorem solvent_but_illiquid (b : ComputeFirmBudgetPath.Budget) (T t : ℕ)
    (need R P cap : ℝ) (ψ cf : S → ℝ)
    (hψ : ∀ s, 0 < ψ s) (hcf : ∀ s, 0 ≤ cf s) (s₀ : S) (hs₀ : 0 < cf s₀)
    (hsolv : ∀ u ≤ T, 0 ≤ b.cash0 + ∑ s ∈ Finset.range u, b.net s)
    (hneed : R + P + cap < need) :
    b.Solvent T ∧ ¬ need ≤ R + P + cap ∧
    0 < RiskAdjustedComputeEquityValuation.equityValue ψ cf ∧
    b.freeCash t = b.cash t - b.reserve t := by
  refine ⟨(ComputeFirmBudgetPath.solvent_iff_cumulative (b := b) T).mpr hsolv,
    by linarith,
    (RiskAdjustedComputeEquityValuation.value_not_liquidity
      (S := S) ψ cf hψ hcf s₀ hs₀).1, rfl⟩

/-- **NEGATIVE: a call cannot extract beyond liquid wealth.** Every payment
schedule bounded by liquid wealth collects at most aggregate liquid wealth,
so a need above that bound is unmeetable by any schedule, penalty or
dilution threat; penalties reallocate shares, they do not create cash.
Capped pro-rata payments never exceed the need, and capped capacity never
exceeds aggregate liquid wealth. -/
theorem call_cannot_extract_beyond_liquid (c : CapitalCall ι)
    (hshare : ∑ i, c.share i = 1) :
    (∀ p : ι → ℝ, (∀ i, p i ≤ c.liquid i)
      → ∑ i, p i ≤ ∑ i, c.liquid i) ∧
    (∑ i, c.liquid i < c.need → ∀ p : ι → ℝ,
      (∀ i, p i ≤ c.liquid i) → ∑ i, p i ≠ c.need) ∧
    ∑ i, c.paid i ≤ c.need ∧
    cappedCapacity c ≤ ∑ i, c.liquid i := by
  have hbound : ∀ p : ι → ℝ, (∀ i, p i ≤ c.liquid i)
      → ∑ i, p i ≤ ∑ i, c.liquid i :=
    fun p hp => Finset.sum_le_sum fun i _ => hp i
  refine ⟨hbound, fun hneed p hp hsum => by
    have := hbound p hp
    linarith, ?_, ?_⟩
  · calc ∑ i, c.paid i ≤ ∑ i, c.share i * c.need :=
        Finset.sum_le_sum fun i _ =>
          le_trans (c.hpaid i) (min_le_left _ _)
      _ = c.need := by rw [← Finset.sum_mul, hshare, one_mul]
  · unfold cappedCapacity
    exact Finset.sum_le_sum fun i _ => min_le_right _ _

/-- **NEGATIVE: calls fail together.** In a common-mode bad state where need
is maximal and every owner's liquid wealth is minimal, callable capacity is
minimal exactly when need is maximal, and a need above aggregate liquid
wealth there fails under every payment schedule. The dispatch shortfall is
likewise maximal in that state with positive shortfall mass (Stage 1202).
Capital calls are not insurance against aggregate risk. -/
theorem calls_fail_together {J : Type*} [Fintype J] [DecidableEq J]
    (needS : S → ℝ) (liquidS : ι → S → ℝ) (sstar : S)
    (hliqmin : ∀ i s, liquidS i sstar ≤ liquidS i s)
    (hfail : ∑ i, liquidS i sstar < needS sstar)
    {cap : J → ℝ} {g μ : S → ℝ} {M0 c0 : ℝ}
    (hcap : ∀ j, 0 ≤ cap j) (hμ : MarkovStationary.Law μ)
    (hgmax : ∀ s, g s ≤ g sstar) (hμs : 0 < μ sstar)
    (hshort : 0 < CommonModeComputeFailures.shortCommon cap g
      (fun _ => M0) sstar) :
    (∀ p : ι → ℝ, (∀ i, p i ≤ liquidS i sstar)
      → ∑ i, p i < needS sstar) ∧
    (∀ s, ∑ i, liquidS i sstar ≤ ∑ i, liquidS i s) ∧
    (∀ s, CommonModeComputeFailures.shortCommon cap g (fun _ => M0) s
      ≤ CommonModeComputeFailures.shortCommon cap g (fun _ => M0) sstar) ∧
    0 < StochasticComputeDispatch.shortfallMass μ
      (CommonModeComputeFailures.aggCommon cap g) (fun _ => M0) := by
  have hcm := CommonModeComputeFailures.pool_and_dispatch_fail_together
    (cap := cap) (g := g) (μ := μ) (M0 := M0) (c := c0) (sstar := sstar)
    hcap hμ hgmax hμs hshort
  exact ⟨fun p hp => lt_of_le_of_lt
      (Finset.sum_le_sum fun i _ => hp i) hfail,
    fun s => Finset.sum_le_sum fun i _ => hliqmin i s,
    hcm.1, hcm.2.2.1⟩

/-- **Dilution at the Stage 1208 cash-limited price (composition).**
Subscriber cash binds. Stage 1208 `cash_limited_discount` gives the
forced issue price, its discount to the no-arbitrage price, positive
subscriber gain and proceeds equal to cash. Call payments buy units
at that same issue price. `nonpayment_dilutes` then gives post-call
shares summing to one, strict dilution of a non-payer with positive
share when anyone pays, and share gains summing to zero. -/
theorem dilution_at_cash_limited_issue_price [Nonempty ι]
    (share paid : ι → ℝ) (N V0 gi frac cash : ℝ)
    (hN : 0 < N) (hshare : ∑ i, share i = 1)
    (hpaid0 : ∀ i, 0 ≤ paid i) (hx0 : VotedOwnership.Simplex share)
    (hgi : 0 < gi) (hfrac : 0 < frac) (hfrac1 : frac ≤ 1)
    (hcash : 0 < cash)
    (hshort : cash < frac * gi * NoArbitrageIssue.pstar V0 gi frac) :
    ∃ e : ComputeEquityIssueClearing.EquityIssue,
      e.V0 = V0 ∧ e.gi = gi ∧ e.lam = frac ∧ e.cash = cash ∧
      ComputeEquityIssueClearing.issuePrice e = cash / (frac * gi) ∧
      ComputeEquityIssueClearing.issuePrice e
        < NoArbitrageIssue.pstar V0 gi frac ∧
      0 < CashLimitedIssue.buyerGain V0 gi frac
          (ComputeEquityIssueClearing.issuePrice e) ∧
      ComputeEquityIssueClearing.proceeds e = cash ∧
      (∑ i, postCallShare share paid N
          (ComputeEquityIssueClearing.issuePrice e) i = 1) ∧
      (∀ i, paid i = 0 → 0 < share i → 0 < ∑ j, paid j →
        postCallShare share paid N
            (ComputeEquityIssueClearing.issuePrice e) i < share i) ∧
      ∑ i, (postCallShare share paid N
          (ComputeEquityIssueClearing.issuePrice e) i - share i) = 0 := by
  set e : ComputeEquityIssueClearing.EquityIssue :=
    ⟨V0, gi, frac, cash⟩
  have hdisc := ComputeEquityIssueClearing.cash_limited_discount e hgi
    hfrac hfrac1 hshort
  have hpricepos : 0 < ComputeEquityIssueClearing.issuePrice e := by
    rw [hdisc.1]
    exact div_pos hcash (mul_pos hfrac hgi)
  have hdil := nonpayment_dilutes share paid (fun _ => 1) N
    (ComputeEquityIssueClearing.issuePrice e) hN hpricepos hshare
    hpaid0 V0 gi frac cash hgi hfrac hshort 0 0 le_rfl le_rfl
    zero_le_one (fun _ => one_pos) hx0
  exact ⟨e, rfl, rfl, rfl, rfl, hdisc.1, hdisc.2.1, hdisc.2.2.1,
    hdisc.2.2.2.2, hdil.1, hdil.2.1, hdil.2.2.1⟩

end ComputeLiquidityCapitalCallEquilibrium

#print axioms ComputeLiquidityCapitalCallEquilibrium.CapitalCall
#print axioms ComputeLiquidityCapitalCallEquilibrium.CallClears
#print axioms ComputeLiquidityCapitalCallEquilibrium.cappedCapacity
#print axioms ComputeLiquidityCapitalCallEquilibrium.postCallShare
#print axioms ComputeLiquidityCapitalCallEquilibrium.call_clears_iff_liquid
#print axioms ComputeLiquidityCapitalCallEquilibrium.liquidity_equilibrium_exists
#print axioms ComputeLiquidityCapitalCallEquilibrium.reserve_pool_call_stack
#print axioms ComputeLiquidityCapitalCallEquilibrium.nonpayment_dilutes
#print axioms ComputeLiquidityCapitalCallEquilibrium.participation_in_commitment
#print axioms ComputeLiquidityCapitalCallEquilibrium.solvent_but_illiquid
#print axioms ComputeLiquidityCapitalCallEquilibrium.call_cannot_extract_beyond_liquid
#print axioms ComputeLiquidityCapitalCallEquilibrium.calls_fail_together
#print axioms ComputeLiquidityCapitalCallEquilibrium.dilution_at_cash_limited_issue_price
