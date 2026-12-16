/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IncompleteNegishi
import IncompleteMarketsExistence
import IncompleteExistence
import DynamicIncomplete
import StateContingentComputeClaims
import StochasticWorkerOwnerGEPartialDepreciation
import ComputeIncomeRiskSharing
import NoBorrowingComputeEquilibrium

/-!
# Incomplete-markets compute general equilibrium (Stage 1200)

Stage 1193 cleared goods, labour and compute on every history, and Stage
1197 showed the traded claim span is proper: wage-floor insurance is
outside the span of linear equity claims, and state prices extending
traded claim prices are not unique. This stage joins the two. Households
optimise over the restricted claim set, claim markets clear, spot markets
clear exactly as in Stage 1193 — incompleteness is in the risk markets,
not the spot markets — and the allocation is constrained-inefficient
against the Stage 1194 Borch benchmark, with the welfare gap signed.

**Supplied:** the claim set and its payoff span, the compute income
process (endowment portfolios), beliefs, curvatures, and the Stage 1193
economy. **Derived:** existence of the restricted equilibrium, claim
prices as state-price values of payoffs, the inefficiency sign, the value
of enlarging the span, and the two NEGATIVE boundaries.

* `equilibrium_exists_restricted`: under positive beliefs, CRRA-type
  marginal utility and positive endowment payoffs, positive state prices
  `ψ` and holdings `θ` exist with every claim market clearing
  (`∑ i, θ i = ∑ i, e i`), positive payoffs, budgets respected at claim
  prices `q = qp ψ d`, and optimality among affordable portfolios
  (`IncompleteNegishi.exists_equilibrium_incomplete`, the Negishi route);
  and rent, wage and compute payments exhaust output at every date of
  every history (Stage 1193 `clearing_every_history`, unchanged).
* `zero_net_supply_clearing`: if claims are in zero net supply
  (`∑ i, e i = 0`) equilibrium holdings clear claim by claim,
  `∑ i, θ i j = 0` for every `j`.
* `state_prices_exist_not_unique`: equilibrium claim prices are
  state-price values, `q j = ∑ s, ψ s * d j s`, and portfolio cost is the
  state-price value of the payoff (`cost_qp`); but the extension is not
  unique when the span is proper — Stage 1197's exhibited pair of
  strictly positive state prices pricing the safe claim identically and
  the untraded low-state claim differently.
* `span_closed`: the marketed payoff set is closed
  (`IncompleteMarketsExistence.isClosed_Mset`), so limits of implementable
  transfers are implementable; properness, not non-closedness, is the
  binding restriction.
* `constrained_inefficiency`: with dispersed aggregate income and
  distinct curvatures, some default-free nonlinear contract strictly
  Pareto-dominates the linear equity sharing rule on both sides
  (Stage 1194 `nonlinear_dominates_linear_income`); the welfare gaps are
  strictly positive, so an equilibrium restricted to linear claims is
  constrained-inefficient and the loss is signed, not merely asserted.
* `span_expansion_value`: enlarging the claim set weakly raises the best
  attainable value over the span (`DynamicIncomplete.span_mono`,
  `value_mono`), and closing a market can strictly lose a payoff
  (`closing_loses`, NEGATIVE leg retained).
* `one_asset_regression`: a single equity claim plus the safe claim
  recovers Stage `IncompleteExistence.dem_spec` demand — feasible
  position at the Euler zero — and under a complete span every transfer,
  including the wage-floor claim, is implementable (Stage 1197
  `span_characterisation` at `Span d = Set.univ`).
* `euler_inequality_form`: in untraded directions the Euler equation is
  the Stage 1183 KKT inequality, not an equality: under
  `β * R (t+1) * w t ≤ w (t+1)` the constrained worker consumes the wage
  and no no-borrowing plan beats hand-to-mouth at any horizon
  (`constrained_worker_hand_to_mouth`). Constrained workers remain
  hand-to-mouth in unspanned states.
* `aggregate_risk_leg`: balanced transfers reallocate aggregate income
  state by state and cannot remove its risk (Stage 1194
  `aggregate_risk_unshareable`): even the Borch benchmark shares only
  idiosyncratic risk.
* `incomplete_not_complete_welfare` (NEGATIVE): the restricted
  equilibrium exists and clears, yet the wage-floor claim is outside the
  traded span and wage risk remains partially uninsured. Market clearing
  is not risk-sharing completeness — Stage 1155's
  `clearing_not_reproduction` extended to risk markets.
* `price_indeterminacy_real` (NEGATIVE): traded claim prices do not
  determine the price of untraded state risk; two strictly positive
  state-price vectors agree on every traded price and disagree on the
  untraded claim (Stage 1197 exhibit, restated at equilibrium prices).

**Built on.** `IncompleteNegishi` (`Opt`, `Mset`, `pay`, `cost`, `qp`,
`EU`, `cost_qp`, `exists_equilibrium_incomplete`,
`equilibrium_of_payoff_clearing`), `IncompleteMarketsExistence`
(`payL`, `isClosed_Mset`, `cost_qp`), `IncompleteExistence` (`dem`,
`dem_spec`, `exists_zero`), `DynamicIncomplete` (`span_mono`,
`value_mono`, `closing_loses`), Stage 1197
`StateContingentComputeClaims` (`Span`, `priceOf`, `wageClaim`,
`span_characterisation`, `unspanned_wage_risk`,
`state_prices_not_unique_incomplete`), Stage 1193
`StochasticWorkerOwnerGEPartialDepreciation` (`StochGE`,
`clearing_every_history`), Stage 1194 `ComputeIncomeRiskSharing`
(`borch_compute_income` via `nonlinear_dominates_linear_income`,
`aggregate_risk_unshareable`), Stage 1183
`NoBorrowingComputeEquilibrium` (`constrained_worker_hand_to_mouth`).

**Status: PARTIAL.** Restricted existence by the Negishi/payoff-clearing
route on finite states with CRRA saving legs; not a general fixed point.
Production-side claim supply endogeneity is Wave 7 (Stages 1207–1208).
The one-state kernel regression to Stage 1186 aggregates is not restated
here; the complete-span leg recovers implementability and, through
Stage 1197, the Borch first-order condition.

**Not claimed.** Uniqueness of equilibrium or of state prices (the
opposite is proved); efficiency of the restricted allocation; that
enlarging the span is costless or institutionally available; any number
about a real economy.
-/

namespace IncompleteMarketsComputeGE

open Finset

variable {S ι J : Type*} [Fintype S] [Fintype ι] [Fintype J]

/-- The incomplete-markets compute economy: a Stage 1193 stochastic
economy, a supplied set of traded claim payoffs `d`, claim prices `q`,
and household holdings `hold`. Clearing is `∑ i, hold i = ∑ i, e i` for
endowment portfolios `e` (zero net supply when `∑ i, e i = 0`); budgets
are statewise through the payoff map. -/
structure IncompleteGE (S ι J : Type*) [Fintype S] [Fintype ι] [Fintype J] where
  ge : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι
  d : J → S → ℝ
  q : J → ℝ
  hold : ι → J → ℝ

/-- **Restricted equilibrium exists, spot markets clear every history.**
Positive state prices and clearing holdings optimal among affordable
portfolios at claim prices `q = qp ψ d`
(`IncompleteNegishi.exists_equilibrium_incomplete`), joined to Stage 1193
spot clearing: rent, wage and compute payments exhaust output at every
date of every history. Incompleteness is in risk markets, not spot
markets. -/
theorem equilibrium_exists_restricted [Nonempty ι] [Nonempty S]
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    (π : ι → S → ℝ) (hπ : ∀ i s, 0 < π i s)
    (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) (u : ι → ℝ → ℝ)
    (hu : ∀ i c, 0 < c → HasDerivAt (u i) (c ^ (-γ i)) c)
    (d : J → S → ℝ) (e : ι → J → ℝ)
    (he : ∀ i s, 0 < IncompleteNegishi.pay d (e i) s)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t) :
    ∃ ψ : S → ℝ, (∀ s, 0 < ψ s) ∧ ∃ θh : ι → J → ℝ,
      ∑ i, θh i = ∑ i, e i ∧
      (∀ i, (∀ s, 0 < IncompleteNegishi.pay d (θh i) s) ∧
        IncompleteNegishi.cost (IncompleteNegishi.qp ψ d) (θh i)
          ≤ IncompleteNegishi.cost (IncompleteNegishi.qp ψ d) (e i) ∧
        ∀ θ' : J → ℝ,
          IncompleteNegishi.cost (IncompleteNegishi.qp ψ d) θ'
            ≤ IncompleteNegishi.cost (IncompleteNegishi.qp ψ d) (e i) →
          (∀ s, 0 < IncompleteNegishi.pay d θ' s) →
          IncompleteNegishi.EU (π i) (u i) d θ'
            ≤ IncompleteNegishi.EU (π i) (u i) d (θh i)) ∧
      ∀ h t,
        ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.K h t
          + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
              (E.K h t) (E.L h t) (E.C h t) * E.L h t
          + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
              (E.K h t) (E.L h t) (E.C h t) * E.C h t
          = StochasticWorkerOwnerGEPartialDepreciation.outPath E h t := by
  obtain ⟨ψ, hψ, θh, hclear, hopt⟩ :=
    IncompleteNegishi.exists_equilibrium_incomplete (S := S) (J := J)
      (I := ι) π hπ γ hγ u hu d e he
  refine ⟨ψ, hψ, θh, hclear, hopt, fun h t => ?_⟩
  exact ((StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
    (S := S) (ι := ι) E hθ0 hθ1 hp hK hL hC).1 h t).2.2.2

omit [Fintype J] in
/-- **Zero-net-supply clearing, claim by claim.** If endowment portfolios
sum to zero, equilibrium holdings clear every claim market separately. -/
theorem zero_net_supply_clearing {θh e : ι → J → ℝ}
    (hclear : ∑ i, θh i = ∑ i, e i) (hzero : ∑ i, e i = 0) (j : J) :
    ∑ i, θh i j = 0 := by
  have h := congrFun (hclear.trans hzero) j
  simpa using h

/-- **State prices exist, extension not unique.** Equilibrium claim
prices are state-price values of payoffs and portfolio cost is the
state-price value of the portfolio payoff (`cost_qp`); when the span is
proper the extension is not unique (Stage 1197 exhibit: two strictly
positive state prices, same safe-claim price, different untraded-claim
price). -/
theorem state_prices_exist_not_unique (ψ : S → ℝ) (d : J → S → ℝ)
    (θh : J → ℝ) :
    (∀ j, IncompleteNegishi.qp ψ d j = ∑ s, ψ s * d j s) ∧
    IncompleteNegishi.cost (IncompleteNegishi.qp ψ d) θh
      = ∑ s, ψ s * IncompleteNegishi.pay d θh s ∧
    (∀ s, 0 < (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ) s) ∧
    (∀ s, 0 < (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4) s) ∧
    StateContingentComputeClaims.priceOf (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
        (fun _ => (1 : ℝ) : StateContingentComputeClaims.Claim (Fin 2)) = 1 ∧
    StateContingentComputeClaims.priceOf
        (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
        (fun _ => (1 : ℝ) : StateContingentComputeClaims.Claim (Fin 2)) = 1 ∧
    StateContingentComputeClaims.priceOf (fun _ => (1 / 2 : ℝ) : Fin 2 → ℝ)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 :
          StateContingentComputeClaims.Claim (Fin 2)) = 1 / 2 ∧
    StateContingentComputeClaims.priceOf
        (fun s => if s = (0 : Fin 2) then (1 / 4 : ℝ) else 3 / 4)
        (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0 :
          StateContingentComputeClaims.Claim (Fin 2)) = 1 / 4 := by
  obtain ⟨-, -, h1, h2, h3, h4, h5, h6⟩ :=
    StateContingentComputeClaims.state_prices_not_unique_incomplete
      (S := Fin 2) (J := Fin 1)
  exact ⟨fun j => rfl,
    IncompleteNegishi.cost_qp (S := S) (J := J) ψ d θh,
    h1, h2, h3, h4, h5, h6⟩

omit [Fintype S] in
/-- **The marketed span is closed.** Limits of implementable transfers
are implementable (`IncompleteMarketsExistence.isClosed_Mset`); the
binding restriction is properness of the span, not its topology. -/
theorem span_closed (d : J → S → ℝ) :
    IsClosed (IncompleteMarketsExistence.Mset d) :=
  IncompleteMarketsExistence.isClosed_Mset (S := S) (J := J) d

/-- **Constrained inefficiency, signed.** Dispersed aggregate income and
distinct curvatures: some default-free nonlinear contract strictly
Pareto-dominates linear equity sharing on both sides (Stage 1194
`nonlinear_dominates_linear_income`). An equilibrium restricted to
linear claims leaves strictly positive welfare gaps on the table. -/
theorem constrained_inefficiency [DecidableEq S] (π Y : S → ℝ)
    (hY : ∀ s, 0 ≤ Y s) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (hπ₁ : 0 < π s₁) (hπ₂ : 0 < π s₂) (hY₁ : 0 < Y s₁) (hY₂ : 0 < Y s₂)
    (hYne : Y s₁ ≠ Y s₂)
    (uI uO : ℝ → ℝ) (σI σO : ℝ) (hσne : σI ≠ σO)
    (huI : ∀ c : ℝ, 0 < c → HasDerivAt uI (c ^ (-σI)) c)
    (huO : ∀ c : ℝ, 0 < c → HasDerivAt uO (c ^ (-σO)) c) :
    ∃ φ : S → ℝ, RiskSharingContracts.IsDefaultFree Finset.univ Y φ ∧
      RiskSharingContracts.EU Finset.univ π uI (fun s => β * Y s)
        < RiskSharingContracts.EU Finset.univ π uI φ ∧
      RiskSharingContracts.EU Finset.univ π uO (fun s => (1 - β) * Y s)
        < RiskSharingContracts.EU Finset.univ π uO (fun s => Y s - φ s) :=
  ComputeIncomeRiskSharing.nonlinear_dominates_linear_income (S := S)
    π Y hY hβ0 hβ1 hne hπ₁ hπ₂ hY₁ hY₂ hYne uI uO σI σO hσne
    huI huO

omit [Fintype S] in
/-- **Span expansion weakly raises value; closing can lose.** Enlarging
the claim set weakly raises the best attainable value over the span
(`DynamicIncomplete.span_mono`, `value_mono`), and closing a market can
strictly lose a payoff (`closing_loses`). -/
theorem span_expansion_value (d : ℕ → S → ℝ) {A A' : Finset ℕ}
    (h : A ⊆ A') (V : (S → ℝ) → ℝ)
    (hb : BddAbove (V '' DynamicIncomplete.span d A')) :
    DynamicIncomplete.span d A ⊆ DynamicIncomplete.span d A' ∧
    (∀ x ∈ DynamicIncomplete.span d A,
      V x ≤ sSup (V '' DynamicIncomplete.span d A')) ∧
    ∃ (d' : ℕ → Fin 2 → ℝ), d' 1 ∈ DynamicIncomplete.span d' {0, 1} ∧
      d' 1 ∉ DynamicIncomplete.span d' {0} :=
  ⟨DynamicIncomplete.span_mono d h,
   DynamicIncomplete.value_mono d h V hb,
   DynamicIncomplete.closing_loses⟩

/-- **One-asset and complete-span regressions.** A single equity claim
plus the safe claim recovers `IncompleteExistence.dem_spec`: the demand
position is feasible and sits at the Euler zero. Under a complete span
every transfer — in particular the wage-floor claim — is implementable
by trading (Stage 1197 `span_characterisation`). -/
theorem one_asset_regression (π Y : S → ℝ) (γ w R : ℝ)
    (hπ : ∀ s, 0 < π s) (hγ : 0 < γ) (lo hi : S)
    (hlo : ∀ s, Y lo ≤ Y s) (hhi : ∀ s, Y s ≤ Y hi) (hw : 0 < w)
    (hR : Y lo < R) (hR' : R < Y hi) (hY0 : 0 < Y lo)
    (d : J → StateContingentComputeClaims.Claim S)
    (hspan : StateContingentComputeClaims.Span d = Set.univ)
    (wage : S → ℝ) (F : ℝ) :
    (IncompleteExistence.Feas Y w (IncompleteExistence.dem π Y γ w R) R ∧
      IncompleteExistence.g π Y γ w (IncompleteExistence.dem π Y γ w R) R
        = 0) ∧
    StateContingentComputeClaims.wageClaim wage F
      ∈ StateContingentComputeClaims.Span d ∧
    ∃ θh : J → ℝ, ∀ s,
      StateContingentComputeClaims.wageClaim wage F s
        = IncompleteNegishi.pay d θh s := by
  have hmem : StateContingentComputeClaims.wageClaim wage F
      ∈ StateContingentComputeClaims.Span d := by
    rw [hspan]; exact Set.mem_univ _
  exact ⟨IncompleteExistence.dem_spec (S := S) π Y γ w R hπ hγ lo hi hlo
      hhi hw hR hR' hY0,
    hmem,
    (StateContingentComputeClaims.span_characterisation (S := S) (J := J)
      d _).1.1 hmem⟩

/-- **Euler as KKT inequality in untraded directions.** Under
`β * R (t+1) * w t ≤ w (t + 1)` the constrained worker consumes the wage
and no no-borrowing plan beats hand-to-mouth at any horizon (Stage 1183
`constrained_worker_hand_to_mouth`): equality in traded directions,
inequality — and hand-to-mouth consumption — in unspanned ones. -/
theorem euler_inequality_form (β : ℝ) (R w a c : ℕ → ℝ)
    (hβ : 0 < β) (hR : ∀ t, 0 < R t) (hw : ∀ t, 0 < w t)
    (ha0 : a 0 = w 0)
    (ha : ∀ t, a (t + 1) = R (t + 1) * (a t - c t) + w (t + 1))
    (hc : ∀ t, 0 < c t) (hnb : ∀ t, c t ≤ a t)
    (hcond : ∀ t, β * R (t + 1) * w t ≤ w (t + 1)) (n : ℕ) :
    ∑ t ∈ Finset.range n, β ^ t * (Real.log (c t) - Real.log (w t)) ≤ 0 :=
  NoBorrowingComputeEquilibrium.constrained_worker_hand_to_mouth β R w a c
    hβ hR hw ha0 ha hc hnb hcond n

omit [Fintype S] in
/-- **Aggregate risk is unshareable even at the benchmark.** Balanced
transfers reallocate aggregate income statewise without removing its
risk (Stage 1194 `aggregate_risk_unshareable`). -/
theorem aggregate_risk_leg
    (y : ComputeIncomeRiskSharing.Income S ι)
    (τ : ComputeIncomeRiskSharing.Transfer S ι)
    (hτ : ComputeIncomeRiskSharing.Balanced τ) :
    (∀ s, ∑ i, (y i s + τ i s) = ∑ i, y i s) ∧
    ∀ s₁ s₂ : S, ∑ i, y i s₁ < ∑ i, y i s₂ →
      ∃ i, y i s₁ + τ i s₁ < y i s₂ + τ i s₂ :=
  ComputeIncomeRiskSharing.aggregate_risk_unshareable (S := S) (ι := ι)
    y τ hτ

/-- **Clearing is not completeness (NEGATIVE).** The restricted
equilibrium exists and every claim market clears, yet with only linear
equity claims traded the wage-floor claim is outside the span and every
implementable payoff leaves a signed residual of exactly the wage
shortfall (Stage 1197 `unspanned_wage_risk`). Wage risk remains
partially uninsured at a clearing equilibrium. -/
theorem incomplete_not_complete_welfare [Nonempty ι] [Nonempty S]
    (π : ι → S → ℝ) (hπ : ∀ i s, 0 < π i s)
    (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i) (u : ι → ℝ → ℝ)
    (hu : ∀ i c, 0 < c → HasDerivAt (u i) (c ^ (-γ i)) c)
    (β : J → ℝ) (Y wage : S → ℝ) (F : ℝ)
    {s₁ s₂ : S} (hY : Y s₁ = Y s₂) (hw₁ : wage s₁ < F)
    (hw₂ : F ≤ wage s₂) (e : ι → J → ℝ)
    (he : ∀ i s, 0 < IncompleteNegishi.pay (fun j s => β j * Y s) (e i) s) :
    (∃ ψ : S → ℝ, (∀ s, 0 < ψ s) ∧ ∃ θh : ι → J → ℝ,
      ∑ i, θh i = ∑ i, e i ∧ ∀ i,
        (∀ s, 0 < IncompleteNegishi.pay (fun j s => β j * Y s) (θh i) s) ∧
        IncompleteNegishi.cost
            (IncompleteNegishi.qp ψ (fun j s => β j * Y s)) (θh i)
          ≤ IncompleteNegishi.cost
            (IncompleteNegishi.qp ψ (fun j s => β j * Y s)) (e i) ∧
        ∀ θ' : J → ℝ,
          IncompleteNegishi.cost
              (IncompleteNegishi.qp ψ (fun j s => β j * Y s)) θ'
            ≤ IncompleteNegishi.cost
              (IncompleteNegishi.qp ψ (fun j s => β j * Y s)) (e i) →
          (∀ s, 0 < IncompleteNegishi.pay (fun j s => β j * Y s) θ' s) →
          IncompleteNegishi.EU (π i) (u i) (fun j s => β j * Y s) θ'
            ≤ IncompleteNegishi.EU (π i) (u i) (fun j s => β j * Y s)
              (θh i)) ∧
    StateContingentComputeClaims.wageClaim wage F
      ∉ StateContingentComputeClaims.Span (fun j s => β j * Y s) ∧
    ∀ x ∈ StateContingentComputeClaims.Span (fun j s => β j * Y s),
      x s₁ = x s₂ ∧
      (StateContingentComputeClaims.wageClaim wage F s₁ - x s₁)
        + (x s₂ - StateContingentComputeClaims.wageClaim wage F s₂)
        = F - wage s₁ ∧
      0 < F - wage s₁ := by
  obtain ⟨ψ, hψ, θh, hclear, hopt⟩ :=
    IncompleteNegishi.exists_equilibrium_incomplete (S := S) (J := J)
      (I := ι) π hπ γ hγ u hu (fun j s => β j * Y s) e he
  obtain ⟨hnot, hres, -⟩ :=
    StateContingentComputeClaims.unspanned_wage_risk (S := S) (J := J)
      β Y wage F hY hw₁ hw₂ (fun _ => (0 : ℝ))
  exact ⟨⟨ψ, hψ, θh, hclear, hopt⟩, hnot, hres⟩

omit [Fintype J] in
/-- **Price indeterminacy is real (NEGATIVE).** Adding any `η` pricing
every traded claim at zero leaves all traded prices unchanged, and the
exhibited safe claim's span does not contain the untraded low-state
claim: traded prices do not determine the price of untraded state risk
(Stage 1197 `state_prices_not_unique_incomplete`). -/
theorem price_indeterminacy_real :
    (∀ (d : J → StateContingentComputeClaims.Claim S) (ψ η : S → ℝ),
      (∀ j, StateContingentComputeClaims.priceOf η (d j) = 0) →
      ∀ j, StateContingentComputeClaims.priceOf (fun s => ψ s + η s) (d j)
        = StateContingentComputeClaims.priceOf ψ (d j)) ∧
    (fun s => if s = (0 : Fin 2) then (1 : ℝ) else 0)
      ∉ StateContingentComputeClaims.Span
        (fun _ _ => (1 : ℝ) : Fin 1 → StateContingentComputeClaims.Claim
          (Fin 2)) :=
  ⟨(StateContingentComputeClaims.state_prices_not_unique_incomplete
      (S := S) (J := J)).1,
   (StateContingentComputeClaims.state_prices_not_unique_incomplete
      (S := Fin 2) (J := Fin 1)).2.1⟩

end IncompleteMarketsComputeGE

#print axioms IncompleteMarketsComputeGE.equilibrium_exists_restricted
#print axioms IncompleteMarketsComputeGE.zero_net_supply_clearing
#print axioms IncompleteMarketsComputeGE.state_prices_exist_not_unique
#print axioms IncompleteMarketsComputeGE.span_closed
#print axioms IncompleteMarketsComputeGE.constrained_inefficiency
#print axioms IncompleteMarketsComputeGE.span_expansion_value
#print axioms IncompleteMarketsComputeGE.one_asset_regression
#print axioms IncompleteMarketsComputeGE.euler_inequality_form
#print axioms IncompleteMarketsComputeGE.aggregate_risk_leg
#print axioms IncompleteMarketsComputeGE.incomplete_not_complete_welfare
#print axioms IncompleteMarketsComputeGE.price_indeterminacy_real
