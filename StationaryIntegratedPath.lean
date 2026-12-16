/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousFiniteHorizonExistence
import StationaryPartialDepreciationComputeGE

/-!
# Stationary integrated path (Stage 1273)

**Adequacy settlement, before any statement.** Stage 1186's
aggregates are not a stationary state of the derived-context
economy: Stage 1254 recorded that adequacy fails there
(`Cstar` above the compute stock), and raising the compute stock
alone would break reproduction. The repaired instance is Stage
1256's stationary witness economy, not a fudged 1186 tuple: taste
share `θ = 2/7`, unit goods and compute stocks, derived labour
`L = 1/4`, compute quantity `1`, output `4`, adequacy
`Cstar = 1 ≤ Kc = 1` at unit cost, allocation `1/2` exactly
replacing depreciated goods capital, residual compute investment
`1/2` exactly replacing outflow. That instance steps to itself
(Stage 1256 `equilibrium_witness`) and is this stage's
non-vacuity witness.

**Labour normalisation settlement.** Stages 1175/1184 fix unit
labour; Stage 1248 derives labour as a fixed point, and at the
witness it is `1/4`, not `1`. Silent identification is therefore
forbidden here: stationarity is stated at the derived labour
`sel.L`, and identification with the Stage 1184 closed forms is
proved only under the named restriction `sel.L = 1` together
with the bill and capital-output equations those forms consume.
Outside that restriction the aggregates are the derived ones
(`computeQty`, `outputAt`), not the unit-labour closed forms.

**Literal constancy.** Stationarity is on the named projection
`projState` — stocks, shares, hours, constitution, access,
serviceable slice, cash, reserve — with the path-valued budget
and book and the append-only history excluded, as the design
requires. The structure below in fact carries a full self-step
`Step' par sel sStar sStar`, which is stronger than projection
constancy; the balances theorem extracts exactly what that
implies (both replacements exact, shares fixed by the share
step, governance and dated stocks unchanged) and no more.
Balanced growth is not claimed: stationary headline, growth
only as the named boundary in `stationary_not_free_integrated`.

**Supplied:** parameters with validity, the menu, domain bounds
with positive floors, and a stationary regime point — a domain
state with a derived selection satisfying the Stage 1255 regime
and stepping to itself. That point is the named regime
hypothesis; its satisfiability is exhibited, and proving such a
point exists at general parameters is not claimed (successor
adequacy and return-regime persistence remain the Stage
1251/1254 remnants). **Derived:** the stationary object, the
constant-projection path as a finite equilibrium at every
horizon and an infinite path, the stock-flow balances, the
spending share, and — under the named unit-labour restriction —
identification with and uniqueness of the Stage 1184 aggregates.

* `stationary_integrated_exists` (headline): a stationary regime
  point gives a `StationaryIntegrated`, a constant finite
  equilibrium at every horizon, and a constant infinite path
  with per-date regime, consistency and clearing.
* `stationary_balances`: allocation replaces depreciated goods
  capital, residual compute investment replaces outflow, shares
  are fixed by the share step, projection is constant.
* `stationary_identification`: derived spending share
  `θ * expenditure = γ * Y`; under `sel.L = 1` and the bill and
  ratio equations, aggregates equal Stage 1184 `Kstar`/`Cstar`
  and the Euler equation holds at the closed form.
* `stationary_unique_aggregates`: aggregate uniqueness cited
  from Stage 1184; distribution pinned only conditionally via
  Stage 1184 `distribution_leg`, never as headline.
* `stationary_not_free_integrated` (NEGATIVE): underfunded
  replacement admits no internal funding identity (Stage 1184),
  `α + γ ≥ 1` kills the wage (Stage 1184 boundary), and
  interior stationary shares under full sale force equal
  patience (Stage 1181 via 1184).
* `stationary_regressions`: full depreciation recovers Stage
  1184's `kappa`/`betaEff` forms; zero compute share recovers
  Stage 1131's stationary capital via Stage 1175.
* `stationary_witness`: every hypothesis of the headline holds
  at the Stage 1256 stationary instance, with derived labour
  `1/4`, compute quantity `1`, output `4`, unit stocks.

**Status: PARTIAL.** Stationary path of the derived-context
economy in the named regime, identified where regimes overlap.
**Not claimed:** existence of a stationary regime point at
general parameters, balanced growth, convergence (Stage 1274),
uniqueness of distribution, governance chosen inside the loop
(Milestone 3), or that the 1186 aggregates are stationary here.
-/

noncomputable section

namespace StationaryIntegratedPath

open Finset
open DynamicComputeEquilibriumState
open EndogenousDateConsistency
open EndogenousFiniteHorizonExistence

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The named finite-dimensional projection on which
stationarity and (Stage 1274) convergence are stated: goods and
compute stocks, ownership shares, hours, constitution, access
regime, serviceable slice, cash and reserve. The path-valued
budget and book and the append-only history are excluded. -/
def projState (s : ESCBookBudgetDynamics.EndogenousState I P J) :
    ℝ × ℝ × (I → ℝ) × (I → ℝ) ×
      ComputeConstitutionalAmendments.Constitution ×
      ComputeParticipationAccessGovernance.AccessRegime I ×
      (J → ℝ) × ℝ × ℝ :=
  (s.K, s.Kc, s.x, s.ℓ, s.constitution, s.access,
    s.stocks.serviceable, s.stocks.cash, s.stocks.reserve)

#print axioms StationaryIntegratedPath.projState

/-- A stationary point of the derived-context economy: a domain
state with a derived selection satisfying the Stage 1255 regime
and stepping to itself under the derived step. The self-step is
stronger than projection constancy; what it implies is
extracted in `stationary_balances`. Each field carries its own
type on its own line. -/
structure StationaryIntegrated
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) where
  sStar : ESCBookBudgetDynamics.EndogenousState I P J
  sel : DerivedSelection J
  inDomain :
    sStar ∈ InvariantDomainAndTruncation.InvariantStates par menu b
  regime : DerivedRegime par b sStar sel
  step_self : Step' par sel sStar sStar

#print axioms StationaryIntegratedPath.StationaryIntegrated

omit [Nonempty I] [DecidableEq J] in
/-- **Headline: the stationary path exists in the named
regime.** A stationary regime point — domain state, derived
selection, Stage 1255 regime, self-step — yields a
`StationaryIntegrated`, a constant finite equilibrium at every
horizon, and a constant infinite path carrying per-date domain
membership, regime, literal Stage 1244 `DateConsistency` for
the defined context, clearing at unit cost and derived steps.
The regime point is supplied as a named hypothesis and
exhibited in `stationary_witness`; existence at general
parameters is not claimed. -/
theorem stationary_integrated_exists
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : DerivedSelection J)
    (hs : s ∈ InvariantDomainAndTruncation.InvariantStates
      par menu b)
    (hr : DerivedRegime par b s sel)
    (hstep : Step' par sel s s) :
    ∃ st : StationaryIntegrated (P := P) par menu b,
      st.sStar = s ∧ st.sel = sel ∧
      (∀ T : ℕ, ∃ eq : EndogenousEquilibrium (P := P) par menu b T,
        (∀ t : ℕ, eq.state t = s) ∧
        (∀ t : ℕ, eq.sel t = sel) ∧
        ∀ t : ℕ, projState (eq.state t) = projState s) ∧
      ∀ _t : ℕ,
        s ∈ InvariantDomainAndTruncation.InvariantStates
            par menu b ∧
        DerivedRegime par b s sel ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency
          par (InvariantDomainAndTruncation.truncationOf par b)
          (ctxOf par s sel) s.toDynamicState ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (ctxOf par s sel) s.toDynamicState
          (JointComputeFactorChoice.unitCost par.q par.a) ∧
        Step' par sel s s := by
  refine ⟨⟨s, sel, hs, hr, hstep⟩, rfl, rfl, fun T =>
    ⟨⟨fun _ => s, fun _ => sel,
      fun _ => JointComputeFactorChoice.unitCost par.q par.a,
      fun _ _ => hs, fun _ _ => hr,
      fun _ _ => derived_clearing par V menu b s sel hs hbK hbKc hr,
      fun _ _ => hstep, fun _ _ => rfl, hs⟩,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, fun _ =>
    ⟨hs, hr,
      ctxOf_consistency par V menu b s sel hs hbK hbKc hr,
      derived_clearing par V menu b s sel hs hbK hbKc hr,
      hstep⟩⟩

#print axioms StationaryIntegratedPath.stationary_integrated_exists

omit [DecidableEq J] [Nonempty I] in
/-- **Stock-flow balances.** At a stationary point the
allocation exactly replaces depreciated goods capital, the
residual compute investment exactly replaces total outflow,
shares are fixed by the saving-then-issuance share step, and
the projection, constitution, access regime and dated stocks
are unchanged. These are extracted from the self-step, not
assumed separately. -/
theorem stationary_balances
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b) :
    st.sel.alloc = par.δ * st.sStar.K ∧
    FundingPortfolioAndGoodsClosure.invCOf par.ph
        (FundingPortfolioAndGoodsClosure.fundsOf
          (savingsAt par st.sStar st.sel) st.sel.retained)
        st.sel.alloc
      = outflowRate par * st.sStar.Kc ∧
    st.sStar.x = ConstrainedShares.stepK st.sel.γi
      st.sel.lamUsed par.κ st.sStar.x ∧
    projState st.sStar = projState st.sStar ∧
    st.sStar.constitution = st.sStar.constitution ∧
    st.sStar.access = st.sStar.access ∧
    st.sStar.stocks = st.sStar.stocks := by
  obtain ⟨hstep, -⟩ := st.step_self
  obtain ⟨-, hK, hKc, hx, -, -, -, -, -⟩ := hstep
  change st.sStar.K = (1 - par.δ) * st.sStar.K + st.sel.alloc
    at hK
  change st.sStar.Kc = (1 - outflowRate par) * st.sStar.Kc
      + FundingPortfolioAndGoodsClosure.invCOf par.ph
          (FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt par st.sStar st.sel) st.sel.retained)
          st.sel.alloc at hKc
  refine ⟨by linarith, by linarith, hx, rfl, rfl, rfl, rfl⟩

#print axioms StationaryIntegratedPath.stationary_balances

omit [DecidableEq J] [Nonempty I] in
/-- **Identification where regimes overlap.** The derived
spending share holds at derived labour with no normalisation:
`θ * expenditure = γ * Y`. Identification with the Stage 1184
closed forms is under the named restriction `sel.L = 1` plus
the compute-bill and capital-output equations: then stocks
equal `Kstar`/`Cstar`, the compute quantity is the closed-form
services, and the Euler equation holds. At derived labour
different from one — the witness has `L = 1/4` — no such
identification is asserted. -/
theorem stationary_identification
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegrated (P := P) par menu b)
    (β : ℝ)
    (hA : 0 < par.A) (hα : 0 < par.α) (hγ : 0 < par.γ)
    (hγ1 : par.γ < 1) (hαγ : par.α + par.γ < 1)
    (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < par.δ) (hδ1 : par.δ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    (_hL1 : st.sel.L = 1)
    (hK : 0 < st.sStar.K)
    (hC : 0 < computeQty par st.sStar st.sel.L)
    (hbill : JointComputeFactorChoice.unitCost par.q par.a
        * computeQty par st.sStar st.sel.L
      = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ
          st.sStar.K 1 (computeQty par st.sStar st.sel.L))
    (hKeq : st.sStar.K
      = StationaryPartialDepreciationComputeGE.kappa par.α β par.δ
        * ComputeAugmentedProduction.Y par.A par.α par.γ
          st.sStar.K 1 (computeQty par st.sStar st.sel.L)) :
    par.θ * expenditureAt par st.sStar st.sel
        = par.γ * outputAt par st.sStar st.sel ∧
    st.sStar.K = StationaryPartialDepreciationComputeGE.Kstar
      par.A par.α par.γ
      (JointComputeFactorChoice.unitCost par.q par.a) β par.δ ∧
    computeQty par st.sStar st.sel.L
      = StationaryPartialDepreciationComputeGE.Cstar
        par.A par.α par.γ
        (JointComputeFactorChoice.unitCost par.q par.a) β par.δ ∧
    β * PartialDepreciationHouseholdSaving.grossReturn par.A
        par.α par.γ par.δ
        (StationaryPartialDepreciationComputeGE.Kstar par.A par.α
          par.γ (JointComputeFactorChoice.unitCost par.q par.a)
          β par.δ)
        1
        (StationaryPartialDepreciationComputeGE.Cstar par.A par.α
          par.γ (JointComputeFactorChoice.unitCost par.q par.a)
          β par.δ)
      = 1 := by
  have hspend : par.θ * expenditureAt par st.sStar st.sel
      = par.γ * outputAt par st.sStar st.sel := by
    rw [st.regime.hspend, mul_comm par.θ _,
      div_mul_cancel₀ _ st.regime.hθ0.ne']
  obtain ⟨hKstar, hCstar⟩ :=
    StationaryPartialDepreciationComputeGE.stationary_unique_aggregates par.A par.α par.γ
      (JointComputeFactorChoice.unitCost par.q par.a) β par.δ
      st.sStar.K (computeQty par st.sStar st.sel.L)
      hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1 huc hK hC hbill hKeq
  have heuler :=
    (StationaryPartialDepreciationComputeGE.stationary_aggregates
      par.A par.α par.γ
      (JointComputeFactorChoice.unitCost par.q par.a) β par.δ
      hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1 huc).2.2.2.2.2.2.1
  exact ⟨hspend, hKstar, hCstar, heuler⟩

#print axioms StationaryIntegratedPath.stationary_identification

/-- **Aggregates unique, distribution conditional.** Any two
positive aggregate pairs satisfying the bill and ratio
equations at unit labour coincide with the Stage 1184 closed
form, hence with each other. The distribution is not pinned by
aggregates: under full sale an interior stationary distribution
forces equal patience, and with an issuance floor every
stationary share sits above the floor (Stage 1184
`distribution_leg`, Stage 1181 content). Uniqueness beyond
aggregates is conditional on the share regime, never headline. -/
theorem stationary_unique_aggregates
    (A α γ uc β δ K C K' C' : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α + γ < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (huc : 0 < uc)
    (hK : 0 < K) (hC : 0 < C) (hK' : 0 < K') (hC' : 0 < C')
    (hbill : uc * C = γ * ComputeAugmentedProduction.Y A α γ K 1 C)
    (hKeq : K = StationaryPartialDepreciationComputeGE.kappa α β δ
      * ComputeAugmentedProduction.Y A α γ K 1 C)
    (hbill' : uc * C'
      = γ * ComputeAugmentedProduction.Y A α γ K' 1 C')
    (hKeq' : K' = StationaryPartialDepreciationComputeGE.kappa α β δ
      * ComputeAugmentedProduction.Y A α γ K' 1 C') :
    K = K' ∧ C = C' ∧
    K = StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ ∧
    C = StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ := by
  obtain ⟨h1, h2⟩ :=
    StationaryPartialDepreciationComputeGE.stationary_unique_aggregates A α γ uc β δ K C
      hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1 huc hK hC hbill hKeq
  obtain ⟨h3, h4⟩ :=
    StationaryPartialDepreciationComputeGE.stationary_unique_aggregates A α γ uc β δ K' C'
      hA hα hγ hγ1 hαγ hβ hβ1 hδ hδ1 huc hK' hC' hbill' hKeq'
  exact ⟨h1.trans h3.symm, h2.trans h4.symm, h1, h2⟩

#print axioms StationaryIntegratedPath.stationary_unique_aggregates

omit [DecidableEq I] in
/-- **Stationary is not free (NEGATIVE).** Outside the regime
there is no stationary path to find: replacement bills above
saving plus retained cash admit no internal funding identity at
the closed form (Stage 1184 `stationary_not_free_wave4`);
`α + γ ≥ 1` makes the wage non-positive at any positive state
(Stage 1184 `parameter_region_boundary`); and interior
stationary shares under full sale force equal patience, so
unequal patience with every share positive is not stationary
without a floor regime (Stage 1184 `distribution_leg`). The
1186 aggregates' adequacy failure is the exhibited instance
behind the first leg's region: stationarity in the derived
economy is a restriction, not a default. -/
theorem stationary_not_free_integrated
    (A α γ uc β δ δc lam ph savings retained : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hA : 0 < A)
    (hsav : 0 ≤ savings) (hret : 0 ≤ retained)
    (hbill : savings + retained
      < δ * StationaryPartialDepreciationComputeGE.Kstar
          A α γ uc β δ
        + ph * δc
          * StationaryPartialDepreciationComputeGE.Kcstar
            A α γ uc β δ lam ph δc)
    {γi lamI : ℝ} {βi x : I → ℝ}
    (hγi : 0 ≤ γi) (hl0 : 0 ≤ lamI) (hl1 : lamI ≤ 1)
    (hβi : ∀ i, 0 < βi i) (hx : VotedOwnership.Simplex x) :
    ¬ FirmComputeInvestmentFunding.Funding savings retained
        (δ * StationaryPartialDepreciationComputeGE.Kstar
          A α γ uc β δ)
        (ph * δc
          * StationaryPartialDepreciationComputeGE.Kcstar
            A α γ uc β δ lam ph δc) ∧
    (∀ K C : ℝ, 0 < K → 0 < C → 1 ≤ α + γ →
      ComputeAugmentedProduction.wageC A α γ K 1 C ≤ 0) ∧
    (lamI = 1 → (∀ i, 0 < x i) →
      ConstrainedShares.stepK γi lamI βi x = x →
      ∀ i j, βi i = βi j) := by
  refine ⟨StationaryPartialDepreciationComputeGE.stationary_not_free_wave4 A α γ uc β δ δc lam ph
      savings retained hsav hret hbill, fun K C hK hC hαγ =>
    (StationaryPartialDepreciationComputeGE.parameter_region_boundary A α γ β δ K C 0
      hα hβ hβ1 hδ hδ1 hA hK hC).1 hαγ, fun hlam hxpos hfix =>
    (StationaryPartialDepreciationComputeGE.distribution_leg
      (γi := γi) (lamI := lamI) (βi := βi) (x := x)
      hγi hl0 hl1 hβi hx).1 hlam hxpos |>.mp hfix⟩

#print axioms StationaryIntegratedPath.stationary_not_free_integrated

/-- **Regressions.** Full depreciation recovers Stage 1184's
`kappa = α * β` and effective patience `β / (1 - γ)` (Stage
1175's form at that patience); zero compute share recovers
Stage 1131's stationary goods capital through Stage 1175
`zero_gamma_recovers`. The derived-economy stationary point is
the join, not a restatement of either. -/
theorem stationary_regressions
    (A α β γ K C : ℝ)
    (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hγ1 : γ < 1) (hK : 0 < K) (hC : 0 < C)
    (hKeq : K = α * β
      * ComputeAugmentedProduction.Y A α 0 K 1 C) :
    StationaryPartialDepreciationComputeGE.kappa α β 1 = α * β ∧
    StationaryPartialDepreciationComputeGE.betaEff α γ β 1
      = β / (1 - γ) ∧
    ComputeAugmentedProduction.Y A α 0 K 1 C
      = FactorPrices.output A α K 1 ∧
    K = EndogenousStationaryGE.Ks A α β := by
  obtain ⟨h1, h2, -, -⟩ :=
    StationaryPartialDepreciationComputeGE.regressions
      α γ β (1 / 2) 1 A K C hα hγ1 hβ (by norm_num)
      (by norm_num) one_pos hC
  obtain ⟨h3, h4⟩ :=
    StationaryProductiveComputePath.zero_gamma_recovers
      A α β K C hA hα hα1 hβ hK hC hKeq
  exact ⟨h1, h2, h3, h4⟩

#print axioms StationaryIntegratedPath.stationary_regressions

/-- **Non-vacuity witness.** Every hypothesis of
`stationary_integrated_exists` holds at the Stage 1256
stationary instance — validity, domain membership with
adequacy `Cstar = 1 ≤ Kc = 1` at derived labour `1/4`, the full
Stage 1255 regime, positive floors, and the self-step — so the
headline yields a stationary integrated point, constant finite
equilibria at every horizon and a constant infinite path at a
concrete economy: unit stocks, labour `1/4` (not the unit-labour
normalisation of Stages 1175/1184), compute quantity `1`,
output `4`. Nothing is proved vacuously. -/
theorem stationary_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (st : StationaryIntegrated (P := Unit) par menu b),
      0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      (∀ T : ℕ, ∃ eq : EndogenousEquilibrium (P := Unit) par menu b T,
        ∀ t : ℕ, eq.state t = st.sStar) ∧
      st.sel.L = 1 / 4 ∧
      computeQty par st.sStar st.sel.L = 1 ∧
      outputAt par st.sStar st.sel = 4 ∧
      st.sStar.K = 1 ∧ st.sStar.Kc = 1 ∧
      st.sel.alloc = par.δ * st.sStar.K := by
  obtain ⟨par, V, menu, b, -, s0, sel, -, -, hbK, hbKc, hs, hr,
    hstep, -, hL, hCqty, hY, hK, hKc⟩ := equilibrium_witness
  obtain ⟨st, hst, hsel, hfin, -⟩ :=
    stationary_integrated_exists par V menu b hbK hbKc s0 sel
      hs hr hstep
  refine ⟨par, V, menu, b, st, hbK, hbKc,
    fun T => by
      obtain ⟨eq, hstate, -, -⟩ := hfin T
      exact ⟨eq, fun t => by rw [hstate t, hst]⟩,
    by rw [hsel]; exact hL,
    by rw [hst, hsel]; exact hCqty,
    by rw [hst, hsel]; exact hY,
    by rw [hst]; exact hK,
    by rw [hst]; exact hKc,
    (stationary_balances par menu b st).1⟩

#print axioms StationaryIntegratedPath.stationary_witness

end StationaryIntegratedPath
