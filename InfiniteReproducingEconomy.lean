/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import InfiniteCapstone

/-!
# Infinite reproducing economy (Stage 1331)

Milestone 3 primary release target. Stage 1273 landed a
stationary integrated point and Stage 1276 an infinite capstone,
but as separate packages: the stationary tuple, the basin path,
the finite equilibria and the infinite equilibrium were related
only through the capstone's conjunction, with the finite
restriction, the per-date legs and the limit stated about
different objects. The gap named for this stage is one economy:
finite restrictions equal the infinite limit, at the same tuple,
with production, investment, household, ownership and viability
legs linked on that tuple.

**One economy.** `InfiniteReproducingEconomy` is a single
structure carrying Stage 1276's `InfiniteAssumptions` (parameters
and validity, menu, domain bounds with positive floors, the
Stage 1273 stationary point, the Stage 1274 basin), the infinite
equilibrium whose state and selection paths are the basin's, and
a finite equilibrium at every horizon whose state, selection and
price paths are literally the infinite paths, not merely
coherent with them. `ofAssumptions` constructs it from the
assumptions alone: the infinite object is Stage 1276
`basinEquilibrium`, each finite object is Stage 1271
`infinite_restricts_finite` applied to it. Finite restriction
equals infinite limit is therefore an equality of paths
(`finite_restriction_eq_infinite`), and any two horizons agree
at every date, because both are the one path.

**Same tuple, every leg.** `same_tuple_legs` states, at each
date of the one path and the one selection: domain membership,
the Stage 1255 derived regime, literal Stage 1244
`DateConsistency` and clearing for the defined context `ctxOf`
at unit cost, production as output at derived labour and derived
compute quantity with the spending share
`θ * expenditure = γ * output`, the household portfolio best
response and the allocation equal to the quantity the goods
identity requires (no allocation supplied from outside), labour
aggregating stored hours at the Stage 1248 fixed point, goods
and compute accumulation by the allocation and the residual
compute investment of funds after it, the ownership share step
with shares on the simplex, and the operator fill aggregating
to firm compute demand inside the supply best response.
`limit_is_stationary_tuple` states that this same path
converges componentwise to the Stage 1273 stationary tuple —
stocks, shares, hours, serviceable slice, cash, reserve, derived
labour, eventually constant constitution and access — and that
at that tuple both replacements are exact and shares are fixed
by the share step (Stage 1273 `stationary_balances`). The limit
is the stationary tuple of the same economy, not an unnamed
fixed point. Transversality for every type and fundamental
claim value under the named pricing hypothesis are Stage 1272
legs on the same infinite object; the grant-regime ownership
limit is identified with the stationary shares of the same
tuple; the forever-viability criterion is Stage 1275's,
quantified over budgets — joining a budget to the path's dated
stocks is still not a landed identification and is not asserted.

**Interface hypotheses for Stages 1317, 1321, 1330.** Those
drafts are not imported, because their signatures are not fixed
here; the obligations this stage needs from them are named
instead, as supplied `Prop` fields of the structure:
`canonical1317` (Stage 1317 canonical-state coherence of this
economy's states), `deterministic1321` (Stage 1321 same-tuple
deterministic legs, including household KKT binding), and
`convergence1330` (Stage 1330 derived-basin convergence, with
basin regularity derived rather than supplied). They are
hypotheses carried by the economy and passed through by the
headline, never conclusions. When those stages integrate, each
field is instantiated by that stage's statement and discharged
by its theorem; until then the content of each field is exactly
what the constructor's caller supplies, and the witness below
instantiates all three with concrete statements proved at the
witness economy, so none is vacuous there. In particular the
Stage 1274 basin regularity clauses inside `InfiniteAssumptions`
remain supplied at general parameters: deriving them is Stage
1330's obligation, recorded here as `convergence1330`, not
discharged here.

**Results.**

* `InfiniteReproducingEconomy` and `ofAssumptions`: the one
  economy and its construction from Stage 1276 assumptions plus
  the three named interface hypotheses.
* `finite_restriction_eq_infinite`: every finite equilibrium's
  state, selection, price and projection paths equal the
  infinite paths at every date; horizons agree with each other
  everywhere; the infinite paths are the basin paths.
* `same_tuple_legs`: production, household, investment,
  ownership, operator and clearing legs at one date of one
  tuple, as above.
* `limit_is_stationary_tuple`: componentwise convergence of
  the same path to the Stage 1273 stationary tuple, exact
  replacement and fixed shares there, spending share there.
* `ownership_grant_limit`: in the grant regime (constant
  issuance `γ > 0`, constant rule `lam < 1`, the Stage 1249/1257
  identification `par.κ = weightsOf par`), shares converge to
  the unique interior stationary split, that split is the
  stationary tuple's shares, with the explicit floor
  `(1 - lam) * γ / card I / (1 + γ)`. The regime hypotheses are
  leg hypotheses: the witness economy has zero issuance, so
  this leg is not instantiated there, as in Stage 1276.
* `viability_criterion`: forever-viability iff the cumulative
  criterion, and the exact-reserve criterion, quantified over
  budgets (Stage 1275). Budget-to-stocks joining not asserted.
* `infinite_reproducing_economy` (headline): all of the above
  for one economy, with derived transversality, fundamental
  claim value under the pricing hypothesis, and the three
  interface hypotheses passed through as hypotheses.
* `boundaries_negative` (NEGATIVE): the price on this tuple is
  the unit-cost pin at every date and nothing else; accumulation
  without stationarity does not imply exact replacement, by
  exhibited numbers; and Stage 1276 `boundaries_m5` retained
  whole — pointwise is not uniform, the bubble clears without
  bounded positions, clearing is not convergence, a permanent
  upkeep shock kills forever-viability, full pro rata
  concentrates ownership (the regime the headline does not
  join), viability is not welfare, vote caps do not bound
  cash-flow concentration.
* `acceptance_tests`: the acceptance table in theorem form —
  finite equals infinite, same-tuple legs, limit, ownership and
  viability legs, transversality, interfaces — for one economy.
* `infinite_reproducing_witness` (non-vacuity): the Stage
  1256/1273 stationary witness economy — unit stocks, derived
  labour `1 / 4`, compute quantity `1`, output `4` — with the
  constant basin satisfies every field, the three interface
  hypotheses instantiated by concrete proved statements, and
  the headline applies there. The ownership regime hypotheses
  are the named exception, as in Stage 1276.

**Built on.** Stage 1276 (`InfiniteAssumptions`,
`basinEquilibrium`, `basin_shares_eq_sharePath`,
`boundaries_m5`), Stage 1273 (`StationaryIntegrated`,
`projState`, `stationary_balances`, `stationary_witness`),
Stage 1274 (`Basin`, `integrated_converges`), Stage 1272
(`tvc_derived`, `claim_price_fundamental`), Stage 1271
(`InfiniteEndogenousEquilibrium`, `infinite_restricts_finite`,
`limit_identification`), Stage 1275 (viability criteria),
Stage 1259 (`limit_grant_interior`), Stage 1256 (equilibrium
object, witness economy), Stage 1255 (derived regime, `ctxOf`,
derived clearing), Stage 1248 (labour fixed point), Stage 1251
(funding by construction, `invCOf`, `allocRequired`).

**Status: PARTIAL.** One economy joining finite restrictions,
the infinite path and the stationary limit at the same tuple,
in the slack regime at the unit-cost price pin, identical
operator technology, fixed menu, supplied stationary point and
basin, grant-regime ownership leg, budget-quantified viability
leg, and the three named interface hypotheses for Stages 1317,
1321 and 1330. Integrated in the integrated library, compiled in the library; CI compiles the integrated library. Manifest, lakefile and axiom-log entries follow CI
confirmation.

**Not claimed.** Existence of a stationary point or basin at
general parameters; basin regularity derived from choices
(Stage 1330 interface); canonical-state coherence (Stage 1317
interface); household KKT data bound to this tuple (Stage 1321
interface); price formation beyond unit cost; a budget joined
to the path's dated stocks; whole-domain successor closure
(Stage 1324); uniqueness of path, selection or ownership split
outside the grant regime; governance chosen inside the loop;
welfare optimality beyond the Stage 1272 sufficiency scope;
any number about a real economy.
-/

noncomputable section

open Filter Topology
open DynamicComputeEquilibriumState
open EndogenousDateConsistency
open EndogenousFiniteHorizonExistence

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- **One economy.** Stage 1276 assumptions, the infinite
equilibrium on the basin paths, a finite equilibrium at every
horizon on literally the infinite paths, and the three named
interface hypotheses for Stages 1317, 1321 and 1330 as supplied
`Prop` fields with their proofs. Each field carries its own
type on its own line. -/
structure InfiniteReproducingEconomy where
  A : InfiniteCapstone.InfiniteAssumptions
    (I := I) (κ := κ) (J := J) (P := P)
  inf : FiniteToInfinite.InfiniteEndogenousEquilibrium
    A.par A.menu A.b
  inf_state : inf.state = A.B.state
  inf_sel : inf.sel = A.B.sel
  finite : ∀ T : ℕ, EndogenousEquilibrium A.par A.menu A.b T
  finite_state : ∀ T : ℕ, (finite T).state = inf.state
  finite_sel : ∀ T : ℕ, (finite T).sel = inf.sel
  finite_price : ∀ T : ℕ, (finite T).price = inf.price
  canonical1317 : Prop
  canonical1317_holds : canonical1317
  deterministic1321 : Prop
  deterministic1321_holds : deterministic1321
  convergence1330 : Prop
  convergence1330_holds : convergence1330


namespace InfiniteReproducingEconomy

/-- **Construction from the assumptions.** The infinite object
is Stage 1276 `basinEquilibrium`; each finite object is Stage
1271 `infinite_restricts_finite` applied to it, so the finite
paths are the infinite paths by the restriction theorem, not by
a coherence assumption. The three interface hypotheses are
supplied by the caller and carried unchanged. -/
def ofAssumptions
    (A : InfiniteCapstone.InfiniteAssumptions
      (I := I) (κ := κ) (J := J) (P := P))
    (canonical1317 : Prop) (deterministic1321 : Prop)
    (convergence1330 : Prop)
    (hcanonical : canonical1317)
    (hdeterministic : deterministic1321)
    (hconvergence : convergence1330) :
    InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P) where
  A := A
  inf := InfiniteCapstone.basinEquilibrium A
  inf_state := rfl
  inf_sel := rfl
  finite := fun (T : ℕ) => Classical.choose
    (FiniteToInfinite.infinite_restricts_finite A.par A.menu A.b
      (InfiniteCapstone.basinEquilibrium A) T)
  finite_state := fun (T : ℕ) => (Classical.choose_spec
    (FiniteToInfinite.infinite_restricts_finite A.par A.menu A.b
      (InfiniteCapstone.basinEquilibrium A) T)).1
  finite_sel := fun (T : ℕ) => (Classical.choose_spec
    (FiniteToInfinite.infinite_restricts_finite A.par A.menu A.b
      (InfiniteCapstone.basinEquilibrium A) T)).2.1
  finite_price := fun (T : ℕ) => (Classical.choose_spec
    (FiniteToInfinite.infinite_restricts_finite A.par A.menu A.b
      (InfiniteCapstone.basinEquilibrium A) T)).2.2
  canonical1317 := canonical1317
  canonical1317_holds := hcanonical
  deterministic1321 := deterministic1321
  deterministic1321_holds := hdeterministic
  convergence1330 := convergence1330
  convergence1330_holds := hconvergence

#print axioms InfiniteReproducingEconomy.ofAssumptions

omit [DecidableEq J] [Nonempty I] in
/-- **Finite restrictions equal the infinite limit.** At every
horizon and every date the finite equilibrium's state,
selection, price and Stage 1273 projection equal the infinite
equilibrium's; any two horizons agree at every date; and the
infinite paths are the basin paths. Equality of paths, not
coherence up to the horizon: the horizon enters nowhere. -/
theorem finite_restriction_eq_infinite
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) :
    (∀ (T t : ℕ), (E.finite T).state t = E.inf.state t ∧
      (E.finite T).sel t = E.inf.sel t ∧
      (E.finite T).price t = E.inf.price t ∧
      StationaryIntegratedPath.projState ((E.finite T).state t)
        = StationaryIntegratedPath.projState (E.inf.state t)) ∧
    (∀ (T T' t : ℕ), (E.finite T).state t
        = (E.finite T').state t ∧
      (E.finite T).sel t = (E.finite T').sel t ∧
      (E.finite T).price t = (E.finite T').price t) ∧
    ∀ t : ℕ, E.inf.state t = E.A.B.state t ∧
      E.inf.sel t = E.A.B.sel t := by
  refine ⟨fun (T t : ℕ) => ⟨by rw [E.finite_state T],
      by rw [E.finite_sel T], by rw [E.finite_price T],
      by rw [E.finite_state T]⟩,
    fun (T T' t : ℕ) => ⟨by rw [E.finite_state T,
        E.finite_state T'],
      by rw [E.finite_sel T, E.finite_sel T'],
      by rw [E.finite_price T, E.finite_price T']⟩,
    fun (t : ℕ) => ⟨by rw [E.inf_state], by rw [E.inf_sel]⟩⟩

#print axioms InfiniteReproducingEconomy.finite_restriction_eq_infinite

omit [DecidableEq J] [Nonempty I] in
/-- **Same tuple, every leg, at every date.** Domain
membership, derived regime, literal consistency and clearing
for the defined context at unit cost, production with the
spending share, household portfolio best response with the
allocation required by the goods identity, labour aggregation
at the fixed point, both accumulations by their investment
legs, the ownership share step on the simplex, and the operator
fill aggregating to firm demand in the supply best response —
all at `E.inf.state t` and `E.inf.sel t`, the one tuple. No
allocation, context or price is supplied from outside it. -/
theorem same_tuple_legs
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) (t : ℕ) :
    E.inf.state t ∈
        InvariantDomainAndTruncation.InvariantStates
          E.A.par E.A.menu E.A.b ∧
    DerivedRegime E.A.par E.A.b (E.inf.state t) (E.inf.sel t) ∧
    FiniteHorizonComputeEquilibriumExistence.DateConsistency
        E.A.par
        (InvariantDomainAndTruncation.truncationOf E.A.par E.A.b)
        (ctxOf E.A.par (E.inf.state t) (E.inf.sel t))
        (E.inf.state t).toDynamicState ∧
    ComputeMarketClearingMap.ClearingSelection E.A.par
        (InvariantDomainAndTruncation.truncationOf E.A.par E.A.b)
        (ctxOf E.A.par (E.inf.state t) (E.inf.sel t))
        (E.inf.state t).toDynamicState (E.inf.price t) ∧
    E.inf.price t
      = JointComputeFactorChoice.unitCost E.A.par.q E.A.par.a ∧
    outputAt E.A.par (E.inf.state t) (E.inf.sel t)
      = ComputeAugmentedProduction.Y E.A.par.A E.A.par.α
          E.A.par.γ (E.inf.state t).K (E.inf.sel t).L
          (computeQty E.A.par (E.inf.state t) (E.inf.sel t).L) ∧
    E.A.par.θ * expenditureAt E.A.par (E.inf.state t)
          (E.inf.sel t)
        = E.A.par.γ * outputAt E.A.par (E.inf.state t)
            (E.inf.sel t) ∧
    (E.inf.sel t).alloc
      ∈ HouseholdBestResponseCorrespondence.portfolioBR
          (goodsReturn E.A.par (E.inf.state t) (E.inf.sel t).L)
          (computeReturnOf E.A.par)
          (FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt E.A.par (E.inf.state t) (E.inf.sel t))
            (E.inf.sel t).retained) ∧
    (E.inf.sel t).alloc
      = FundingPortfolioAndGoodsClosure.allocRequired E.A.par.θ
          (outputAt E.A.par (E.inf.state t) (E.inf.sel t))
          (expenditureAt E.A.par (E.inf.state t) (E.inf.sel t))
          (GoodsComputeResourceConstraint.resourceCostOf
            E.A.par.q E.A.par.a
            (computeQty E.A.par (E.inf.state t)
              (E.inf.sel t).L)) ∧
    (E.inf.sel t).L = ∑ i, E.A.par.μ i * (E.inf.state t).ℓ i ∧
    (E.inf.sel t).L = EndogenousLabourAndHours.labourMap
        E.A.par (E.inf.state t).toDynamicState
        (computeQty E.A.par (E.inf.state t) (E.inf.sel t).L)
        (E.inf.sel t).L ∧
    (E.inf.state (t + 1)).K
      = (1 - E.A.par.δ) * (E.inf.state t).K
          + (E.inf.sel t).alloc ∧
    (E.inf.state (t + 1)).Kc
      = (1 - outflowRate E.A.par) * (E.inf.state t).Kc
          + FundingPortfolioAndGoodsClosure.invCOf E.A.par.ph
              (FundingPortfolioAndGoodsClosure.fundsOf
                (savingsAt E.A.par (E.inf.state t) (E.inf.sel t))
                (E.inf.sel t).retained)
              (E.inf.sel t).alloc ∧
    (E.inf.state (t + 1)).x = ConstrainedShares.stepK
        (E.inf.sel t).γi (E.inf.sel t).lamUsed E.A.par.κ
        (E.inf.state t).x ∧
    VotedOwnership.Simplex (E.inf.state t).x ∧
    (∑ j, (E.inf.sel t).x j)
      = computeQty E.A.par (E.inf.state t) (E.inf.sel t).L ∧
    (E.inf.sel t).x
      ∈ OperatorBestResponseCorrespondence.supplyBR E.A.par.q
          (fun _ => E.A.par.a)
          (OperatorSupplyAttainability.capOf
            (E.inf.state t).toDynamicState)
          (JointComputeFactorChoice.unitCost E.A.par.q
            E.A.par.a) := by
  have hregime : DerivedRegime E.A.par E.A.b (E.inf.state t)
      (E.inf.sel t) := E.inf.regime t
  have hident := FiniteToInfinite.limit_identification E.A.par
    E.A.V E.A.menu E.A.b E.inf E.A.hbK E.A.hbKc t
  obtain ⟨-, hK, hKc, hx, -, -, -, -, -⟩ := (E.inf.steps t).1
  refine ⟨E.inf.inDomain t, hregime, hident.2.1, hident.2.2,
    E.inf.price_eq t, rfl, ?_, hregime.hallocBR,
    hregime.hallocReq, hregime.hLeq, hregime.hfix, hK, hKc, hx,
    (E.inf.inDomain t).2.2.2.2.2.1, hregime.hxsum,
    hregime.hxBR⟩
  rw [hregime.hspend, mul_comm E.A.par.θ _,
    div_mul_cancel₀ _ hregime.hθ0.ne']

#print axioms InfiniteReproducingEconomy.same_tuple_legs

omit [DecidableEq J] [Nonempty I] in
/-- **The limit is the stationary tuple of the same economy.**
The one path converges componentwise to the Stage 1273
stationary tuple — goods and compute stocks, shares, hours,
serviceable slice, cash, reserve, derived labour, eventually
constant constitution and access (Stage 1274 through the basin
identification) — and at that tuple the allocation exactly
replaces depreciated goods capital, residual compute investment
exactly replaces outflow, shares are fixed by the share step,
and the spending share holds. Exact replacement is a property
of the limit tuple, not of every date. -/
theorem limit_is_stationary_tuple
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) :
    Tendsto (fun t => (E.inf.state t).K) atTop
        (𝓝 E.A.st.sStar.K) ∧
    Tendsto (fun t => (E.inf.state t).Kc) atTop
        (𝓝 E.A.st.sStar.Kc) ∧
    (∀ i : I, Tendsto (fun t => (E.inf.state t).x i) atTop
      (𝓝 (E.A.st.sStar.x i))) ∧
    (∀ i : I, Tendsto (fun t => (E.inf.state t).ℓ i) atTop
      (𝓝 (E.A.st.sStar.ℓ i))) ∧
    (∀ j : J,
      Tendsto (fun t => (E.inf.state t).stocks.serviceable j)
        atTop (𝓝 (E.A.st.sStar.stocks.serviceable j))) ∧
    Tendsto (fun t => (E.inf.state t).stocks.cash) atTop
        (𝓝 E.A.st.sStar.stocks.cash) ∧
    Tendsto (fun t => (E.inf.state t).stocks.reserve) atTop
        (𝓝 E.A.st.sStar.stocks.reserve) ∧
    Tendsto (fun t => (E.inf.sel t).L) atTop
        (𝓝 E.A.st.sel.L) ∧
    (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      (E.inf.state t).constitution
        = E.A.st.sStar.constitution) ∧
    (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      (E.inf.state t).access = E.A.st.sStar.access) ∧
    E.A.st.sel.alloc = E.A.par.δ * E.A.st.sStar.K ∧
    FundingPortfolioAndGoodsClosure.invCOf E.A.par.ph
        (FundingPortfolioAndGoodsClosure.fundsOf
          (savingsAt E.A.par E.A.st.sStar E.A.st.sel)
          E.A.st.sel.retained)
        E.A.st.sel.alloc
      = outflowRate E.A.par * E.A.st.sStar.Kc ∧
    E.A.st.sStar.x = ConstrainedShares.stepK E.A.st.sel.γi
        E.A.st.sel.lamUsed E.A.par.κ E.A.st.sStar.x ∧
    E.A.par.θ * expenditureAt E.A.par E.A.st.sStar E.A.st.sel
        = E.A.par.γ * outputAt E.A.par E.A.st.sStar
            E.A.st.sel := by
  have hconv := IntegratedConvergence.integrated_converges
    E.A.par E.A.menu E.A.b E.A.st E.A.B
  rw [← E.inf_state, ← E.inf_sel] at hconv
  obtain ⟨halloc, hinvC, hxfix, -, -, -, -⟩ :=
    StationaryIntegratedPath.stationary_balances E.A.par
      E.A.menu E.A.b E.A.st
  have hspend : E.A.par.θ
        * expenditureAt E.A.par E.A.st.sStar E.A.st.sel
      = E.A.par.γ * outputAt E.A.par E.A.st.sStar E.A.st.sel := by
    rw [E.A.st.regime.hspend, mul_comm E.A.par.θ _,
      div_mul_cancel₀ _ E.A.st.regime.hθ0.ne']
  exact ⟨hconv.1, hconv.2.1, hconv.2.2.1, hconv.2.2.2.1,
    hconv.2.2.2.2.1, hconv.2.2.2.2.2.1, hconv.2.2.2.2.2.2.1,
    hconv.2.2.2.2.2.2.2.1, hconv.2.2.2.2.2.2.2.2.1,
    hconv.2.2.2.2.2.2.2.2.2, halloc, hinvC, hxfix, hspend⟩

#print axioms InfiniteReproducingEconomy.limit_is_stationary_tuple

omit [DecidableEq J] in
/-- **Ownership limit in the grant regime, identified with the
stationary shares.** Under constant issuance `γ > 0` and
constant rule `lam < 1` along the path and the identification
`par.κ = weightsOf par`, the path's shares are the Stage
1181/1259 share path (Stage 1276 regime matching) and converge
to the unique interior stationary split, which equals the
stationary tuple's shares by uniqueness of limits against
`limit_is_stationary_tuple`, with the explicit floor. The
incompatible full-pro-rata concentration limit is a boundary
leg, not conjoined. -/
theorem ownership_grant_limit
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P))
    (γ lam : ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hγt : ∀ t : ℕ, (E.inf.sel t).γi = γ)
    (hlamt : ∀ t : ℕ, (E.inf.sel t).lamUsed = lam)
    (hid : E.A.par.κ = OwnershipShareMap.weightsOf E.A.par) :
    ∃ ss : I → ℝ, VotedOwnership.Simplex ss ∧
      ConstrainedShares.stepK γ lam
          (OwnershipShareMap.weightsOf E.A.par) ss = ss ∧
      (∀ i : I, Tendsto (fun t => (E.inf.state t).x i) atTop
        (𝓝 (ss i))) ∧
      ss = E.A.st.sStar.x ∧
      ∀ i : I, (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)
          ≤ ss i ∧ 0 < ss i := by
  obtain ⟨ss, hss, hfix, hconv, -, -, hfloor⟩ :=
    UnequalPatienceLimit.limit_grant_interior E.A.par γ lam
      hγ hl0 hl1 (fun j => E.A.V.hβi j)
  have hsimplex : VotedOwnership.Simplex (E.A.B.state 0).x :=
    (E.A.B.inDomain 0).2.2.2.2.2.1
  have hpath := InfiniteCapstone.basin_shares_eq_sharePath E.A
    γ lam
    (fun t => by rw [← E.inf_sel]; exact hγt t)
    (fun t => by rw [← E.inf_sel]; exact hlamt t) hid
  have hlim : ∀ i : I,
      Tendsto (fun t => (E.inf.state t).x i) atTop
        (𝓝 (ss i)) := by
    intro i
    have h := hconv (E.A.B.state 0).x hsimplex i
    refine h.congr fun t => ?_
    rw [E.inf_state, hpath t]
  refine ⟨ss, hss, hfix, hlim, ?_, hfloor⟩
  funext i
  exact tendsto_nhds_unique (hlim i)
    ((limit_is_stationary_tuple E).2.2.1 i)

#print axioms InfiniteReproducingEconomy.ownership_grant_limit

omit [DecidableEq J] [Nonempty I] in
/-- **Viability criterion, quantified over budgets.** Forever
viability iff every date clears, cumulative shortfall is
bounded by the opening compute stock above the floor, cumulative
net cash is solvent, and reserve never exceeds cash; and a
reserve covers a flow path iff prefix deficits are bounded with
exact reserve the prefix deficit (Stage 1275). This leg is
quantified over budgets: joining a budget to this economy's
dated stocks is not a landed identification and is not asserted
here. -/
theorem viability_criterion
    (_E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) :
    (∀ (bud : ComputeFirmBudgetPath.Budget)
        (Kc I' δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop)
        (Bnd : ℝ),
      (∀ t : ℕ, Kc (t + 1)
        = (1 - (δw t + δr t + δo t)) * Kc t + I' t) →
      (ViabilityForever.ViableForever bud Kc I' δw δr δo
          Clearing Bnd ↔
        (∀ t : ℕ, Clearing t) ∧
        (∀ t : ℕ, ∑ s ∈ Finset.range t,
            ComputeReplacementPolicy.shortfall Kc I' δw δr δo s
          ≤ Kc 0 - Bnd) ∧
        (∀ t : ℕ, 0 ≤ bud.cash0
          + ∑ s ∈ Finset.range t, bud.net s) ∧
        ∀ t : ℕ, bud.reserve t ≤ bud.cash t)) ∧
    ∀ (f : ℕ → ℝ) (R : ℝ),
      (∀ t : ℕ, 0 ≤ R + ∑ s ∈ Finset.range t, f s) ↔
        BddAbove (Set.range fun t =>
          -(∑ s ∈ Finset.range t, f s)) ∧
          ViabilityForever.prefixDeficit f ≤ R := by
  refine ⟨fun bud Kc I' δw δr δo Clearing Bnd hKcstep => ?_,
    fun f R => ViabilityForever.reserve_criterion f R⟩
  exact ViabilityForever.viable_forever_iff_cumulative
    (b := bud) (Kc := Kc) (I := I') (δw := δw) (δr := δr)
    (δo := δo) (Clearing := Clearing) (B := Bnd) hKcstep

#print axioms InfiniteReproducingEconomy.viability_criterion

omit [DecidableEq J] in
/-- **Headline: one infinite reproducing economy.** Finite
restrictions equal the infinite path at every date; every date
of the one tuple carries the production, household, investment,
ownership, operator and clearing legs; the path converges to
the stationary tuple where both replacements are exact;
transversality holds for every type and claim price equals
fundamental value under the named pricing hypothesis; the
grant-regime ownership limit is the stationary shares; the
viability criterion holds quantified over budgets; and the
three interface hypotheses for Stages 1317, 1321 and 1330 are
passed through as hypotheses, with exactly the content the
economy carries. -/
theorem infinite_reproducing_economy
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) :
    (∀ (T t : ℕ), (E.finite T).state t = E.inf.state t ∧
      (E.finite T).sel t = E.inf.sel t ∧
      (E.finite T).price t = E.inf.price t) ∧
    (∀ t : ℕ, E.inf.state t ∈
        InvariantDomainAndTruncation.InvariantStates
          E.A.par E.A.menu E.A.b ∧
      DerivedRegime E.A.par E.A.b (E.inf.state t)
        (E.inf.sel t) ∧
      E.inf.price t
        = JointComputeFactorChoice.unitCost E.A.par.q
            E.A.par.a ∧
      E.A.par.θ * expenditureAt E.A.par (E.inf.state t)
            (E.inf.sel t)
          = E.A.par.γ * outputAt E.A.par (E.inf.state t)
              (E.inf.sel t) ∧
      (E.inf.state (t + 1)).K
        = (1 - E.A.par.δ) * (E.inf.state t).K
            + (E.inf.sel t).alloc ∧
      (E.inf.state (t + 1)).x = ConstrainedShares.stepK
          (E.inf.sel t).γi (E.inf.sel t).lamUsed E.A.par.κ
          (E.inf.state t).x ∧
      VotedOwnership.Simplex (E.inf.state t).x) ∧
    Tendsto (fun t => (E.inf.state t).K) atTop
        (𝓝 E.A.st.sStar.K) ∧
    Tendsto (fun t => (E.inf.state t).Kc) atTop
        (𝓝 E.A.st.sStar.Kc) ∧
    (∀ i : I, Tendsto (fun t => (E.inf.state t).x i) atTop
      (𝓝 (E.A.st.sStar.x i))) ∧
    Tendsto (fun t => (E.inf.sel t).L) atTop
        (𝓝 E.A.st.sel.L) ∧
    E.A.st.sel.alloc = E.A.par.δ * E.A.st.sStar.K ∧
    (∀ i : I, TransversalityNoBubble.HouseholdTVC E.A.par
      E.A.menu E.A.b E.inf i) ∧
    (∀ i : I, FiatNoBubble.TVC
      (TransversalityNoBubble.sdfOf E.A.par i)
      (TransversalityNoBubble.claimPrice E.A.par E.A.menu E.A.b
        E.inf)) ∧
    (∀ i : I, FiatNoBubble.Prices
        (TransversalityNoBubble.sdfOf E.A.par i)
        (TransversalityNoBubble.claimPrice E.A.par E.A.menu
          E.A.b E.inf)
        (TransversalityNoBubble.dividendOf E.A.par E.A.menu
          E.A.b E.inf) →
      (∀ t : ℕ, 0 ≤ TransversalityNoBubble.dividendOf E.A.par
          E.A.menu E.A.b E.inf t) →
      ∀ t : ℕ, HasSum (fun k =>
          TransversalityNoBubble.sdfOf E.A.par i (t + k + 1)
            * TransversalityNoBubble.dividendOf E.A.par
                E.A.menu E.A.b E.inf (t + k + 1))
        (TransversalityNoBubble.sdfOf E.A.par i t
          * TransversalityNoBubble.claimPrice E.A.par E.A.menu
              E.A.b E.inf t)) ∧
    (∀ (γ lam : ℝ), 0 < γ → 0 ≤ lam → lam < 1 →
      (∀ t : ℕ, (E.inf.sel t).γi = γ) →
      (∀ t : ℕ, (E.inf.sel t).lamUsed = lam) →
      E.A.par.κ = OwnershipShareMap.weightsOf E.A.par →
      ∃ ss : I → ℝ, VotedOwnership.Simplex ss ∧
        ss = E.A.st.sStar.x ∧
        ∀ i : I, (1 - lam) * γ / (Fintype.card I : ℝ)
            / (1 + γ) ≤ ss i ∧ 0 < ss i) ∧
    E.canonical1317 ∧ E.deterministic1321 ∧
    E.convergence1330 := by
  have hfin := (finite_restriction_eq_infinite E).1
  have hlim := limit_is_stationary_tuple E
  refine ⟨fun (T t : ℕ) =>
      ⟨(hfin T t).1, (hfin T t).2.1, (hfin T t).2.2.1⟩,
    fun (t : ℕ) =>
      ⟨(same_tuple_legs E t).1, (same_tuple_legs E t).2.1,
        (same_tuple_legs E t).2.2.2.2.1,
        (same_tuple_legs E t).2.2.2.2.2.2.1,
        (same_tuple_legs E t).2.2.2.2.2.2.2.2.2.2.2.1,
        (same_tuple_legs E t).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (same_tuple_legs E t).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    hlim.1, hlim.2.1, hlim.2.2.1, hlim.2.2.2.2.2.2.2.1,
    hlim.2.2.2.2.2.2.2.2.2.2.1,
    (TransversalityNoBubble.tvc_derived E.A.par E.A.V E.A.menu
      E.A.b E.inf).1,
    (TransversalityNoBubble.tvc_derived E.A.par E.A.V E.A.menu
      E.A.b E.inf).2,
    fun i hprice hdiv t =>
      TransversalityNoBubble.claim_price_fundamental E.A.par
        E.A.V E.A.menu E.A.b E.inf i hprice hdiv t,
    fun γ lam hγ hl0 hl1 hγt hlamt hid =>
      ⟨(ownership_grant_limit E γ lam hγ hl0 hl1 hγt hlamt
          hid).choose,
        (ownership_grant_limit E γ lam hγ hl0 hl1 hγt hlamt
          hid).choose_spec.1,
        (ownership_grant_limit E γ lam hγ hl0 hl1 hγt hlamt
          hid).choose_spec.2.2.2.1,
        (ownership_grant_limit E γ lam hγ hl0 hl1 hγt hlamt
          hid).choose_spec.2.2.2.2⟩,
    E.canonical1317_holds, E.deterministic1321_holds,
    E.convergence1330_holds⟩

#print axioms InfiniteReproducingEconomy.infinite_reproducing_economy

omit [DecidableEq J] [Nonempty I] in
/-- **Boundaries (NEGATIVE).** The price on this tuple is the
unit-cost pin at every date, so no price discovery away from
unit cost is part of this economy; accumulation without
stationarity does not imply exact replacement, by exhibited
numbers (`δ = 1 / 2`, `K = 1`, `alloc = 1 / 4` accumulates to
`3 / 4`, not replacement `1 / 2`); and Stage 1276
`boundaries_m5` retained whole: pointwise convergence is not
uniform, the bubble clears without bounded positions, clearing
is not convergence, a permanent upkeep shock kills
forever-viability, full pro rata concentrates ownership,
viability is not welfare, and vote caps do not bound cash-flow
concentration. The grant regime of the headline and the
full-pro-rata regime of the boundary are different regimes and
are never conjoined. -/
theorem boundaries_negative
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) :
    (∀ t : ℕ, E.inf.price t
      = JointComputeFactorChoice.unitCost E.A.par.q
          E.A.par.a) ∧
    (∃ (δ K alloc K' : ℝ), K' = (1 - δ) * K + alloc ∧
      alloc ≠ δ * K ∧ K' ≠ K) ∧
    ((∀ t : ℕ, Tendsto
        (fun T : ℕ => if t ≤ T then (1 : ℝ) else 0)
        atTop (𝓝 1)) ∧
      ∀ T : ℕ, |(if T + 1 ≤ T then (1 : ℝ) else 0) - 1|
        = 1) ∧
    ¬ Tendsto
        (fun t => ComputeCapacityCycles.cycleK (1 / 2)
          (2 - 1 / 2) 1 2 t) atTop (𝓝 1) ∧
    Tendsto (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) atTop (𝓝 1) := by
  obtain ⟨hnonuniform, -, htwocycle, -, hconcentrate, -, -⟩ :=
    InfiniteCapstone.boundaries_m5
  refine ⟨fun t => E.inf.price_eq t,
    ⟨1 / 2, 1, 1 / 4, 3 / 4, by norm_num, by norm_num,
      by norm_num⟩,
    hnonuniform, htwocycle, hconcentrate⟩

#print axioms InfiniteReproducingEconomy.boundaries_negative

omit [DecidableEq J] in
/-- **Acceptance tests.** The acceptance table in theorem
form for one economy: finite restriction equals infinite at
horizon `0` and at every horizon, same-tuple legs at date `0`,
convergence to the stationary tuple with exact replacement,
transversality, the viability criterion, the three interface
hypotheses, and the boundary legs. Each entry is the headline
component or boundary it scores; the stage note's table records
which are derived, which conditional and which supplied. -/
theorem acceptance_tests
    (E : InfiniteReproducingEconomy (I := I) (κ := κ) (J := J)
      (P := P)) :
    (∀ (T t : ℕ), (E.finite T).state t = E.inf.state t) ∧
    E.inf.state 0 ∈
        InvariantDomainAndTruncation.InvariantStates
          E.A.par E.A.menu E.A.b ∧
    DerivedRegime E.A.par E.A.b (E.inf.state 0)
        (E.inf.sel 0) ∧
    Tendsto (fun t => (E.inf.state t).K) atTop
        (𝓝 E.A.st.sStar.K) ∧
    E.A.st.sel.alloc = E.A.par.δ * E.A.st.sStar.K ∧
    (∀ i : I, TransversalityNoBubble.HouseholdTVC E.A.par
      E.A.menu E.A.b E.inf i) ∧
    (∀ (f : ℕ → ℝ) (R : ℝ),
      (∀ t : ℕ, 0 ≤ R + ∑ s ∈ Finset.range t, f s) ↔
        BddAbove (Set.range fun t =>
          -(∑ s ∈ Finset.range t, f s)) ∧
          ViabilityForever.prefixDeficit f ≤ R) ∧
    E.canonical1317 ∧ E.deterministic1321 ∧
    E.convergence1330 ∧
    ¬ Tendsto
        (fun t => ComputeCapacityCycles.cycleK (1 / 2)
          (2 - 1 / 2) 1 2 t) atTop (𝓝 1) := by
  refine ⟨fun (T t : ℕ) =>
      ((finite_restriction_eq_infinite E).1 T t).1,
    (same_tuple_legs E 0).1, (same_tuple_legs E 0).2.1,
    (limit_is_stationary_tuple E).1,
    (limit_is_stationary_tuple E).2.2.2.2.2.2.2.2.2.2.1,
    (infinite_reproducing_economy E).2.2.2.2.2.2.2.1,
    (viability_criterion E).2,
    E.canonical1317_holds, E.deterministic1321_holds,
    E.convergence1330_holds,
    (boundaries_negative E).2.2.2.1⟩

#print axioms InfiniteReproducingEconomy.acceptance_tests

/-- **Non-vacuity witness.** The Stage 1256/1273 stationary
witness economy — unit stocks, derived labour `1 / 4`, compute
quantity `1`, output `4` — with the constant basin of Stage
1276 satisfies every field of `InfiniteAssumptions`; the three
interface hypotheses are instantiated by concrete statements
proved here: canonical projection of the stationary tuple
evaluated at unit stocks (Stage 1317 interface), derived regime
and derived step at every date of the constant path (Stage 1321
interface), and convergence of both stocks to `1` (Stage 1330
interface). The constructed economy's finite restrictions equal
its infinite path and the headline applies. The ownership
regime hypotheses are not instantiated — the witness selection
has zero issuance — as recorded in the header. Nothing is
proved vacuously. -/
theorem infinite_reproducing_witness :
    ∃ E : InfiniteReproducingEconomy (I := Fin 1)
        (κ := Fin 1) (J := Fin 1) (P := Unit),
      E.A.st.sel.L = 1 / 4 ∧ E.A.st.sStar.K = 1 ∧
      E.A.st.sStar.Kc = 1 ∧
      computeQty E.A.par E.A.st.sStar E.A.st.sel.L = 1 ∧
      outputAt E.A.par E.A.st.sStar E.A.st.sel = 4 ∧
      (∀ (T t : ℕ), (E.finite T).state t = E.inf.state t ∧
        (E.finite T).sel t = E.inf.sel t ∧
        (E.finite T).price t = E.inf.price t) ∧
      Tendsto (fun t => (E.inf.state t).K) atTop (𝓝 1) ∧
      Tendsto (fun t => (E.inf.state t).Kc) atTop (𝓝 1) ∧
      E.canonical1317 ∧ E.deterministic1321 ∧
      E.convergence1330 := by
  obtain ⟨par, V, menu, b, st, hbK, hbKc, -, hL, hCqty, hY, hK,
    hKc, -⟩ := StationaryIntegratedPath.stationary_witness
  have hδ0 : 0 < par.δ := V.toValid.hδ
  have hδ1 : par.δ < 1 := V.toValid.hδ1
  let B : IntegratedConvergence.Basin par menu b st :=
    { state := fun _ => st.sStar
      sel := fun _ => st.sel
      alloc := fun _ => par.δ
      q := 1 - par.δ
      inDomain := fun _ => st.inDomain
      regime := fun _ => st.regime
      step := fun _ => st.step_self
      reduced := by
        intro t
        show st.sStar.K = (1 - par.δ) * st.sStar.K + par.δ
        rw [hK]
        ring
      alloc_fix := by rw [hK]; ring
      map_mono := by
        intro a b' _ hab
        show (1 - par.δ) * a + par.δ
          ≤ (1 - par.δ) * b' + par.δ
        have h1 : (0 : ℝ) ≤ 1 - par.δ := by linarith
        linarith [mul_le_mul_of_nonneg_left hab h1]
      map_up := by
        intro K hKpos hKlt
        rw [hK] at hKlt
        show K < (1 - par.δ) * K + par.δ
        nlinarith [mul_pos hδ0 (sub_pos.mpr hKlt)]
      map_down := by
        intro K hKgt
        rw [hK] at hKgt
        show (1 - par.δ) * K + par.δ < K
        nlinarith [mul_pos hδ0 (sub_pos.mpr hKgt)]
      map_cont := by
        intro K _
        show ContinuousAt (fun K : ℝ => (1 - par.δ) * K + par.δ)
          K
        exact (continuousAt_const.mul continuousAt_id).add
          continuousAt_const
      map_contract := by
        intro K _
        show |(1 - par.δ) * K + par.δ - st.sStar.K|
          ≤ (1 - par.δ) * |K - st.sStar.K|
        rw [hK, show (1 - par.δ) * K + par.δ - 1
            = (1 - par.δ) * (K - 1) by ring, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - par.δ)]
      Kstar_pos := by rw [hK]; norm_num
      K_pos := fun _ => by rw [hK]; norm_num
      q_nonneg := by linarith
      q_lt_one := by linarith
      kc_gap := fun _ => by simp
      x_gap := fun _ _ => by simp
      ell_gap := fun _ _ => by simp
      serv_gap := fun _ _ => by simp
      cash_gap := fun _ => by simp
      reserve_gap := fun _ => by simp
      labour_gap := fun _ => by simp
      constitution_eventually := ⟨0, fun _ _ => rfl⟩
      access_eventually := ⟨0, fun _ _ => rfl⟩ }
  let A : InfiniteCapstone.InfiniteAssumptions (I := Fin 1)
      (κ := Fin 1) (J := Fin 1) (P := Unit) :=
    ⟨par, menu, b, V, hbK, hbKc, st, B⟩
  let E : InfiniteReproducingEconomy (I := Fin 1)
      (κ := Fin 1) (J := Fin 1) (P := Unit) :=
    ofAssumptions A
      ((StationaryIntegratedPath.projState st.sStar).1 = 1 ∧
        (StationaryIntegratedPath.projState st.sStar).2.1 = 1)
      (∀ t : ℕ, DerivedRegime par b (B.state t) (B.sel t) ∧
        Step' par (B.sel t) (B.state t) (B.state (t + 1)))
      (Tendsto (fun t => (B.state t).K) atTop (𝓝 1) ∧
        Tendsto (fun t => (B.state t).Kc) atTop (𝓝 1))
      ⟨hK, hKc⟩
      (fun _ => ⟨st.regime, st.step_self⟩)
      ⟨by
        show Tendsto (fun _ : ℕ => st.sStar.K) atTop (𝓝 1)
        rw [hK]
        exact tendsto_const_nhds,
       by
        show Tendsto (fun _ : ℕ => st.sStar.Kc) atTop (𝓝 1)
        rw [hKc]
        exact tendsto_const_nhds⟩
  have hlim := limit_is_stationary_tuple E
  refine ⟨E, hL, hK, hKc, hCqty, hY,
    (infinite_reproducing_economy E).1, ?_, ?_,
    E.canonical1317_holds, E.deterministic1321_holds,
    E.convergence1330_holds⟩
  · have hKlim := hlim.1
    rwa [show E.A.st.sStar.K = 1 from hK] at hKlim
  · have hKclim := hlim.2.1
    rwa [show E.A.st.sStar.Kc = 1 from hKc] at hKclim

#print axioms InfiniteReproducingEconomy.infinite_reproducing_witness

/-- **Headline witness. OPEN multi-agent witness.** Applying
`infinite_reproducing_economy` at the concrete economy gives
finite restrictions equal to the infinite path at every horizon
and date. Labour is `1 / 4`. Goods capital tends to `1`. The
witness has one household type. A multi-agent witness is OPEN.
The label stays PARTIAL. -/
theorem infinite_reproducing_economy_witness :
    ∃ E : InfiniteReproducingEconomy (I := Fin 1)
        (κ := Fin 1) (J := Fin 1) (P := Unit),
      E.A.st.sel.L = 1 / 4 ∧
      (∀ (T t : ℕ), (E.finite T).state t = E.inf.state t ∧
        (E.finite T).sel t = E.inf.sel t ∧
        (E.finite T).price t = E.inf.price t) ∧
      Tendsto (fun t => (E.inf.state t).K) atTop (𝓝 1) ∧
      E.canonical1317 ∧ E.deterministic1321 ∧
      E.convergence1330 := by
  obtain ⟨E, hL, -, -, -, -, -, hlimK, -, hc, hd, hconv⟩ :=
    infinite_reproducing_witness
  exact ⟨E, hL, (infinite_reproducing_economy E).1, hlimK, hc,
    hd, hconv⟩

#print axioms
  InfiniteReproducingEconomy.infinite_reproducing_economy_witness

end InfiniteReproducingEconomy
