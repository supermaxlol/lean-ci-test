/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** NEGATIVE-superseded. VACUOUS headline. Consistency hypothesis is unsatisfiable by Stage 1247. Existence is OPEN. Per-date clearing remains conditional on supplied attainability and boundary signs.

-/
import ComputeBudgetWalrasConsistency
import ContractGovernanceCorrespondence
import ComputeProjectViabilityPath
import TiedBottleneckRentAllocation
import StationaryProductiveComputePath

/-!
Status: NEGATIVE-superseded. VACUOUS. Existence is OPEN. Stage 1247 audit shows the consistency hypothesis is unsatisfiable. This is not a former headline.
# Finite-horizon compute equilibrium existence (Stage 1244)

The former existence headline, in restricted form. It is VACUOUS as stated. Stage 1247 proves its consistency hypothesis unsatisfiable. Existence is OPEN. Stages 1237–1243 built the joined state, the feasible set
and its invariance, the best-response correspondences, the
excess-demand map and its Walras identity. This stage joins them
over a finite horizon: feasible states, a clearing price at every
date before the horizon, admissible steps, constitution and
access fixed throughout, and a named terminal condition.

**The engine, and why it is scalar.** Stage 1242's map has one
price: the compute price, with goods as numéraire. Stage 1243's
Walras weights are `(1, p, p, -1)`: the funding component enters
with a minus sign, since it is investment less funds: so the
weights are not a simplex price vector, and the set-valued
Gale–Nikaido–Debreu engine, whose hypothesis is Walras at simplex
prices for a correspondence on price vectors, does not apply to
the landed map without redefining it. Exact clearing also pins
the price: Stage 1174 `JointClearing` carries the price-cost
field, so an exactly clearing price is unit cost, and the
consistency conditions that make the four components vanish
together are real hypotheses, named below, not consequences of a
fixed-point argument. What the fixed point does derive is the
compute-market price: household compute demand `θ * e / p`
against firm derived demand `Cstar p`, both singletons and
continuous on the truncated box (Stages 1239/1240), with boundary
signs supplied as the truncation hypothesis. That is the
one-dimensional Poincaré–Miranda / intermediate-value step, and
it is the only fixed point the landed map supports honestly. No
GND module is imported; the deviation from the design sketch,
which preferred the set-valued GND lineage, is recorded here and
in the stage note: importing it would either leave it unused or
force a redefinition of the Stage 1242 map, and neither is
honest. The free-disposal inequality form a GND argument would
deliver, and its distance from exact clearing, is stated in
`existence_scope`.

**What is supplied, what is derived.** Supplied: parameters and
their validity, the truncation, the initial feasible state, the
per-date clearing contexts, the terminal condition form, and —
per date and feasible state, as the named `DateConsistency`
structure: labour aggregation, positivity, the two boundary
signs for the compute market, and attainability at any
compute-clearing price: a supply best response aggregating to
firm demand, a portfolio split funding the investment legs, the
goods-market identity, and compute investment within the
invariance bound. Each clause traces to a Stage 1239–1243
boundary failure: demand blow-up at price zero (positive floor),
empty household best response at full taste (`θ < 1`), supply
ties and capacity (attainable dispatch), portfolio corners
(funding split), the goods identity that Walras alone does not
force (Stage 1243 `walras_not_clearing`), and truncation caps
(Stage 1238 invariance bounds). Derived: the clearing price at
every date, the successor state, feasibility and fixed rule
along the whole path by Stage 1238 invariance, and the
identification of the resulting path with the programme's
economy: Stage 1174 `JointClearing`, Stage 1155 `ClearsAt`,
Stage 1173 `Funding`, the derived spending share, and the Stage
1024 finite-horizon projection.

**Results.**
* `FiniteHorizonEquilibrium`: data plus proof fields over the
  Stage 1237 state: state and price paths, the supplied context
  path, feasibility, boxed prices, Stage 1242 clearing selections,
  Stage 1237 steps, constitution and access fixed, terminal
  condition named. No new economy bundle.
* `DateConsistency`: the per-date named hypotheses, each field
  on its own line with its own type.
* `per_date_clearing_exists`: one date of the joined economy
  clears: intermediate value on household-versus-firm compute
  excess demand over the price box, attainability for the supply,
  goods and funding components, and an explicit successor state
  stepping at the supplied issuance rule with constitution and
  access unchanged.
* `finite_horizon_equilibrium_of_unsatisfiable_consistency` (VACUOUS, not a former headline): induction
  over the horizon through Stage 1238 invariance. Every
  hypothesis is named; the hypothesis list is part of the
  theorem's honesty.
* `equilibrium_identification`: a finite-horizon equilibrium is
  the programme's economy, not an abstract fixed point: per-date
  `JointClearing` / `ClearsAt` / `Funding` under the Stage 1242
  identification hypotheses, the spending share derived, and the
  Stage 1024 `Finite T` projection under its named legs.
* `stationary_regression`: a constant feasible clearing state is
  a finite-horizon equilibrium at every horizon, and stationary
  aggregates are unique in the Stage 1175 form: the distribution
  is not pinned, which is Stage 1245's question.
* `existence_scope`: the boundary stated as theorems —
  restriction to shorter horizons, boundary prices are not joint
  clearing away from unit cost (Stage 1242), rule choice allows
  no fake convexity (Stage 1241), and the Walras inequality in
  the form Stage 1243 derived it. Finite horizon and fixed rule
  are essential, not conveniences.
* `existence_not_uniqueness` (NEGATIVE): dispatch ties and tied
  bottleneck rents persist alongside one and the same equilibrium
  transition: existence does not pin the equilibrium.
* `existence_not_viability` (NEGATIVE): clearing at every date
  of the horizon does not imply surviving: finite reserve with
  negative upkeep exits viability at some horizon (Stage 1156),
  which is Stage 1246's question.

**Built on.** Stage 1237 (`DynamicState`, `Step`, `StepWith`,
`Selection`, `ParamsValid`, `state_projection_1024`,
`step_determinacy_boundary`); Stage 1238 (`Truncation`,
`PriceBox`, `FeasibleStates`, `feasible_invariant`); Stage 1239
(`firmDemandBR`, `supplyBR`); Stage 1240 (`householdDemandBR`,
`portfolioBR`); Stage 1241 (`no_fake_convexity`); Stage 1242
(`ClearingContext`, `excessDemand`, `ClearingSelection`,
`clearing_identification`, `clearing_spending_share`,
`boundary_price_not_clearing`); Stage 1243 (`walrasValue`,
`BudgetConsistent`, `walras_inequality`); Stage 1174
(`JointClearing` through Stage 1242); Stage 1155 (`ClearsAt`
through Stage 1242); Stage 1173 (`Funding` through Stage 1242);
Stage 1156 (`Viable`, `finite_reserve_negative_upkeep`); Stage
1160 (`tied_split_not_pinned`); Stage 1175 (`stationary_unique`);
Stage 1024 (`ProductiveOwnershipEconomy.Finite` through Stage
1237). Stage 1216's supplied-demand Brouwer existence is the
comparison case: there demand continuity and boundary conditions
are supplied for a supplied demand form; here the demand forms
are the landed best responses and the boundary signs are named
per date, but attainability and goods consistency are supplied
where Stage 1216 supplies its demand system. Neither is general
equilibrium existence.

**Status: NEGATIVE-superseded. VACUOUS headline. Existence OPEN.** Restricted form throughout: fixed
constitution and access within the horizon (endogenous amendment
is Stage 1241's discrete correspondence, where convexity fails);
supplied context path, shock and history path inside the budget
and book; supplied terminal condition form, assumed to hold at
every feasible state; truncation with named boundary signs and
invariance bounds, not a proved non-binding argument; interior
taste and positive price floor. Retained opens: endogenous
amendment or access change within the horizon, stochastic
general CRRA existence, infinite horizon, an invariant law for
compute capital, LP shadow-price existence under binding shared
inputs, identity uniqueness in the world, metering truth,
almost-sure ruin.

**Not claimed.** General equilibrium existence for the joined
economy, uniqueness, viability, stability, welfare, or any
number about a real economy.
-/

namespace FiniteHorizonComputeEquilibriumExistence

open Finset

variable {I κ J P ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Fintype ι]

/-- A finite-horizon equilibrium of the joined economy: state,
price and supplied context paths, feasibility at every date up
to the horizon, boxed prices and Stage 1242 clearing selections
before it, Stage 1237 steps, constitution and access fixed
throughout, and the named terminal condition at the horizon.
Data plus proof fields over the Stage 1237 state, following the
Stage 1176/1186 precedent; the terminal condition is a supplied
predicate parameter, stated in the stage note, never hidden.
Each field carries its own type on its own line. -/
structure FiniteHorizonEquilibrium
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation) (T : ℕ)
    (Terminal :
      DynamicComputeEquilibriumState.DynamicState I P → Prop)
    where
  state : ℕ → DynamicComputeEquilibriumState.DynamicState I P
  price : ℕ → ℝ
  ctx : ℕ → ComputeMarketClearingMap.ClearingContext J ι
  feasible : ∀ t ≤ T,
    state t ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr
  price_mem : ∀ t < T,
    price t ∈ ComputeFeasibleStateInvariant.PriceBox tr
  clears : ∀ t < T,
    ComputeMarketClearingMap.ClearingSelection par tr (ctx t)
      (state t) (price t)
  steps : ∀ t < T,
    DynamicComputeEquilibriumState.Step par (state t)
      (state (t + 1))
  rule_fixed : ∀ t ≤ T,
    (state t).constitution = (state 0).constitution ∧
      (state t).access = (state 0).access
  terminal : Terminal (state T)

#print axioms FiniteHorizonComputeEquilibriumExistence.FiniteHorizonEquilibrium

/-- The per-date named consistency hypotheses at parameters,
truncation, context and state: labour aggregates from hours;
labour, expenditure and funds are positive or non-negative as
the correspondences require; goods investment is non-negative
and within the Stage 1238 invariance bound; saving and retained
cash are non-negative; the compute market has the boundary
signs on the price box: household compute demand covers firm
demand at the floor and is covered by it at the cap, the
truncation hypothesis in named form; and at any price where
household and firm compute demand agree, the remaining
components are attainable together: a supply best response
aggregating to firm demand, a portfolio split, the goods-market
identity, the funding identity, and compute investment in units
non-negative, within the invariance bound, and costing exactly
the compute allocation of funds at the hardware price. Every
clause traces to a Stage 1239–1243 boundary failure; none is
hidden in the former headline's proof. Each field carries its
own type on its own line. -/
structure DateConsistency
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P) : Prop
    where
  labour_eq : ctx.labour = ∑ i, par.μ i * s.ℓ i
  labour_pos : 0 < ctx.labour
  expenditure_pos : 0 < ctx.expenditure
  cap_nonneg : ∀ j, 0 ≤ ctx.cap j
  funds_nonneg : 0 ≤ ctx.funds
  invGoods_nonneg : 0 ≤ ctx.invGoods
  invGoods_le : ctx.invGoods ≤ par.δ * tr.Kmax
  savings_nonneg : 0 ≤ ctx.savings
  retained_nonneg : 0 ≤ ctx.retained
  boundary_low :
    FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
        ctx.labour tr.pmin
      ≤ par.θ * ctx.expenditure / tr.pmin
  boundary_high :
    par.θ * ctx.expenditure / tr.pmax
      ≤ FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
          ctx.labour tr.pmax
  attainable : ∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
    par.θ * ctx.expenditure / p
        = FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
            ctx.labour p →
      ∃ (x : J → ℝ) (alloc invC : ℝ),
        x ∈ OperatorBestResponseCorrespondence.supplyBR
          ctx.inputPrice ctx.req ctx.cap p ∧
        (∑ j, x j)
          = FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
              ctx.labour p ∧
        alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
          ctx.Rg ctx.Rc ctx.funds ∧
        (1 - par.θ) * ctx.expenditure + ctx.invGoods
            + GoodsComputeResourceConstraint.resourceCostOf
                par.q par.a
                (FirmOptimalComputeDemand.Cstar par.A par.α par.γ
                  s.K ctx.labour p)
            - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                ctx.labour
                (FirmOptimalComputeDemand.Cstar par.A par.α par.γ
                  s.K ctx.labour p)
          = 0 ∧
        ctx.invGoods + (ctx.funds - alloc)
          = ctx.savings + ctx.retained ∧
        0 ≤ invC ∧
        invC ≤ DynamicComputeEquilibriumState.outflowRate par
          * tr.Kcmax ∧
        par.ph * invC = ctx.funds - alloc

#print axioms FiniteHorizonComputeEquilibriumExistence.DateConsistency

omit [DecidableEq I] [DecidableEq J] in
/-- **One date clears.** At a feasible state with positive goods
capital, interior taste, a positive price floor and per-date
consistency, some boxed price clears the Stage 1242 map and the
state steps admissibly at the supplied issuance rule to an
explicit successor with constitution and access unchanged and
investment within the Stage 1238 invariance bounds. The price
is derived, by intermediate value on household-versus-firm
compute excess demand; the supply, goods and funding components
are the named attainability clause at that price. -/
theorem per_date_clearing_exists
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (hK : 0 < s.K) (hθ0 : 0 < par.θ) (hθ1 : par.θ < 1)
    (hpmin : 0 < tr.pmin) (hp : tr.pmin ≤ tr.pmax)
    (hc : DateConsistency par tr ctx s) :
    ∃ (p : ℝ)
      (s' : DynamicComputeEquilibriumState.DynamicState I P)
      (sel : DynamicComputeEquilibriumState.Selection),
      p ∈ ComputeFeasibleStateInvariant.PriceBox tr ∧
      ComputeMarketClearingMap.ClearingSelection par tr ctx s p ∧
      DynamicComputeEquilibriumState.StepWith par sel s s' ∧
      0 ≤ sel.γi ∧ 0 ≤ sel.invG ∧
      sel.invG ≤ par.δ * tr.Kmax ∧
      0 ≤ sel.invC ∧
      sel.invC
        ≤ DynamicComputeEquilibriumState.outflowRate par
            * tr.Kcmax ∧
      sel.lamUsed = par.lam ∧
      s'.constitution = s.constitution ∧
      s'.access = s.access := by
  have hfirm := OperatorBestResponseCorrespondence.firmDemandBR_singleton_continuous par.A par.α par.γ s.K
      ctx.labour 0 0 tr.pmin tr.pmax V.toValid.hA hK
      hc.labour_pos V.hγ V.hγ1 hpmin
  have hcont : ContinuousOn
      (fun p => par.θ * ctx.expenditure / p
        - FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
            ctx.labour p)
      (ComputeFeasibleStateInvariant.PriceBox tr) :=
    (continuousOn_const.div continuousOn_id
      (fun p hpbox => ne_of_gt
        (lt_of_lt_of_le hpmin hpbox.1))).sub hfirm.2.1
  have hmem : (0 : ℝ) ∈ Set.Icc
      (par.θ * ctx.expenditure / tr.pmax
        - FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
            ctx.labour tr.pmax)
      (par.θ * ctx.expenditure / tr.pmin
        - FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
            ctx.labour tr.pmin) :=
    ⟨by linarith [hc.boundary_high],
      by linarith [hc.boundary_low]⟩
  obtain ⟨p, hpbox, hp0⟩ :=
    intermediate_value_Icc' hp hcont hmem
  have hppos : 0 < p := lt_of_lt_of_le hpmin hpbox.1
  have hcompute : par.θ * ctx.expenditure / p
      = FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
          ctx.labour p := by
    have h := hp0
    dsimp only at h
    linarith [h]
  obtain ⟨x, alloc, invC, hx, hxsum, halloc, hgoods, hfund,
    hinvC0, hinvC, -⟩ := hc.attainable p hpbox hcompute
  have hhouse := HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0}
    (θ := par.θ) (pmin := tr.pmin) (pmax := tr.pmax) hθ0 hθ1 hpmin
  have hgc : (HouseholdComputeDemand.goodsDemand par.θ
        ctx.expenditure,
      HouseholdComputeDemand.computeDemand par.θ p
        ctx.expenditure)
      ∈ HouseholdBestResponseCorrespondence.householdDemandBR
          par.θ p ctx.expenditure := by
    rw [(hhouse.1 p ctx.expenditure hpbox
      hc.expenditure_pos).1]
    exact Set.mem_singleton _
  refine ⟨p,
    ⟨(1 - par.δ) * s.K + ctx.invGoods,
      (1 - DynamicComputeEquilibriumState.outflowRate par) * s.Kc
        + invC,
      ConstrainedShares.stepK 0 par.lam par.κ s.x,
      s.ℓ, s.budget, s.constitution, s.access, s.book⟩,
    ⟨ctx.labour, ctx.invGoods, invC, 0, par.lam⟩,
    hpbox, ⟨hpbox, ?_⟩, ?_, le_refl 0, hc.invGoods_nonneg,
    hc.invGoods_le, hinvC0, hinvC, rfl, rfl, rfl⟩
  · refine ⟨(HouseholdComputeDemand.goodsDemand par.θ
          ctx.expenditure,
        HouseholdComputeDemand.computeDemand par.θ p
          ctx.expenditure),
      FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
        ctx.labour p,
      x, alloc, hgc, Set.mem_singleton _, hx, halloc, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      try dsimp only [HouseholdComputeDemand.goodsDemand,
        HouseholdComputeDemand.computeDemand]
    · exact hgoods.symm
    · linarith [hcompute]
    · linarith [hxsum]
    · linarith [hfund]
  · refine ⟨hc.labour_eq.symm, rfl, rfl, rfl, Or.inl rfl, rfl,
      rfl, Or.inl rfl, Or.inl rfl⟩

#print axioms FiniteHorizonComputeEquilibriumExistence.per_date_clearing_exists

omit [DecidableEq I] [DecidableEq J] in
/-- **Finite-horizon equilibrium existence, restricted form.**
Under parameter validity, interior taste, a positive price
floor, a feasible initial state, a supplied context path whose
per-date consistency holds at every feasible state with the
initial constitution and access, and a terminal condition
holding at every feasible state, a finite-horizon equilibrium
exists at every horizon. The proof is per-date clearing plus
induction through Stage 1238 invariance; constitution and
access never change, so the fixed-rule hypothesis is met by
construction rather than by amendment. Every hypothesis is
named; none is discharged by the fixed point. -/
theorem finite_horizon_equilibrium_of_unsatisfiable_consistency [Nonempty I]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (tr : ComputeFeasibleStateInvariant.Truncation) (T : ℕ)
    (Terminal :
      DynamicComputeEquilibriumState.DynamicState I P → Prop)
    (ctx : ℕ → ComputeMarketClearingMap.ClearingContext J ι)
    (s0 : DynamicComputeEquilibriumState.DynamicState I P)
    (hs0 : s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates
      par tr)
    (hθ0 : 0 < par.θ) (hθ1 : par.θ < 1)
    (hpmin : 0 < tr.pmin) (hp : tr.pmin ≤ tr.pmax)
    (hcons : ∀ (t : ℕ)
      (s : DynamicComputeEquilibriumState.DynamicState I P),
      s ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
      s.constitution = s0.constitution →
      s.access = s0.access →
      0 < s.K ∧ DateConsistency par tr (ctx t) s)
    (hterm : ∀ s : DynamicComputeEquilibriumState.DynamicState
        I P,
      s ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
      Terminal s) :
    ∃ eq : FiniteHorizonEquilibrium (ι := ι) par tr T Terminal,
      eq.state 0 = s0 ∧ eq.ctx = ctx := by
  have key : ∀ (t : ℕ)
      (s : DynamicComputeEquilibriumState.DynamicState I P),
      ∃ (p : ℝ)
        (s' : DynamicComputeEquilibriumState.DynamicState I P),
        s ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
        s.constitution = s0.constitution →
        s.access = s0.access →
        p ∈ ComputeFeasibleStateInvariant.PriceBox tr ∧
        ComputeMarketClearingMap.ClearingSelection par tr
          (ctx t) s p ∧
        DynamicComputeEquilibriumState.Step par s s' ∧
        s' ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr ∧
        s'.constitution = s0.constitution ∧
        s'.access = s0.access := by
    intro t s
    by_cases h : s ∈ ComputeFeasibleStateInvariant.FeasibleStates
          par tr ∧
        s.constitution = s0.constitution ∧
        s.access = s0.access
    · obtain ⟨hs, hconst, hacc⟩ := h
      obtain ⟨hK, hc⟩ := hcons t s hs hconst hacc
      obtain ⟨p, s', sel, hpbox, hclear, hstep, hγi, hinvG0,
        hinvG, hinvC0, hinvC, -, hconst', hacc'⟩ :=
        per_date_clearing_exists par V tr (ctx t) s hK hθ0 hθ1
          hpmin hp hc
      have hgov : ComputeFeasibleStateInvariant.GovRanges
          s'.constitution s'.access := by
        rw [hconst', hacc']
        exact hs.2.2.2.2.2.2.2.1
      have hfeas' := (ComputeFeasibleStateInvariant.feasible_invariant.{_, _, _, _, 0}
        par V tr s s' hs sel hstep hγi
          hinvG0 hinvG hinvC0 hinvC hgov).1
      exact ⟨p, s', fun _ _ _ =>
        ⟨hpbox, hclear, ⟨sel, hstep⟩, hfeas',
          by rw [hconst', hconst], by rw [hacc', hacc]⟩⟩
    · exact ⟨tr.pmin, s, fun hs hconst hacc =>
        absurd ⟨hs, hconst, hacc⟩ h⟩
  choose priceOf F hF using key
  have hinv : ∀ t,
      (Nat.rec (motive := fun _ =>
          DynamicComputeEquilibriumState.DynamicState I P)
        s0 (fun t st => F t st) t)
        ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr ∧
      (Nat.rec (motive := fun _ =>
          DynamicComputeEquilibriumState.DynamicState I P)
        s0 (fun t st => F t st) t).constitution
        = s0.constitution ∧
      (Nat.rec (motive := fun _ =>
          DynamicComputeEquilibriumState.DynamicState I P)
        s0 (fun t st => F t st) t).access = s0.access := by
    intro t
    induction t with
    | zero => exact ⟨hs0, rfl, rfl⟩
    | succ t ih =>
      have h := hF t _ ih.1 ih.2.1 ih.2.2
      exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  refine ⟨⟨fun t => Nat.rec (motive := fun _ =>
        DynamicComputeEquilibriumState.DynamicState I P)
        s0 (fun t st => F t st) t,
      fun t => priceOf t (Nat.rec (motive := fun _ =>
        DynamicComputeEquilibriumState.DynamicState I P)
        s0 (fun t st => F t st) t),
      ctx,
      fun t _ => (hinv t).1,
      fun t _ => (hF t _ (hinv t).1 (hinv t).2.1
        (hinv t).2.2).1,
      fun t _ => (hF t _ (hinv t).1 (hinv t).2.1
        (hinv t).2.2).2.1,
      fun t _ => (hF t _ (hinv t).1 (hinv t).2.1
        (hinv t).2.2).2.2.1,
      fun t _ => ⟨(hinv t).2.1, (hinv t).2.2⟩,
      hterm _ (hinv T).1⟩, rfl, rfl⟩

#print axioms FiniteHorizonComputeEquilibriumExistence.finite_horizon_equilibrium_of_unsatisfiable_consistency

omit [DecidableEq I] in
/-- **Identification.** A finite-horizon equilibrium is the
programme's economy: at every date before the horizon, under
the Stage 1242 identification hypotheses: price at unit cost,
non-negative investment, saving and retained cash, operator
costs identified, attainable dispatch: its tuple satisfies
Stage 1174 `JointClearing`, Stage 1155 `ClearsAt` and Stage
1173 `Funding`; the household spending share is derived, not
assumed; and under the Stage 1237 within-period legs its goods
path projects to Stage 1024's `Finite T` predicate. -/
theorem equilibrium_identification
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (tr : ComputeFeasibleStateInvariant.Truncation) (T : ℕ)
    (Terminal :
      DynamicComputeEquilibriumState.DynamicState I P → Prop)
    (eq : FiniteHorizonEquilibrium (ι := ι) par tr T Terminal)
    (hpmin : 0 < tr.pmin) :
    (∀ t < T,
      eq.price t
          = JointComputeFactorChoice.unitCost par.q par.a →
      0 ≤ (eq.ctx t).invGoods → 0 ≤ (eq.ctx t).savings →
      0 ≤ (eq.ctx t).retained →
      (∀ j, (eq.ctx t).cost j
        = HeterogeneousComputeOperators.unitCostOp
            (eq.ctx t).inputPrice (eq.ctx t).req j) →
      (∀ x ∈ OperatorBestResponseCorrespondence.supplyBR
          (eq.ctx t).inputPrice (eq.ctx t).req (eq.ctx t).cap
          (eq.price t),
        (∀ k, ∑ j, (eq.ctx t).req j k * x j
            ≤ (eq.ctx t).inputs k) ∧
        ∃ lam, CostBasedComputeDispatch.MeritOrder
            (eq.ctx t).cost (eq.ctx t).cap x lam ∧
          lam ≤ eq.price t ∧
          ((∃ j, x j < (eq.ctx t).cap j) →
            eq.price t = lam)) →
      eq.price t ∈ ComputeFeasibleStateInvariant.PriceBox tr ∧
      ∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc w r : ℝ),
        gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
            par.θ (eq.price t)
              (eq.ctx t).expenditure ∧
        alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
          (eq.ctx t).Rg (eq.ctx t).Rc (eq.ctx t).funds ∧
        JointGoodsLabourComputeClearing.JointClearing
          par.A par.α par.γ (eq.state t).K (eq.ctx t).labour C
          w r (eq.price t) gc.1 (eq.ctx t).invGoods
          (eq.price t * gc.2) par.q par.a ∧
        DynamicOperatorMarketClearing.ClearsAt (eq.ctx t).cost
          (eq.ctx t).cap (eq.ctx t).req (eq.ctx t).inputs
          (eq.price t * gc.2) (eq.price t) gc.2 x ∧
        FirmComputeInvestmentFunding.Funding (eq.ctx t).savings
          (eq.ctx t).retained (eq.ctx t).invGoods
          ((eq.ctx t).funds - alloc)) ∧
    (∀ t < T, 0 < (eq.state t).K → 0 < (eq.ctx t).labour →
      0 < par.θ → par.θ < 1 → 0 < (eq.ctx t).expenditure →
      par.θ * (eq.ctx t).expenditure
        = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ
            (eq.state t).K (eq.ctx t).labour
            (FirmOptimalComputeDemand.Cstar par.A par.α par.γ
              (eq.state t).K (eq.ctx t).labour (eq.price t))) ∧
    (∀ (L w r γi : ℕ → ℝ),
      (∀ t, ∃ sel : DynamicComputeEquilibriumState.Selection,
        DynamicComputeEquilibriumState.StepWith par sel
          (eq.state t) (eq.state (t + 1)) ∧
        sel.L = L t ∧ sel.γi = γi t ∧ sel.lamUsed = par.lam ∧
        sel.invG = par.s * FactorPrices.output par.A par.α
          (eq.state t).K (L t)) →
      (∀ t ≤ T, 0 < (eq.state t).K) →
      (∀ t ≤ T, 0 < L t) →
      (∀ t ≤ T, ∀ i, 0 ≤ (eq.state t).ℓ i) →
      (∀ t ≤ T, ∀ i, HouseholdPlan.Intra (w t) (par.φ i)
        (par.m i + w t * (eq.state t).ℓ i) ((eq.state t).ℓ i)) →
      (∀ t ≤ T, w t = FactorPrices.wage par.A par.α
        ((eq.state t).K) (L t)) →
      (∀ t ≤ T, r t = FactorPrices.rent par.A par.α
        ((eq.state t).K) (L t)) →
      (∀ t < T, γi t = EnterpriseInvest.issueRate par.δ
        ((eq.state t).K)
        (EnterpriseInvest.invest par.δ ((eq.state t).K)
          ((eq.state (t + 1)).K))) →
      (∀ t ≤ T, VotedOwnership.Simplex (eq.state t).x) →
      par.toProductiveOwnershipEconomy.Finite T
        (fun t => (eq.state t).K) L w r γi
        (fun t => (eq.state t).ℓ) (fun t => (eq.state t).x)) := by
  refine ⟨fun t ht hprice hinv hsav hret hcost hdispatch => ?_,
    fun t ht hK hL hθ0 hθ1 he => ?_,
    fun L w r γi hsel hK hL hℓ hhours hwage hrent hissue
      hsimplex =>
      (DynamicComputeEquilibriumState.state_projection_1024
        par V eq.state T L w r γi hsel hK hL hℓ hhours hwage
        hrent hissue hsimplex).1⟩
  · have hp : 0 < eq.price t :=
      lt_of_lt_of_le hpmin (eq.price_mem t ht).1
    exact (ComputeMarketClearingMap.clearing_identification
      par tr (eq.ctx t) (eq.state t) (eq.price t) hp hprice
      hinv hsav hret hcost hdispatch).mp (eq.clears t ht)
  · exact ComputeMarketClearingMap.clearing_spending_share
      par tr (eq.ctx t) (eq.state t) (eq.price t) V.toValid.hA
      hK hL V.hγ V.hγ1 hθ0 hθ1 hpmin he (eq.clears t ht)

#print axioms FiniteHorizonComputeEquilibriumExistence.equilibrium_identification

omit [DecidableEq I] [DecidableEq J] in
/-- **Stationary regression.** A constant feasible state that
steps to itself and clears at a boxed price is a
finite-horizon equilibrium at every horizon, with constant
state and price paths; and stationary aggregates are unique in
the Stage 1175 form, so a constant equilibrium's aggregates are
pinned while its distribution is not: Stage 1245's question,
not settled here. -/
theorem stationary_regression
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (Terminal :
      DynamicComputeEquilibriumState.DynamicState I P → Prop)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (p : ℝ)
    (ctx : ComputeMarketClearingMap.ClearingContext J ι)
    (hs : s ∈ ComputeFeasibleStateInvariant.FeasibleStates
      par tr)
    (hstep : DynamicComputeEquilibriumState.Step par s s)
    (hpbox : p ∈ ComputeFeasibleStateInvariant.PriceBox tr)
    (hclear : ComputeMarketClearingMap.ClearingSelection par tr
      ctx s p)
    (hterm : Terminal s) :
    (∀ T : ℕ, ∃ eq : FiniteHorizonEquilibrium (ι := ι) par tr T Terminal,
      eq.state = (fun _ => s) ∧ eq.price = (fun _ => p) ∧
      eq.ctx = (fun _ => ctx)) ∧
    (∀ (A α β γ uc K C : ℝ), 0 < A → 0 < α → 0 < β →
      0 < γ → γ < 1 → α + γ < 1 → 0 < uc → 0 < K → 0 < C →
      uc * C
          = γ * ComputeAugmentedProduction.Y A α γ K 1 C →
      K = α * β * (1 - γ)
          * ComputeAugmentedProduction.Y A α γ K 1 C →
      K = StationaryProductiveComputePath.KsC A α β γ uc ∧
      C = StationaryProductiveComputePath.Cs A α β γ uc) := by
  refine ⟨fun T => ⟨⟨fun _ => s, fun _ => p, fun _ => ctx,
      fun _ _ => hs, fun _ _ => hpbox, fun _ _ => hclear,
      fun _ _ => hstep, fun _ _ => ⟨rfl, rfl⟩, hterm⟩,
      rfl, rfl, rfl⟩,
    fun A α β γ uc K C hA hα hβ hγ hγ1 hαγ huc hK hC hbill
      hKeq =>
      StationaryProductiveComputePath.stationary_unique
        A α β γ uc K C hA hα hβ hγ hγ1 hαγ huc hK hC hbill
        hKeq⟩

#print axioms FiniteHorizonComputeEquilibriumExistence.stationary_regression

omit [DecidableEq I] in
/-- **Existence scope.** The boundary of the former headline,
stated as theorems: an equilibrium restricts to every shorter
horizon at which the terminal condition holds; a boundary
price away from unit cost is not joint clearing, and below
every operator cost nothing clears (Stage 1242); rule choice
allows no fake convexity, so no claim is made with amendment
inside the horizon (Stage 1241); and the Walras inequality
holds in exactly the form Stage 1243 derived it, with equality
only at unit cost under binding budget clauses. Finite horizon
and fixed rule are essential. -/
theorem existence_scope
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation) (T : ℕ)
    (Terminal :
      DynamicComputeEquilibriumState.DynamicState I P → Prop) :
    (∀ (eq : FiniteHorizonEquilibrium (ι := ι) par tr T Terminal)
        (T' : ℕ), T' ≤ T →
        (∀ t ≤ T, Terminal (eq.state t)) →
        ∃ eq' : FiniteHorizonEquilibrium (ι := ι) par tr T' Terminal,
          eq'.state = eq.state ∧ eq'.price = eq.price ∧
          eq'.ctx = eq.ctx) ∧
    (∀ (ctx : ComputeMarketClearingMap.ClearingContext J ι)
        (s : DynamicComputeEquilibriumState.DynamicState I P)
        (p : ℝ), 0 < par.A → 0 < s.K → 0 < ctx.labour →
        0 < par.γ → 0 < p →
        ((p = tr.pmin ∨ p = tr.pmax) →
          p ≠ JointComputeFactorChoice.unitCost par.q par.a →
          ComputeMarketClearingMap.ClearingSelection par tr ctx
              s p →
          ¬ ∃ (gc : ℝ × ℝ) (C : ℝ) (w r : ℝ),
            JointGoodsLabourComputeClearing.JointClearing
              par.A par.α par.γ s.K ctx.labour C w r p gc.1
              ctx.invGoods (p * gc.2) par.q par.a) ∧
        ((∀ j, p
            < HeterogeneousComputeOperators.unitCostOp
                ctx.inputPrice ctx.req j) →
          ¬ ComputeMarketClearingMap.ClearingSelection par tr
              ctx s p) ∧
        ((∀ j, HeterogeneousComputeOperators.unitCostOp
              ctx.inputPrice ctx.req j < p) →
          ComputeMarketClearingMap.ClearingSelection par tr ctx
              s p →
          FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
              ctx.labour p
            = ∑ j, ctx.cap j)) ∧
    (∃ (c₁ c₂ : ComputeConstitutionalAmendments.Constitution)
        (w : Fin 3 → ℝ) (S T : Finset (Fin 3)),
      VotingPower.Decisive w c₁.quota S ∧
      ¬ VotingPower.Decisive w
          (ContractGovernanceCorrespondence.midpointConstitution
            c₁ c₂).quota S ∧
      VotingPower.Decisive w
          (ContractGovernanceCorrespondence.midpointConstitution
            c₁ c₂).quota T ∧
      ¬ VotingPower.Decisive w c₂.quota T) ∧
    (∀ (ctx : ComputeMarketClearingMap.ClearingContext J ι)
        (s : DynamicComputeEquilibriumState.DynamicState I P)
        (t : ℕ), 0 < par.A → 0 < s.K → 0 < ctx.labour →
        0 < par.γ → par.γ < 1 → 0 < tr.pmin →
        ∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
          JointComputeFactorChoice.unitCost par.q par.a ≤ p →
          ∀ z ∈ ComputeMarketClearingMap.excessDemand par ctx
              s p,
            (∀ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc : ℝ),
              gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
                  par.θ p ctx.expenditure →
              C ∈ OperatorBestResponseCorrespondence.firmDemandBR
                  par.A par.α par.γ s.K ctx.labour
                    p →
              x ∈ OperatorBestResponseCorrespondence.supplyBR
                ctx.inputPrice ctx.req ctx.cap p →
              alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
                  ctx.Rg ctx.Rc ctx.funds →
              ComputeBudgetWalrasConsistency.BudgetConsistent
                par ctx s t p C x alloc) →
            ComputeBudgetWalrasConsistency.walrasValue p z
              ≤ 0) := by
  refine ⟨fun eq T' hT hterm =>
      ⟨⟨eq.state, eq.price, eq.ctx,
        fun t ht => eq.feasible t (le_trans ht hT),
        fun t ht => eq.price_mem t (lt_of_lt_of_le ht hT),
        fun t ht => eq.clears t (lt_of_lt_of_le ht hT),
        fun t ht => eq.steps t (lt_of_lt_of_le ht hT),
        fun t ht => eq.rule_fixed t (le_trans ht hT),
        hterm T' hT⟩, rfl, rfl, rfl⟩,
    fun ctx s p hA hK hL hγ hp =>
      ComputeMarketClearingMap.boundary_price_not_clearing
        par tr ctx s p hA hK hL hγ hp,
    ?_,
    fun ctx s t hA hK hL hγ hγ1 hpmin p hpbox hprice z hz
        hcons =>
      ((ComputeBudgetWalrasConsistency.walras_inequality
        par tr ctx s t hA hK hL hγ hγ1 hpmin) p hpbox hprice
          z hz hcons).1⟩
  obtain ⟨c₁, c₂, w, S, T, h1, h2, h3, h4, -⟩ :=
    ContractGovernanceCorrespondence.no_fake_convexity
  exact ⟨c₁, c₂, w, S, T, h1, h2, h3, h4⟩

#print axioms FiniteHorizonComputeEquilibriumExistence.existence_scope

omit [DecidableEq I] [Fintype κ] in
/-- **Existence is not uniqueness (NEGATIVE).** At a cost tie,
two distinct feasible dispatches of identical cost are both
optimal alongside one and the same state transition (Stage
1237 determinacy boundary); and tied bottleneck rents form a
segment of short-run equilibria at identical aggregates (Stage
1160). The former headline's path exists; its dispatch, rent
split and ownership split are not pinned by existence. -/
theorem existence_not_uniqueness
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J) :
    (∀ (c cap : J → ℝ) (a : J → κ → ℝ) (X : κ → ℝ) (D : ℝ)
        (x : J → ℝ) {i j : J} {ε lamM : ℝ},
      i ≠ j → c i = c j → a i = a j →
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x →
      CostBasedComputeDispatch.MeritOrder c cap x lamM →
      x i + ε ≤ cap i → ε ≤ x j → 0 < ε →
      ∀ (s s' : DynamicComputeEquilibriumState.DynamicState
          I P),
        DynamicComputeEquilibriumState.Step par s s' →
        ∃ x' : J → ℝ, x' ≠ x ∧
          CostBasedComputeDispatch.FeasibleDispatch cap a X D
            x' ∧
          CostBasedComputeDispatch.dispatchCost c x'
            = CostBasedComputeDispatch.dispatchCost c x ∧
          (∀ y, (∀ l, 0 ≤ y l ∧ y l ≤ cap l) →
            ∑ l, y l = D →
            CostBasedComputeDispatch.dispatchCost c x'
              ≤ CostBasedComputeDispatch.dispatchCost c y) ∧
          DynamicComputeEquilibriumState.Step par s s') ∧
    (∀ {ι' : Type*} [Fintype ι'] [DecidableEq ι']
        (X : ι' → ℝ) {M Q₀ : ℝ} {k₁ k₂ : ι'},
      0 < M → 0 < Q₀ → (∀ k, Q₀ ≤ X k) → X k₁ = Q₀ →
      X k₂ = Q₀ → k₁ ≠ k₂ →
      let w₁ : ι' → ℝ := Function.update 0 k₁ (M / Q₀)
      let w₂ : ι' → ℝ := Function.update 0 k₂ (M / Q₀)
      GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀ w₁ ∧
      GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀ w₂ ∧
      w₁ ≠ w₂ ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀
          (fun k => t * w₁ k + (1 - t) * w₂ k)) := by
  refine ⟨(DynamicComputeEquilibriumState.step_determinacy_boundary.{_, _, _, _, 0}
      par).2.2.2, ?_⟩
  intro ι' _instF _instD X M Q₀ k₁ k₂ hM hQ hmin hk₁ hk₂ hne
  exact TiedBottleneckRentAllocation.tied_split_not_pinned
    (X := X) hM hQ hmin hk₁ hk₂ hne

#print axioms FiniteHorizonComputeEquilibriumExistence.existence_not_uniqueness

omit [DecidableEq I] [DecidableEq J] in
/-- **Existence is not viability (NEGATIVE).** A finite-horizon
equilibrium clears at every date before its horizon by
construction; that does not imply it survives. With finite
reserve and net upkeep bounded below by a positive constant,
viability fails at some horizon with the failure date priced
(Stage 1156), whatever the clearing path. Whether an
equilibrium path stays in the viability kernel is Stage 1246's
question, not a corollary of existence. -/
theorem existence_not_viability
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation) (T : ℕ)
    (Terminal :
      DynamicComputeEquilibriumState.DynamicState I P → Prop)
    (eq : FiniteHorizonEquilibrium (ι := ι) par tr T Terminal) :
    (∀ t < T, ComputeMarketClearingMap.ClearingSelection par tr
        (eq.ctx t) (eq.state t) (eq.price t)) ∧
    (∀ (b : ComputeFirmBudgetPath.Budget)
        (Kc Iu δw δr δo : ℕ → ℝ)
        (Clearing : ℕ → Prop) (q B : ℝ),
      (∀ t, Kc (t + 1)
        = (1 - (δw t + δr t + δo t)) * Kc t + Iu t) →
      (∀ t, b.capex t = q * Iu t) → 0 ≤ q →
      (∀ t, b.financeIn t = 0 ∧ b.distributions t = 0) →
      ∀ {s : ℝ}, 0 < s →
        (∀ t, s ≤ ComputeProjectViabilityPath.netUpkeep b Kc
          δw δr δo q t) →
        ∃ T' : ℕ,
          ¬ ComputeProjectViabilityPath.Viable b Kc Iu δw δr
              δo Clearing B T' ∧
          b.cash0 + q * (Kc 0 - B) < T' * s) := by
  refine ⟨eq.clears, fun b Kc Iu δw δr δo Clearing q B hKc
      hcapex hq hfin s hs hupkeep =>
    ComputeProjectViabilityPath.finite_reserve_negative_upkeep
      (b := b) (Kc := Kc) (I := Iu) (δw := δw) (δr := δr)
      (δo := δo) (Clearing := Clearing) (q := q) (B := B)
      hKc hcapex hq hfin hs hupkeep⟩

#print axioms FiniteHorizonComputeEquilibriumExistence.existence_not_viability

end FiniteHorizonComputeEquilibriumExistence
