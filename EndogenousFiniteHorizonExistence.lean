/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousDateConsistency
import ComputeEquilibriumViability
import ComputeEquilibriumMultiplicityBoundaries

/-!
# Endogenous finite-horizon existence (Stage 1256)

Stage 1244's principal theorem supplied a context path and assumed
`DateConsistency` at every feasible state; Stage 1247 proved that
package contradictory, so the theorem was vacuous as quantified.
Stages 1248–1255 replaced the supplied context by derived
quantities: labour and hours (1248), income, expenditure and
saving (1249), operator supply (1250), funding and goods closure
(1251), dated ESC stocks (1252), menu governance (1253), the
invariant domain (1254), and literal `DateConsistency` for the
defined context `ctxOf` on that domain (1255). This stage is the
replacement principal theorem, not a restatement of Stage 1244:
finite-horizon equilibrium at every horizon and an infinite path,
with no context field, no `rule_fixed` field and no supplied
terminal predicate. The terminal condition is invariant-domain
membership, the Stage 1254 floor in earned form. The price path
is constant at unit cost in the slack regime; that is stated, not
dressed as price discovery (Stage 1247
`boundary_signs_degenerate`).

**The one remaining closure assumption, named.** No landed stage
proves that the per-date regime conditions of Stage 1255 persist
at the successor state: successor adequacy (Stage 1254's flagged
clause), labour consistency at successor hours, distribution
endpoints and return-regime persistence (Stage 1251
`equalisation_not_persistent`) are exactly the clauses without
preservation proofs. The principal theorem therefore takes a
named set `Good` of states, contained in the invariant domain,
closed under one derived step: every good state carries a derived
selection satisfying the Stage 1255 regime and a good successor
reached by `Step'`. This is the invariant-domain idea one level
up, stated as a hypothesis rather than hidden in a quantifier
over all feasible states — the Stage 1244 defect. Proving
`Good` can be taken to be the whole domain is the wave's largest
named remnant, recorded in `boundaries_wave11`; the witness
below shows the hypothesis is satisfiable, at a stationary
singleton, so the theorem is not vacuous.

**Supplied:** parameters with validity, the governance menu,
domain bounds with positive floors, the closed good set, an
initial good state. **Derived:** the equilibrium path at every
finite horizon and the infinite path (recursion on successor
existence; no compactness argument is needed or claimed),
per-date consistency and clearing, identification, and the
viability floor at every date.

* `endogenous_equilibrium_exists` (principal): under the named
  hypotheses, an `EndogenousEquilibrium` exists at every horizon
  `T` from the initial state, and an infinite path of domain
  states with per-date derived regime, consistency, clearing and
  steps exists. Every hypothesis traces to a clause-map row that
  is false for arbitrary feasible states or to the named closure
  remnant.
* `endogenous_identification`: per date, the Stage 1174
  `JointClearing`, Stage 1155 `ClearsAt` and Stage 1173 `Funding`
  forms hold with identification hypotheses discharged (Stage
  1255), the spending equation `θ * expenditure = γ * Y` holds
  with expenditure and output derived, and the price is unit
  cost.
* `viability_joined`: every date of an equilibrium path is above
  the Stage 1254 viability floor — capacity, cash and reserve
  floors with reserve inside cash — and non-negative Stage 1246
  viability slack under the budget-identification hypotheses.
  Existence and viability are no longer separate hypotheses in
  this regime; Stage 1244 `existence_not_viability` is retained
  outside the domain in `boundaries_wave11`.
* `acceptance_tests_wave11`: quantified headline legs of Stages
  1247–1255 — vacuity audit, labour fixed point, distribution
  absorber, supply interval and adequacy, funding closure,
  receipts and haircut, governance feedback, domain preservation
  and terminal floor, consistency discharge — each in its landed
  quantified form.
* `boundaries_wave11` (NEGATIVE): the retained opens, bundled —
  Stage 1244 vacuity outside the domain, existence without
  viability outside the domain, median governance blocking the
  clearing distribution, return equalisation not persistent,
  slack not entry-stable, recognition gap unfundable, domain not
  attracting, multiplicity and identification boundaries
  persisting, and the good-set closure remnant itself.
* `existence_regressions`: restriction to shorter horizons; the
  `DateConsistency` discharge corollary in one place, so the
  elimination claim is checkable; Stage 1244's per-date lemma
  with its hypothesis as a conclusion.
* `equilibrium_witness`: non-vacuity. The Stage 1255 witness
  economy with taste share `θ = 2/7` in place of `1/4`, so the
  required allocation `1/2` exactly replaces depreciated goods
  capital, is stationary: the singleton good set is closed, every
  hypothesis of the principal theorem holds, and the equilibrium
  path is constant at unit stocks, labour `1/4`, compute quantity
  `1`, output `4`. Stage 1244's vacuity is not repeated.

**Built on.** Stage 1247 (vacuity and degeneracy audits), Stage
1248 (labour fixed point), Stage 1249 (distribution absorber),
Stage 1250 (slack supply, adequacy), Stage 1251 (funding closure,
equalisation boundary), Stage 1252 (dated stocks, solvency,
recognition gap), Stage 1253 (menu governance, median boundary),
Stage 1254 (invariant domain, truncation, terminal floor), Stage
1255 (`ctxOf`, regime, consistency, clearing, identification,
witness), Stage 1244 (the vacuous package this replaces, per-date
lemma), Stage 1245 (multiplicity boundaries), Stage 1246
(viability slack), Stage 1237 (`StepWith`, projection form).

**Status: PARTIAL.** Regime-restricted: slack price at unit cost,
identical operator technology, finite governance menu, and the
named good-set closure. Heterogeneous input-price formation,
entry-stable slack capacity, return-equalisation persistence,
median-versus-clearing conflict, recognition and metering truth,
identity uniqueness, stochastic and general CRRA existence, the
capital invariant law, LP shadow prices, uniqueness, and the
basin of the domain remain open. Draft, not yet compiled; CI is
the first compiler. Manifest, lakefile and axiom-log entries
follow CI confirmation.

**Not claimed.** Existence from arbitrary feasible or domain
states; price discovery away from unit cost; uniqueness of path,
selection or ownership split; welfare optimality; any number
about a real economy.
-/

noncomputable section

namespace EndogenousFiniteHorizonExistence

open Finset
open DynamicComputeEquilibriumState
open EndogenousDateConsistency

variable {I κ J P ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Fintype ι] [Nonempty I] [Nonempty J]

/-- One derived step: Stage 1237 `StepWith` on the projected
state at the selection the derived quantities determine — labour
the selection's aggregate, goods investment the required
allocation, compute investment the residual `invCOf` of funds
(saving plus retained) after the allocation, issuance rate and
rule the selection's — together with a Stage 1252 dated-stock
update at some recognition fraction and clearing quantities.
The stock quantities are the named interface Stage 1252
generates; their solvency conditions are Stage 1254
`successor_preserves_domain` hypotheses, cited in the acceptance
bundle, not re-imposed here. -/
def Step' (par : ComputeEquilibriumParams I κ J)
    (sel : DerivedSelection J)
    (s s' : ESCBookBudgetDynamics.EndogenousState I P J) : Prop :=
  StepWith par
      ⟨sel.L, sel.alloc,
        FundingPortfolioAndGoodsClosure.invCOf par.ph
          (FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt par s sel) sel.retained) sel.alloc,
        sel.γi, sel.lamUsed⟩
      s.toDynamicState s'.toDynamicState ∧
    ∃ (ψ : ℝ) (q : ESCBookBudgetDynamics.ClearingQuantities J),
      s'.stocks = ESCBookBudgetDynamics.stepStocks ψ q s.stocks

#print axioms EndogenousFiniteHorizonExistence.Step'

/-- A closed set of good states: every good state is in the
Stage 1254 invariant domain and carries a derived selection
satisfying the Stage 1255 regime, with a good successor reached
by one derived step. This is the named closure remnant: no
landed stage proves the whole domain is good, because successor
adequacy, successor labour consistency, distribution endpoints
and return-regime persistence have no preservation proofs
(Stages 1251, 1254, 1255). The witness exhibits a stationary
singleton, so the condition is satisfiable and the principal
theorem is not vacuous. -/
def GoodStates (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J)) :
    Prop :=
  ∀ s ∈ Good,
    s ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
    ∃ (sel : DerivedSelection J)
      (s' : ESCBookBudgetDynamics.EndogenousState I P J),
      DerivedRegime par b s sel ∧ Step' par sel s s' ∧ s' ∈ Good

#print axioms EndogenousFiniteHorizonExistence.GoodStates

/-- Finite-horizon endogenous equilibrium. There is no context
field — the context is `ctxOf` of state and selection, defined
in Stage 1255; no `rule_fixed` field — governance succession is
whatever `Step'` allows, menu successor included; and no
supplied terminal predicate — the terminal condition is
invariant-domain membership, the Stage 1254 floor. Their absence
is the theorem. The price path is constant at unit cost in the
slack regime. Each field carries its own type on its own line. -/
structure EndogenousEquilibrium (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ) where
  state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J
  sel : ℕ → DerivedSelection J
  price : ℕ → ℝ
  inDomain : ∀ t ≤ T,
    state t ∈ InvariantDomainAndTruncation.InvariantStates par menu b
  regime : ∀ t < T, DerivedRegime par b (state t) (sel t)
  clears : ∀ t < T,
    ComputeMarketClearingMap.ClearingSelection par
      (InvariantDomainAndTruncation.truncationOf par b)
      (ctxOf par (state t) (sel t)) (state t).toDynamicState
      (price t)
  steps : ∀ t < T, Step' par (sel t) (state t) (state (t + 1))
  price_eq : ∀ t < T,
    price t = JointComputeFactorChoice.unitCost par.q par.a
  terminal :
    state T ∈ InvariantDomainAndTruncation.InvariantStates par menu b

#print axioms EndogenousFiniteHorizonExistence.EndogenousEquilibrium

omit [Nonempty I] [DecidableEq J] in
/-- **Principal theorem: existence with the context derived.**
Under parameter validity, domain bounds with positive floors, a
closed good set and an initial good state, an endogenous
equilibrium exists at every finite horizon from that state, and
an infinite path exists with per-date domain membership, derived
regime, literal Stage 1244 `DateConsistency` for the defined
context, clearing at unit cost and derived steps. The proof is
recursion on successor existence — dependent choice on the
good-set closure — with per-date consistency and clearing from
Stage 1255; no compactness argument is needed or claimed, and
no context path, consistency package or terminal predicate is
supplied. The hypotheses that remain are exactly the named ones:
validity and floors, the menu inside the domain definition, and
closure of the good set, whose whole-domain form is open
(`boundaries_wave11`) and whose satisfiability is exhibited in
`equilibrium_witness`. -/
theorem endogenous_equilibrium_exists
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hGood : GoodStates par menu b Good)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ Good) (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    (∀ T : ℕ, ∃ eq : EndogenousEquilibrium (P := P) par menu b T,
      eq.state 0 = s0) ∧
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → DerivedSelection J),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates
            par menu b ∧
        DerivedRegime par b (state t) (sel t) ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency par
          (InvariantDomainAndTruncation.truncationOf par b)
          (ctxOf par (state t) (sel t))
          (state t).toDynamicState ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (ctxOf par (state t) (sel t))
          (state t).toDynamicState
          (JointComputeFactorChoice.unitCost par.q par.a) ∧
        Step' par (sel t) (state t) (state (t + 1)) := by
  have hnext : ∀ s : Good, ∃ (sel : DerivedSelection J)
      (s' : Good), DerivedRegime par b s.1 sel ∧
      Step' par sel s.1 s'.1 := by
    intro s
    obtain ⟨-, sel, s', hr, hstep, hs'⟩ := hGood s.1 s.2
    exact ⟨sel, ⟨s', hs'⟩, hr, hstep⟩
  choose selOf nextOf hsel using hnext
  set σ : ℕ → Good := fun t => nextOf^[t] ⟨s0, hs0⟩ with hσ
  have hσsucc : ∀ t : ℕ, σ (t + 1) = nextOf (σ t) := by
    intro t
    show nextOf^[t + 1] ⟨s0, hs0⟩ = nextOf (nextOf^[t] ⟨s0, hs0⟩)
    rw [Function.iterate_succ_apply']
  have hpath : ∀ t : ℕ,
      (σ t).1 ∈ InvariantDomainAndTruncation.InvariantStates
          par menu b ∧
      DerivedRegime par b (σ t).1 (selOf (σ t)) ∧
      Step' par (selOf (σ t)) (σ t).1 (σ (t + 1)).1 := by
    intro t
    obtain ⟨hdom, -⟩ := hGood (σ t).1 (σ t).2
    refine ⟨hdom, (hsel (σ t)).1, ?_⟩
    rw [hσsucc t]
    exact (hsel (σ t)).2
  refine ⟨fun T => ⟨⟨fun t => (σ t).1, fun t => selOf (σ t),
      fun _ => JointComputeFactorChoice.unitCost par.q par.a,
      fun t _ => (hpath t).1, fun t _ => (hpath t).2.1,
      fun t _ => derived_clearing par V menu b (σ t).1
        (selOf (σ t)) (hpath t).1 hbK hbKc (hpath t).2.1,
      fun t _ => (hpath t).2.2, fun _ _ => rfl,
      (hpath T).1⟩, rfl⟩,
    fun t => (σ t).1, fun t => selOf (σ t), rfl, fun t =>
    ⟨(hpath t).1, (hpath t).2.1,
      ctxOf_consistency par V menu b (σ t).1 (selOf (σ t))
        (hpath t).1 hbK hbKc (hpath t).2.1,
      derived_clearing par V menu b (σ t).1 (selOf (σ t))
        (hpath t).1 hbK hbKc (hpath t).2.1,
      (hpath t).2.2⟩⟩

#print axioms EndogenousFiniteHorizonExistence.endogenous_equilibrium_exists

omit [Nonempty I] in
/-- **Identification at every date.** Along an endogenous
equilibrium, each date before the horizon carries the Stage
1174 `JointClearing`, Stage 1155 `ClearsAt` and Stage 1173
`Funding` forms of Stage 1255 `derived_clearing_identification`
— identification hypotheses discharged in the slack regime, not
assumed as in Stage 1242 — the derived spending equation
`θ * expenditure = γ * Y` at positive derived output, and price
equal to unit cost. Multiplicity inside the tuple (dispatch
ties, rent splits, ownership split) is retained, Stage 1245. -/
theorem endogenous_identification
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousEquilibrium (P := P) par menu b T)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) (t : ℕ) (ht : t < T) :
    (∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc w r : ℝ),
      gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
        par.θ (JointComputeFactorChoice.unitCost par.q par.a)
        (ctxOf par (eq.state t) (eq.sel t)).expenditure ∧
      alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
        (ctxOf par (eq.state t) (eq.sel t)).Rg
        (ctxOf par (eq.state t) (eq.sel t)).Rc
        (ctxOf par (eq.state t) (eq.sel t)).funds ∧
      JointGoodsLabourComputeClearing.JointClearing
        par.A par.α par.γ (eq.state t).K (eq.sel t).L C w r
        (JointComputeFactorChoice.unitCost par.q par.a) gc.1
        (ctxOf par (eq.state t) (eq.sel t)).invGoods
        (JointComputeFactorChoice.unitCost par.q par.a * gc.2)
        par.q par.a ∧
      DynamicOperatorMarketClearing.ClearsAt
        (ctxOf par (eq.state t) (eq.sel t)).cost
        (ctxOf par (eq.state t) (eq.sel t)).cap
        (ctxOf par (eq.state t) (eq.sel t)).req
        (ctxOf par (eq.state t) (eq.sel t)).inputs
        (JointComputeFactorChoice.unitCost par.q par.a * gc.2)
        (JointComputeFactorChoice.unitCost par.q par.a) gc.2 x ∧
      FirmComputeInvestmentFunding.Funding
        (ctxOf par (eq.state t) (eq.sel t)).savings
        (ctxOf par (eq.state t) (eq.sel t)).retained
        (ctxOf par (eq.state t) (eq.sel t)).invGoods
        ((ctxOf par (eq.state t) (eq.sel t)).funds - alloc)) ∧
    par.θ * expenditureAt par (eq.state t) (eq.sel t)
      = par.γ * outputAt par (eq.state t) (eq.sel t) ∧
    0 < outputAt par (eq.state t) (eq.sel t) ∧
    eq.price t = JointComputeFactorChoice.unitCost par.q par.a := by
  have hdom := eq.inDomain t ht.le
  have hr := eq.regime t ht
  obtain ⟨hKmin, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    eq.inDomain t ht.le
  have hK : 0 < (eq.state t).K := lt_of_lt_of_le hbK hKmin
  have hC : 0 < computeQty par (eq.state t) (eq.sel t).L :=
    FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ
      (eq.state t).K (eq.sel t).L
      (JointComputeFactorChoice.unitCost par.q par.a) V.toValid.hA hK
      hr.hLpos V.hγ hr.hucost
  refine ⟨derived_clearing_identification par V menu b (eq.state t)
      (eq.sel t) hdom hbK hbKc hr, ?_,
    ComputeAugmentedProduction.output_pos par.A par.α par.γ
      (eq.state t).K (eq.sel t).L
      (computeQty par (eq.state t) (eq.sel t).L) V.toValid.hA hK
      hr.hLpos hC,
    eq.price_eq t ht⟩
  rw [hr.hspend, mul_comm par.θ _, div_mul_cancel₀ _ hr.hθ0.ne']

#print axioms EndogenousFiniteHorizonExistence.endogenous_identification

omit [DecidableEq J] [Nonempty I] in
/-- **Viability joined to existence.** Every date of an
equilibrium path, terminal date included, is above the Stage
1254 floor: compute capacity at or above its floor, cash and
reserve at or above their floors with reserve inside cash, and
non-negative escrow. Under the Stage 1252 budget-identification
hypotheses at a date, Stage 1246 viability slack there is
non-negative and the Stage 1156 cumulative criterion holds in
its quantified form (Stage 1254 `terminal_floor`). The terminal
condition is this floor, not a supplied predicate; contrast
Stage 1244 `existence_not_viability`, retained outside the
domain. -/
theorem viability_joined
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousEquilibrium (P := P) par menu b T)
    (hcashMin0 : 0 ≤ b.cashMin) (t : ℕ) (ht : t ≤ T) :
    b.Kcmin ≤ (eq.state t).Kc ∧
    b.cashMin ≤ (eq.state t).stocks.cash ∧
    b.reserveMin ≤ (eq.state t).stocks.reserve ∧
    (eq.state t).stocks.reserve ≤ (eq.state t).stocks.cash ∧
    0 ≤ (eq.state t).stocks.escrow ∧
    ((eq.state t).budget.cash0
        + ∑ u ∈ Finset.range t, (eq.state t).budget.net u
        = (eq.state t).stocks.cash →
      (eq.state t).budget.reserve t
        = (eq.state t).stocks.reserve →
      0 ≤ ComputeEquilibriumViability.viabilitySlack
        (eq.state t).budget t) := by
  have hdom := eq.inDomain t ht
  obtain ⟨-, -, hKcmin, -, -, -, hcash, hres, hresle, hesc, -,
    -, -, -, -⟩ := eq.inDomain t ht
  refine ⟨hKcmin, hcash, hres, hresle, hesc, fun hcashId hresId =>
    (InvariantDomainAndTruncation.terminal_floor par menu b
      (eq.state t) hdom hcashMin0 t hcashId hresId).2.2.2.2.1⟩

#print axioms EndogenousFiniteHorizonExistence.viability_joined

omit [Nonempty I] in
/-- **Acceptance tests for the elimination wave.** Quantified
headline legs of Stages 1247–1255, each in landed form: the
Stage 1244 package is contradictory over all feasible states
(1247); the labour fixed point exists and is unique (1248); the
distribution absorber meets the spending equation exactly at
its endpoint inequalities (1249); slack supply is attainable at
adequacy (1250); funding holds by construction (1251); receipts
are the recognition fraction of sales plus the priced false leg,
with the receivables gap exact (1252); the menu successor stays
in the menu with governance ranges (1253); the joined successor
preserves the domain at its named conditions (1254); and
`DateConsistency` for the defined context is a conclusion on
the domain (1255). The worked example is `equilibrium_witness`. -/
theorem acceptance_tests_wave11 :
    (∀ (par : ComputeEquilibriumParams I κ J)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (ctx : ℕ → ComputeMarketClearingMap.ClearingContext J ι)
        (s0 : DynamicState I P),
      s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
      ¬ ∀ (t : ℕ) (s : DynamicState I P),
        s ∈ ComputeFeasibleStateInvariant.FeasibleStates par tr →
        s.constitution = s0.constitution →
        s.access = s0.access →
        0 < s.K ∧
          FiniteHorizonComputeEquilibriumExistence.DateConsistency par tr (ctx t) s) ∧
    (∀ (par : ComputeEquilibriumParams I κ J) (s : DynamicState I P)
        (C : ℝ), ParamsValid par → (∀ i, 0 < par.μ i) →
      (∑ i, par.μ i = 1) → VotedOwnership.Simplex s.x →
      0 < s.K → 0 < C →
      ∃! L : ℝ, 0 < L ∧ L < 1 ∧
        L = EndogenousLabourAndHours.labourMap par s C L ∧
        ∃ i, 0 < EndogenousLabourAndHours.hoursOf par s L C i) ∧
    (∀ (par : ComputeEquilibriumParams I κ J) (s : DynamicState I P)
        (L C Rg Dmax : ℝ), ParamsValid par →
      (∀ i, 0 < par.μ i) → VotedOwnership.Simplex s.x →
      0 < s.K → 0 < C → 0 < L →
      L = EndogenousLabourAndHours.labourMap par s C L →
      0 < Rg → 0 < par.θ → par.θ < 1 → 0 ≤ Dmax →
      ((∃ D : ℝ, D ∈ Set.Icc 0 Dmax ∧
          EndogenousIncomeExpenditureSaving.expenditureOf par s L C
              D Rg
            = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ
                s.K L C / par.θ) ↔
        EndogenousIncomeExpenditureSaving.expenditureOf par s L C 0
            Rg
          ≤ par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ
              s.K L C / par.θ ∧
        par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K
            L C / par.θ
          ≤ EndogenousIncomeExpenditureSaving.expenditureOf par s L
              C Dmax Rg)) ∧
    (∀ (par : ComputeEquilibriumParams I κ J) (s : DynamicState I P)
        (L : ℝ),
      0 ≤ FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
          (JointComputeFactorChoice.unitCost par.q par.a) →
      FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
          (JointComputeFactorChoice.unitCost par.q par.a) ≤ s.Kc →
      0 < JointComputeFactorChoice.unitCost par.q par.a →
      ∃ x : J → ℝ,
        x ∈ OperatorBestResponseCorrespondence.supplyBR par.q
            (fun _ => par.a)
            (OperatorSupplyAttainability.capOf s)
            (JointComputeFactorChoice.unitCost par.q par.a) ∧
        (∑ j, x j) = FirmOptimalComputeDemand.Cstar par.A par.α
          par.γ s.K L
          (JointComputeFactorChoice.unitCost par.q par.a)) ∧
    (∀ (savings retained alloc Rg Rc ph : ℝ), 0 ≤ savings →
      0 ≤ retained → 0 < ph →
      alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR Rg Rc
        (FundingPortfolioAndGoodsClosure.fundsOf savings retained) →
      FirmComputeInvestmentFunding.Funding savings retained alloc
          (FundingPortfolioAndGoodsClosure.fundsOf savings retained
            - alloc) ∧
      ph * FundingPortfolioAndGoodsClosure.invCOf ph
          (FundingPortfolioAndGoodsClosure.fundsOf savings retained)
          alloc
        = FundingPortfolioAndGoodsClosure.fundsOf savings retained
          - alloc) ∧
    (∀ (ψ : ℝ) (q : ESCBookBudgetDynamics.ClearingQuantities J)
        (s : ESCBookBudgetDynamics.DatedStocks J),
      (ESCBookBudgetDynamics.budgetLinesOf ψ q).receipts
        = ψ * q.p * q.C + q.falseSettled ∧
      (ESCBookBudgetDynamics.stepStocks ψ q s).receivables
          - s.receivables
        = (1 - ψ) * q.p * q.C) ∧
    (∀ (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
        (x : I → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (r : ComputeParticipationAccessGovernance.AccessRegime I),
      c ∈ menu.constitutions → r ∈ menu.accessRegimes →
      (∀ c' ∈ menu.constitutions, ∀ r' ∈ menu.accessRegimes,
        ComputeFeasibleStateInvariant.GovRanges (I := I) c' r') →
      (GovernanceFeedbackAndAmendment.ruleSuccessor menu x c r).1
          ∈ menu.constitutions ∧
      (GovernanceFeedbackAndAmendment.ruleSuccessor menu x c r).2
          ∈ menu.accessRegimes) ∧
    (∀ (par : ComputeEquilibriumParams I κ J)
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s : ESCBookBudgetDynamics.EndogenousState I P J)
        (sel : DerivedSelection J), ParamsValid par →
      s ∈ InvariantDomainAndTruncation.InvariantStates par menu b →
      0 < b.Kmin → 0 ≤ b.Kcmin → DerivedRegime par b s sel →
      FiniteHorizonComputeEquilibriumExistence.DateConsistency par
        (InvariantDomainAndTruncation.truncationOf par b)
        (ctxOf par s sel) s.toDynamicState ∧
      ComputeMarketClearingMap.ClearingSelection par
        (InvariantDomainAndTruncation.truncationOf par b)
        (ctxOf par s sel) s.toDynamicState
        (JointComputeFactorChoice.unitCost par.q par.a)) := by
  refine ⟨fun par tr ctx s0 hs0 =>
      (SuppliedConsistencyAudit.hcons_unsatisfiable par tr ctx s0
        hs0).1,
    fun par s C V hμ hμsum hx hK hC =>
      EndogenousLabourAndHours.labour_fixed_point_exists_unique par
        s C V hμ hμsum hx hK hC,
    fun par s L C Rg Dmax V hμ hx hK hC hL hfix hRg hθ0 hθ1
        hDmax =>
      (EndogenousIncomeExpenditureSaving.distribution_meets_spending par s L C Rg V hμ hx hK hC hL
        hfix hRg hθ0 hθ1 Dmax hDmax).1,
    fun par s L hC0 hadeq hp => ?_,
    fun savings retained alloc Rg Rc ph hsav hret hph halloc =>
      ⟨(FundingPortfolioAndGoodsClosure.funding_by_construction
          savings retained alloc Rg Rc ph hsav hret hph halloc).1,
        (FundingPortfolioAndGoodsClosure.funding_by_construction
          savings retained alloc Rg Rc ph hsav hret hph
          halloc).2.1⟩,
    fun ψ q s =>
      ⟨(ESCBookBudgetDynamics.receipts_from_clearing ψ q s).1,
        (ESCBookBudgetDynamics.receipts_from_clearing ψ q s).2.1⟩,
    fun menu x c r hc hr hranges =>
      ⟨(GovernanceFeedbackAndAmendment.menu_successor_valid menu x
          c r hc hr hranges).1,
        (GovernanceFeedbackAndAmendment.menu_successor_valid menu x
          c r hc hr hranges).2.1⟩,
    fun par menu b s sel V hs hbK hbKc hr =>
      ⟨ctxOf_consistency par V menu b s sel hs hbK hbKc hr,
        derived_clearing par V menu b s sel hs hbK hbKc hr⟩⟩
  obtain ⟨x, hxBR, hxsum, -, -, -, -, -⟩ :=
    OperatorSupplyAttainability.slack_supply_attainable par s L hC0
      hadeq hp
  exact ⟨x, hxBR, hxsum⟩

#print axioms EndogenousFiniteHorizonExistence.acceptance_tests_wave11

omit [Nonempty I] [DecidableEq I] in
/-- **Boundaries of the elimination (NEGATIVE).** What remains
open or false outside the regime, bundled in landed form: each
domain and regime condition is necessary in exhibited form, so
the elimination is exact (Stage 1255); median governance can
block every clearing distribution (Stage 1253); return
equalisation does not persist across dates (Stage 1251), which
is why regime persistence is part of the named good-set closure
rather than a domain clause; slack capacity is not entry-stable
(Stage 1250); a recognition gap can make every distribution
unfundable with escrow alongside changing nothing (Stage 1252);
identification is not existence (Stage 1245); the supplied
`DateConsistency` package this wave replaced was contradictory
over all feasible states and its boundary signs degenerate
(Stage 1247 `SuppliedConsistencyAudit.hcons_unsatisfiable` and
`boundary_signs_degenerate`, cited as a leg of
`acceptance_tests_wave11`); and finite
clearing without the viability floor still dies at a finite
date under positive net upkeep (Stage 1244
`existence_not_viability`). Heterogeneous technology and
input-price formation, identity uniqueness, metering truth,
stochastic and general CRRA existence, the capital invariant
law, LP shadow prices, uniqueness of path and splits, the basin
of the domain, and proving the whole domain good remain open;
none is claimed anywhere in the wave. -/
theorem boundaries_wave11 :
    ((∀ (par : ComputeEquilibriumParams I κ J)
        (s : DynamicState I P) (L : ℝ),
      s.Kc < FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
          (JointComputeFactorChoice.unitCost par.q par.a) →
      (∀ p : ℝ, JointComputeFactorChoice.unitCost par.q par.a ≤ p →
        ∀ x : J → ℝ,
          x ∈ OperatorBestResponseCorrespondence.supplyBR par.q
            (fun _ => par.a)
            (OperatorSupplyAttainability.capOf s) p →
          (∑ j, x j) ≠ FirmOptimalComputeDemand.Cstar par.A par.α
            par.γ s.K L
            (JointComputeFactorChoice.unitCost par.q par.a)) ∧
      (∀ p : ℝ, p < JointComputeFactorChoice.unitCost par.q par.a →
        ∀ x : J → ℝ,
          x ∈ OperatorBestResponseCorrespondence.supplyBR par.q
            (fun _ => par.a)
            (OperatorSupplyAttainability.capOf s) p →
          x = 0 ∧ (∑ j, x j) = 0) ∧
      (s.Kc = 0 →
        0 < FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K L
          (JointComputeFactorChoice.unitCost par.q par.a))) ∧
    (∀ (θ γ Y e resource Rg Rc funds : ℝ), 0 < θ → θ < γ →
      0 < Y → θ * e = γ * Y → resource = γ * Y →
      FundingPortfolioAndGoodsClosure.allocRequired θ Y e resource
        < 0 ∧
      ∀ alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
          Rg Rc funds,
        HouseholdComputeDemand.goodsDemand θ e + alloc + resource
          ≠ Y)) ∧
    (VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ)) (1 / 2)
        {0, 1} ∧
      ∀ p : ℝ, 3 / 4 ≤ p → p ≤ 1 →
        ∀ i ∈ ({0, 1} : Finset (Fin 3)),
          -|p - ![0, 0, 1] i| < -|(0 : ℝ) - ![0, 0, 1] i|) ∧
    ((1 : ℝ) ∈ HouseholdBestResponseCorrespondence.portfolioBR 1 1
        2 ∧
      (1 : ℝ) ∉ HouseholdBestResponseCorrespondence.portfolioBR 2 1
        2 ∧
      (1 : ℝ) ∉ HouseholdBestResponseCorrespondence.portfolioBR 1 2
        2) ∧
    (∀ (c cap F S : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ)
        (M : ℝ) (T : ℕ) (A : Finset J) (p D : ℝ) (x : J → ℝ),
      ComputeOperatorEntryExit.EntryEq c cap F S a X M T A p D x →
      0 < T →
      (∀ j ∈ A, p = c j → S j ≤ 0) ∧
      (∀ j ∈ A, p = c j → ¬ 0 < S j)) ∧
    (∃ (g : ESCBookBudgetDynamics.GateParams)
        (q : ESCBookBudgetDynamics.ClearingQuantities J)
        (s : ESCBookBudgetDynamics.DatedStocks J),
      ESCBookBudgetDynamics.GateValid g ∧
      ESCBookBudgetDynamics.recognitionFraction g = 1 / 4 ∧
      s.cash = 0 ∧ s.escrow = 10 ∧
      ∀ D : ℝ, 0 ≤ D →
        (ESCBookBudgetDynamics.stepStocks
          (ESCBookBudgetDynamics.recognitionFraction g)
          { q with distributions := D } s).cash < 0) ∧
    ((∃ (f : ℝ → ℝ) (p₀ : ℝ) (Eq : ℝ → Prop),
        ComputeEquilibriumMultiplicityBoundaries.ParameterIdentified f p₀ ∧
          ¬ ∃ p, Eq p) ∧
      (∃ (f : ℝ → ℝ) (p₀ : ℝ) (Eq : ℝ → Prop),
        (∀ p, Eq p) ∧
          ¬ ComputeEquilibriumMultiplicityBoundaries.ParameterIdentified f p₀)) ∧
    (∀ (par : ComputeEquilibriumParams I κ J)
        (tr : ComputeFeasibleStateInvariant.Truncation) (T : ℕ)
        (Terminal : DynamicState I P → Prop)
        (_eq : FiniteHorizonComputeEquilibriumExistence.FiniteHorizonEquilibrium (ι := ι) par tr T Terminal)
        (b : ComputeFirmBudgetPath.Budget)
        (Kc Iu δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop)
        (q B : ℝ),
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
  have hdom := domain_conditions_necessary (I := I) (κ := κ)
    (J := J) (P := P) (ι := ι)
  refine ⟨⟨hdom.1, hdom.2.1⟩,
    GovernanceFeedbackAndAmendment.median_blocks_clearing,
    FundingPortfolioAndGoodsClosure.equalisation_not_persistent,
    OperatorSupplyAttainability.slack_not_entry_stable.1,
    ?_,
    ComputeEquilibriumMultiplicityBoundaries.identification_not_existence,
    fun par tr T Terminal eq =>
      (FiniteHorizonComputeEquilibriumExistence.existence_not_viability par tr T Terminal eq).2⟩
  obtain ⟨g, q, s, hg, hψ, hcash, hesc, hD⟩ :=
    ESCBookBudgetDynamics.recognition_gap_unfundable (J := J)
  exact ⟨g, q, s, hg, hψ, hcash, hesc, fun D hDnn => (hD D hDnn).1⟩

#print axioms EndogenousFiniteHorizonExistence.boundaries_wave11

omit [Nonempty I] [DecidableEq J] in
/-- **Regressions.** Restriction: an equilibrium at horizon `T`
restricts to every shorter horizon, same path. Discharge
corollary: along an equilibrium, literal Stage 1244
`DateConsistency` for the defined context holds at every date
before the horizon — the hypothesis Stage 1244 supplied,
checkable here as a conclusion in one place. Per-date lemma:
Stage 1244's lemma applies at each date with its consistency
hypothesis discharged (Stage 1255 regression form, fixed-rule
successor; governance succession is the menu content of `Step'`,
not part of that lemma). -/
theorem existence_regressions
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    (∀ (T T' : ℕ), T' ≤ T →
      ∀ eq : EndogenousEquilibrium (P := P) par menu b T,
        ∃ eq' : EndogenousEquilibrium (P := P) par menu b T',
          eq'.state = eq.state ∧ eq'.sel = eq.sel ∧
          eq'.price = eq.price) ∧
    (∀ (T : ℕ) (eq : EndogenousEquilibrium (P := P) par menu b T)
        (t : ℕ), t < T →
      FiniteHorizonComputeEquilibriumExistence.DateConsistency par
        (InvariantDomainAndTruncation.truncationOf par b)
        (ctxOf par (eq.state t) (eq.sel t))
        (eq.state t).toDynamicState) ∧
    (∀ (T : ℕ) (eq : EndogenousEquilibrium (P := P) par menu b T)
        (t : ℕ), t < T →
      ∃ (p : ℝ) (s' : DynamicState I P) (sel' : Selection),
        p ∈ ComputeFeasibleStateInvariant.PriceBox
          (InvariantDomainAndTruncation.truncationOf par b) ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (ctxOf par (eq.state t) (eq.sel t))
          (eq.state t).toDynamicState p ∧
        StepWith par sel' (eq.state t).toDynamicState s' ∧
        sel'.lamUsed = par.lam ∧
        s'.constitution = (eq.state t).constitution ∧
        s'.access = (eq.state t).access) := by
  refine ⟨fun T T' hT' eq =>
      ⟨⟨eq.state, eq.sel, eq.price,
        fun t ht => eq.inDomain t (le_trans ht hT'),
        fun t ht => eq.regime t (lt_of_lt_of_le ht hT'),
        fun t ht => eq.clears t (lt_of_lt_of_le ht hT'),
        fun t ht => eq.steps t (lt_of_lt_of_le ht hT'),
        fun t ht => eq.price_eq t (lt_of_lt_of_le ht hT'),
        eq.inDomain T' hT'⟩, rfl, rfl, rfl⟩,
    fun T eq t ht => ctxOf_consistency par V menu b (eq.state t)
      (eq.sel t) (eq.inDomain t ht.le) hbK hbKc (eq.regime t ht),
    fun T eq t ht => ?_⟩
  obtain ⟨p, s', sel', hp, hclear, hstep, -, -, -, -, -, hlam,
    hconst, hacc⟩ :=
    (consistency_regressions par V menu b (eq.state t) (eq.sel t)
      (eq.inDomain t ht.le) hbK hbKc (eq.regime t ht)).1
  exact ⟨p, s', sel', hp, hclear, hstep, hlam, hconst, hacc⟩

#print axioms EndogenousFiniteHorizonExistence.existence_regressions

/-- Stationary witness parameters: the Stage 1255 witness
economy with taste share `θ = 2/7` in place of `1/4`, so the
allocation the goods identity requires, `1/2`, exactly replaces
depreciated goods capital at `δ = 1/2`, `K = 1`. One household
type, one input, one operator type; unit cost is `1`. -/
def stationaryParams : ComputeEquilibriumParams (Fin 1) (Fin 1)
    (Fin 1) :=
  ⟨⟨fun _ => 1, fun _ => 2, fun _ => 0, fun _ => 1 / 2, 0, 8,
      1 / 4, 1 / 2, 1 / 2, 0, 0, 1, fun _ => 1⟩,
    1 / 4, 1 / 2, 0, 0, 2 / 7, 2, 1, 1, fun _ => 1 / 2, fun _ => 1,
    fun _ => 1, 0⟩

#print axioms EndogenousFiniteHorizonExistence.stationaryParams

/-- Stationary witness selection: labour `1/4`, distribution
`1/2`, allocation `1/2`, supply fill `1`, no issuance, retained
cash `1`. Expenditure is `7/2 = γ * Y / θ` at output `4`, saving
is zero at the binding no-borrowing corner, funds are `1`, and
compute investment `1/2` exactly replaces outflow at `Kc = 1`. -/
def stationarySelection : DerivedSelection (Fin 1) :=
  ⟨1 / 4, 1 / 2, 1 / 2, fun _ => 1, 0, 0, 1⟩

#print axioms EndogenousFiniteHorizonExistence.stationarySelection

/-- **Non-vacuity witness.** Every hypothesis of
`endogenous_equilibrium_exists` holds at an explicit stationary
instance extending the Stage 1255 witness: parameter validity,
the singleton good set at the witness state closed under the
derived step (the state steps to itself: allocation replaces
depreciated goods capital, residual compute investment replaces
outflow, shares are stationary at zero issuance, governance and
dated stocks are unchanged), positive domain floors, and the
full Stage 1255 regime at the stationary selection. The
principal theorem therefore yields equilibria at every horizon
and an infinite path at a concrete economy — constant at unit
stocks, labour `1/4`, compute quantity `1`, output `4` — and
Stage 1244's vacuity, audited in Stage 1247, is not repeated. -/
theorem equilibrium_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (Good : Set (ESCBookBudgetDynamics.EndogenousState (Fin 1)
        Unit (Fin 1)))
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1))
      (sel : DerivedSelection (Fin 1)),
      GoodStates par menu b Good ∧ s0 ∈ Good ∧
      0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      s0 ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
      DerivedRegime par b s0 sel ∧ Step' par sel s0 s0 ∧
      (∀ T : ℕ, ∃ eq : EndogenousEquilibrium (P := Unit) par menu b T,
        eq.state 0 = s0) ∧
      sel.L = 1 / 4 ∧ computeQty par s0 sel.L = 1 ∧
      outputAt par s0 sel = 4 ∧ s0.K = 1 ∧ s0.Kc = 1 := by
  have hpow : ((1 / 4 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = ((1 / 2 : ℝ)) ^ 2 by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hsimplex : VotedOwnership.Simplex witnessState.x :=
    ⟨fun _ => by norm_num [witnessState], by simp [witnessState]⟩
  have hV : ParamsValid stationaryParams :=
    ⟨⟨fun _ => by norm_num [stationaryParams],
      fun _ => by norm_num [stationaryParams],
      fun _ => by norm_num [stationaryParams],
      fun _ => by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      ⟨fun _ => by norm_num [stationaryParams],
        by simp [stationaryParams]⟩⟩,
    by norm_num [stationaryParams], by norm_num [stationaryParams],
    by norm_num [stationaryParams], by norm_num [stationaryParams],
    by norm_num [stationaryParams], by norm_num [stationaryParams],
    by unfold outflowRate; norm_num [stationaryParams],
    by unfold outflowRate; norm_num [stationaryParams],
    by norm_num [stationaryParams], by norm_num [stationaryParams],
    by norm_num [stationaryParams], by norm_num [stationaryParams],
    by norm_num [stationaryParams],
    fun _ => by norm_num [stationaryParams],
    fun _ => by norm_num [stationaryParams],
    fun _ => by norm_num [stationaryParams],
    fun _ => by norm_num [stationaryParams],
    by norm_num [stationaryParams], by norm_num [stationaryParams]⟩
  have hucostVal : JointComputeFactorChoice.unitCost
      stationaryParams.q stationaryParams.a = 1 := by
    unfold JointComputeFactorChoice.unitCost
    simp [stationaryParams]
  have hlabour : InvariantDomainAndTruncation.labourOf
      stationaryParams witnessState = 1 / 4 := by
    unfold InvariantDomainAndTruncation.labourOf
    simp [stationaryParams, witnessState]
  have hCqty : computeQty stationaryParams witnessState (1 / 4)
      = 1 := by
    unfold computeQty FirmOptimalComputeDemand.Cstar
      FirmOptimalComputeDemand.base
    rw [hucostVal]
    show ((1 / 4 : ℝ) * (8 * (1 : ℝ) ^ (1 / 4 : ℝ)
        * (1 / 4 : ℝ) ^ (1 - 1 / 4 - 1 / 4)) / 1)
      ^ (1 / (1 - 1 / 4 : ℝ)) = 1
    rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num, hpow]
    norm_num
  have hY : outputAt stationaryParams witnessState
      stationarySelection = 4 := by
    unfold outputAt ComputeAugmentedProduction.Y
    rw [show stationarySelection.L = 1 / 4 from rfl, hCqty]
    show 8 * (1 : ℝ) ^ (1 / 4 : ℝ)
        * (1 / 4 : ℝ) ^ (1 - 1 / 4 - 1 / 4) * (1 : ℝ) ^ (1 / 4 : ℝ)
      = 4
    rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num, hpow]
    norm_num
  have hRgVal : goodsReturn stationaryParams witnessState (1 / 4)
      = 3 / 2 := by
    unfold goodsReturn
      PartialDepreciationHouseholdSaving.grossReturn
      ComputeAugmentedProduction.rentC
    rw [hCqty]
    show 1 - 1 / 2 + (1 / 4 * 8 * (1 : ℝ) ^ (1 / 4 - 1 : ℝ)
        * (1 / 4 : ℝ) ^ (1 - 1 / 4 - 1 / 4)
        * (1 : ℝ) ^ (1 / 4 : ℝ)) = 3 / 2
    rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num, hpow]
    norm_num
  have hRcVal : computeReturnOf stationaryParams = 3 / 2 := by
    unfold computeReturnOf
      HouseholdPortfolioComputeEquilibrium.computeReturn outflowRate
    rw [hucostVal]
    norm_num [stationaryParams]
  have hfix : stationarySelection.L
      = EndogenousLabourAndHours.labourMap stationaryParams
        witnessState.toDynamicState
        (computeQty stationaryParams witnessState
          stationarySelection.L)
        stationarySelection.L := by
    have hhours := EndogenousLabourAndHours.hoursOf_eq
      stationaryParams witnessState.toDynamicState
      (computeQty stationaryParams witnessState (1 / 4)) (1 / 4) hV
      (fun _ => by norm_num [stationaryParams])
      (by norm_num [witnessState]) (by rw [hCqty]; norm_num)
      (by norm_num) 0
    show (1 / 4 : ℝ) = EndogenousLabourAndHours.labourMap
      stationaryParams witnessState.toDynamicState
      (computeQty stationaryParams witnessState (1 / 4)) (1 / 4)
    unfold EndogenousLabourAndHours.labourMap
    simp only [Fin.sum_univ_one]
    rw [hhours]
    norm_num [stationaryParams, witnessState]
  have hid := EndogenousIncomeExpenditureSaving.savings_nonneg_identity stationaryParams
    witnessState.toDynamicState (1 / 4)
    (computeQty stationaryParams witnessState (1 / 4))
    (goodsReturn stationaryParams witnessState (1 / 4)) hV
    (fun _ => by norm_num [stationaryParams]) hsimplex
    (by norm_num [witnessState]) (by rw [hCqty]; norm_num)
    (by norm_num) hfix (by rw [hRgVal]; norm_num) (1 / 2)
  have hsavings : EndogenousIncomeExpenditureSaving.savingsAgg
      stationaryParams witnessState.toDynamicState (1 / 4)
      (computeQty stationaryParams witnessState (1 / 4)) (1 / 2)
      (goodsReturn stationaryParams witnessState (1 / 4)) = 0 := by
    unfold EndogenousIncomeExpenditureSaving.savingsAgg
    simp only [Fin.sum_univ_one]
    rw [(hid.1 0 (by norm_num)).2]
    unfold EndogenousIncomeExpenditureSaving.marginalSavingRate
    rw [hRgVal]
    norm_num [stationaryParams]
  have hexp : expenditureAt stationaryParams witnessState
      stationarySelection = 7 / 2 := by
    have hfs := ComputeAugmentedProduction.factor_shares
      stationaryParams.A stationaryParams.α stationaryParams.γ
      witnessState.toDynamicState.K (1 / 4)
      (computeQty stationaryParams witnessState (1 / 4))
      (by norm_num [witnessState]) (by norm_num)
      (by rw [hCqty]; norm_num)
    have hY' : ComputeAugmentedProduction.Y stationaryParams.A
        stationaryParams.α stationaryParams.γ
        witnessState.toDynamicState.K (1 / 4)
        (computeQty stationaryParams witnessState (1 / 4)) = 4 := hY
    rw [hY'] at hfs
    have hγ : stationaryParams.γ = 1 / 4 := rfl
    show EndogenousIncomeExpenditureSaving.expenditureOf
      stationaryParams witnessState.toDynamicState (1 / 4)
      (computeQty stationaryParams witnessState (1 / 4)) (1 / 2)
      (goodsReturn stationaryParams witnessState (1 / 4)) = 7 / 2
    have h := hid.2.2.1
    rw [hsavings] at h
    linarith [h, hfs.1, hfs.2.1, hγ]
  have hs : witnessState
      ∈ InvariantDomainAndTruncation.InvariantStates
        stationaryParams witnessMenu witnessBounds := by
    refine ⟨by norm_num [witnessBounds, witnessState],
      by norm_num [witnessBounds, witnessState],
      by norm_num [witnessBounds, witnessState],
      by norm_num [witnessBounds, witnessState], ?_, hsimplex,
      by norm_num [witnessBounds, witnessState],
      by norm_num [witnessBounds, witnessState],
      by norm_num [witnessState], by norm_num [witnessState],
      Finset.mem_singleton_self _, Finset.mem_singleton_self _,
      ⟨by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState]⟩,
      ?_, fun _ => by norm_num [stationaryParams]⟩
    · unfold InvariantDomainAndTruncation.Adequate
      rw [hlabour]
      show computeQty stationaryParams witnessState (1 / 4)
        ≤ witnessState.Kc
      rw [hCqty]
      norm_num [witnessState]
    · funext t
      simp [witnessState, RecognisedReceipts.receipts,
        RecognisedReceipts.settledDone,
        RecognisedReceipts.settledOutage, EscPrimitives.triggered,
        RightsObligations.total]
  have hfunds : FundingPortfolioAndGoodsClosure.fundsOf
      (savingsAt stationaryParams witnessState stationarySelection)
      stationarySelection.retained = 1 := by
    unfold FundingPortfolioAndGoodsClosure.fundsOf savingsAt
    rw [show stationarySelection.L = 1 / 4 from rfl,
      show stationarySelection.D = 1 / 2 from rfl, hsavings]
    norm_num [stationarySelection]
  have hr : DerivedRegime stationaryParams witnessBounds
      witnessState stationarySelection := by
    refine ⟨fun _ => by norm_num [stationaryParams],
      by simp [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by rw [hucostVal]; norm_num,
      by norm_num [stationarySelection], by
        show (1 / 4 : ℝ)
          = ∑ i, stationaryParams.μ i * witnessState.ℓ i
        simp [stationaryParams, witnessState],
      hfix, by norm_num [stationarySelection], ?_, ?_, ?_,
      by norm_num [stationaryParams, witnessBounds,
        stationarySelection],
      by norm_num [stationarySelection], ?_,
      by norm_num [stationarySelection], Or.inl rfl, ?_, ?_⟩
    · rw [hexp, hY]
      norm_num [stationaryParams]
    · show stationarySelection.alloc
        = FundingPortfolioAndGoodsClosure.allocRequired
          stationaryParams.θ
          (outputAt stationaryParams witnessState
            stationarySelection)
          (expenditureAt stationaryParams witnessState
            stationarySelection)
          (GoodsComputeResourceConstraint.resourceCostOf
            stationaryParams.q stationaryParams.a
            (computeQty stationaryParams witnessState
              stationarySelection.L))
      rw [hY, hexp, show stationarySelection.L = 1 / 4 from rfl,
        hCqty]
      unfold FundingPortfolioAndGoodsClosure.allocRequired
        GoodsComputeResourceConstraint.resourceCostOf
      rw [hucostVal]
      norm_num [stationaryParams, stationarySelection]
    · show stationarySelection.alloc
        ∈ HouseholdBestResponseCorrespondence.portfolioBR
          (goodsReturn stationaryParams witnessState
            stationarySelection.L)
          (computeReturnOf stationaryParams)
          (FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt stationaryParams witnessState
              stationarySelection)
            stationarySelection.retained)
      rw [show stationarySelection.L = 1 / 4 from rfl, hRgVal,
        hRcVal, hfunds,
        (HouseholdBestResponseCorrespondence.portfolioBR_interval
          (Rg := (3 / 2 : ℝ)) (Rc := (3 / 2 : ℝ)) (F := (1 : ℝ))
          (by norm_num)).2.2.1 rfl]
      exact ⟨by norm_num [stationarySelection],
        by norm_num [stationarySelection]⟩
    · show FundingPortfolioAndGoodsClosure.invCOf
          stationaryParams.ph
          (FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt stationaryParams witnessState
              stationarySelection)
            stationarySelection.retained) stationarySelection.alloc
        ≤ outflowRate stationaryParams * witnessBounds.Kcmax
      rw [hfunds]
      unfold FundingPortfolioAndGoodsClosure.invCOf outflowRate
      norm_num [stationaryParams, witnessBounds, stationarySelection]
    · show (∑ j, stationarySelection.x j)
        = computeQty stationaryParams witnessState
          stationarySelection.L
      rw [show stationarySelection.L = 1 / 4 from rfl, hCqty]
      simp [stationarySelection]
    · show stationarySelection.x
        ∈ OperatorBestResponseCorrespondence.supplyBR
          stationaryParams.q (fun _ => stationaryParams.a)
          (OperatorSupplyAttainability.capOf
            witnessState.toDynamicState)
          (JointComputeFactorChoice.unitCost stationaryParams.q
            stationaryParams.a)
      rw [hucostVal,
        OperatorBestResponseCorrespondence.supplyBR_characterisation]
      refine ⟨fun j => ⟨by norm_num [stationarySelection], ?_⟩,
        fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
      · unfold OperatorSupplyAttainability.capOf
        norm_num [witnessState, stationarySelection]
      · exfalso
        unfold HeterogeneousComputeOperators.unitCostOp at hlt
        rw [show JointComputeFactorChoice.unitCost stationaryParams.q
          ((fun _ => stationaryParams.a) j) = 1 from hucostVal] at hlt
        exact lt_irrefl 1 hlt
      · exfalso
        unfold HeterogeneousComputeOperators.unitCostOp at hgt
        rw [show JointComputeFactorChoice.unitCost stationaryParams.q
          ((fun _ => stationaryParams.a) j) = 1 from hucostVal] at hgt
        exact lt_irrefl 1 hgt
  have hstep : Step' stationaryParams stationarySelection
      witnessState witnessState := by
    refine ⟨⟨by simp [stationaryParams, witnessState,
        stationarySelection],
      by norm_num [stationaryParams, witnessState,
        stationarySelection],
      ?_, ?_, Or.inl rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩,
      0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        fun _ => 1, [], witnessState.stocks.dispute⟩, ?_⟩
    · show witnessState.Kc
        = (1 - outflowRate stationaryParams) * witnessState.Kc
          + FundingPortfolioAndGoodsClosure.invCOf
            stationaryParams.ph
            (FundingPortfolioAndGoodsClosure.fundsOf
              (savingsAt stationaryParams witnessState
                stationarySelection)
              stationarySelection.retained)
            stationarySelection.alloc
      rw [hfunds]
      unfold FundingPortfolioAndGoodsClosure.invCOf outflowRate
      norm_num [stationaryParams, witnessState, stationarySelection]
    · show witnessState.x
        = ConstrainedShares.stepK stationarySelection.γi
          stationarySelection.lamUsed stationaryParams.κ
          witnessState.x
      funext i
      simp [ConstrainedShares.stepK, ConstrainedShares.saveStep,
        VotedOwnership.issue, stationaryParams, witnessState,
        stationarySelection]
    · simp [ESCBookBudgetDynamics.stepStocks,
        ESCBookBudgetDynamics.netOf,
        ESCBookBudgetDynamics.budgetLinesOf, witnessState]
  have hGood : GoodStates stationaryParams witnessMenu
      witnessBounds {witnessState} := by
    intro s hsGood
    rw [Set.mem_singleton_iff] at hsGood
    subst hsGood
    exact ⟨hs, stationarySelection, witnessState, hr, hstep,
      Set.mem_singleton witnessState⟩
  exact ⟨stationaryParams, hV, witnessMenu, witnessBounds,
    {witnessState}, witnessState, stationarySelection, hGood,
    Set.mem_singleton witnessState,
    by norm_num [witnessBounds], by norm_num [witnessBounds], hs,
    hr, hstep,
    (endogenous_equilibrium_exists stationaryParams hV witnessMenu
      witnessBounds {witnessState} hGood witnessState
      (Set.mem_singleton witnessState)
      (by norm_num [witnessBounds])
      (by norm_num [witnessBounds])).1,
    rfl, hCqty, hY, rfl, rfl⟩

#print axioms EndogenousFiniteHorizonExistence.equilibrium_witness

end EndogenousFiniteHorizonExistence

end
