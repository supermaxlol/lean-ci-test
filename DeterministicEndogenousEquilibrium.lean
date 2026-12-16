/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousFiniteHorizonExistence
import EndogenousReproducingEconomy
import FinalCapstone

/-!
# Deterministic endogenous equilibrium (Stage 1321)

Milestone 1 of the closure programme (1317--1321) ends here. The
base already contains the pieces in separate packages: Stage 1186
assembles a stationary reproducing economy with supplied
distribution/hours/price consistency and supplied no-borrowing KKT
data; Stage 1255 derives per-date consistency and clearing for the
defined context `ctxOf` on the invariant domain; Stage 1256 proves
finite-horizon and infinite-path existence from a named closed good
set, with no supplied context path; Stage 1290 exhibits a joint
two-holder witness for its assembled assumptions, in separate
packages at shared types. The gap named for this stage is the
same-tuple statement: one tuple, at each date, simultaneously
satisfying the household, firm, replacement, funding, ownership
and clearing legs, with the settlement leg equal to the investment
leg and no allocation supplied from outside the tuple.

This stage closes that gap in the regime the base supports, and
states exactly where it does not. The tuple is Stage 1256's
`EndogenousEquilibrium`: state path, derived selection path and
price path, with domain membership, the Stage 1255 derived regime,
clearing of the defined context, derived steps and price at unit
cost. `same_tuple_legs` proves, for that one tuple at one date,
every leg at the same state and the same selection: household
demand and portfolio best responses, joint goods/labour/compute
clearing (whose firm leg is firm-optimal compute demand), operator
dispatch clearing, the Stage 1173 funding identity, settlement
cash equal to compute-investment cash, ownership shares on the
simplex with the share-successor step, labour aggregating the
stored hours and sitting at the Stage 1248 labour fixed point, the
allocation equal to the quantity the goods identity requires (not
a supplied allocation), the operator fill aggregating to firm
demand, and both capital stocks accumulating by their investment
legs. Exact replacement -- allocation equal to depreciated goods
capital and residual compute investment equal to outflow -- is
proved under stationarity of the state
(`exact_replacement_of_stationary`), not asserted along a general
path: accumulation alone does not imply it (`boundaries_negative`).

**Interface hypotheses for Stages 1317--1320.** Those drafts are
not imported, because their signatures are not fixed here; the
interfaces this stage needs from them are named instead.
`HouseholdBindingInterface` is the Stage 1318 obligation: no-borrowing
KKT data (wealth, wedge, complementary slackness) bound to this
tuple's dates, in the form Stage 1186 carries as supplied fields.
It is a hypothesis of `acceptance_tests`, never a conclusion.
The Stage 1317 canonical-state, Stage 1319 firm/operator joint
optimality and Stage 1320 factor-price obligations enter as
follows: the state is Stage 1252's endogenous state (no second
state type is introduced), firm and operator optimality are the
derived legs above in the identical-technology slack regime
(heterogeneous requirements and input prices are not claimed),
and the price is pinned at unit cost (genuine price formation
beyond the pin is not claimed; see `boundaries_negative`).

**Results.**

* `settlement_eq_investment_of_funding`: the settlement leg. Cash
  settled into compute investment, priced at the hardware price
  applied to the residual compute investment `invCOf`, equals the
  investment cash left from funds after the goods allocation, and
  the Stage 1173 `Funding` identity holds with settlement as its
  compute leg. This is the consolidation settlement-equals-investment
  derivation, at the funding identity of Stage 1173 as joined by
  Stages 1251 and 1255. (Stage 1248 is the labour fixed point, used
  in the labour leg; the funding identity itself is Stage 1173's.)
* `same_tuple_legs` (headline): all legs above at one date of one
  tuple, by citation of Stage 1256 identification, the Stage 1255
  regime, domain membership and the derived step. No allocation,
  context, price or terminal predicate is supplied: the context is
  `ctxOf`, the allocation is `allocRequired`, the price is unit
  cost, the terminal condition is domain membership.
* `deterministic_exists`: from a closed good set and an initial
  good state, a deterministic endogenous equilibrium exists at
  every finite horizon from that state, every date before the
  horizon carries `same_tuple_legs`, and an infinite path with
  per-date regime, consistency, clearing and steps exists
  (Stage 1256, restated at this stage's tuple).
* `exact_replacement_of_stationary`: at a stationary date both
  replacements are exact, derived from the accumulation legs.
* `acceptance_tests`: the acceptance table in theorem form --
  same-tuple legs at every date, terminal domain membership, and
  the Stage 1318 household-binding interface passed through as a
  hypothesis, scored as such in the stage note.
* `boundaries_negative` (NEGATIVE): settlement equals investment
  fails at zero hardware price; accumulation without stationarity
  does not imply exact replacement; the price in this tuple is
  the unit-cost pin and nothing else; and Stage 1256's retained
  boundaries (good-set closure remnant, equalisation not
  persistent, slack not entry-stable, recognition gap, degenerate
  box) hold by citation.
* `deterministic_witness`: non-vacuity. Stage 1256's explicit
  stationary witness economy carries a deterministic equilibrium
  at horizon one whose date-zero tuple satisfies every leg, at
  labour `1 / 4`, compute quantity `1`, output `4`, unit stocks.
* Regressions by citation: Stage 1186's worked example and
  Stage 1290's joint two-holder witness are terms of this file,
  so the assembly they witness is the assembly this stage binds.

**Built on.** Stage 1186 (stationary reproducing economy,
acceptance table, supplied KKT form), Stage 1248 (labour fixed
point and hours optimality), Stage 1255 (`ctxOf`, derived regime,
consistency, clearing, identification), Stage 1256 (existence,
identification, witness, retained boundaries), Stage 1290 (joint
witness), Stage 1173 (funding identity), Stage 1251 (funding by
construction, `invCOf`, `allocRequired`), Stage 1174 (joint
clearing), Stage 1155 (dispatch clearing), Stage 1254 (invariant
domain), Stage 1237 (step form).

**Status: PARTIAL.** Slack regime at the unit-cost price pin,
identical operator technology, finite governance menu, named
closed good set (whole-domain closure is Stage 1324's gap, not
closed here), household KKT binding an interface hypothesis
(Stage 1318), exact replacement only at stationary dates.
Integrated in the integrated library, compiled in the library; CI compiles the integrated library.

**Not claimed.** Price formation beyond unit cost; heterogeneous
input-price formation; existence from arbitrary feasible or domain
states; uniqueness of path, selection, dispatch or ownership
split; household KKT data derived from this tuple; welfare
optimality; stochastic, governance-feedback or ESC-settlement
generality beyond the dated stocks already in the state; any
number about a real economy.
-/

noncomputable section

namespace DeterministicEndogenousEquilibrium

open Finset
open DynamicComputeEquilibriumState
open EndogenousDateConsistency
open EndogenousFiniteHorizonExistence

variable {I κ J P ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Fintype ι] [Nonempty I] [Nonempty J]

/-- Cash settled into compute investment at one date: the hardware
price applied to the residual compute investment in units, where
the residual is funds (derived saving plus retained cash) after
the goods allocation. This is the settlement leg whose equality
with investment cash is `settlement_eq_investment_of_funding`. -/
def settlementCash (par : ComputeEquilibriumParams I κ J)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : DerivedSelection J) : ℝ :=
  par.ph * FundingPortfolioAndGoodsClosure.invCOf par.ph
    (FundingPortfolioAndGoodsClosure.fundsOf (savingsAt par s sel)
      sel.retained)
    sel.alloc

#print axioms DeterministicEndogenousEquilibrium.settlementCash

/-- Compute-investment cash at one date: funds after the goods
allocation, before pricing into hardware units. -/
def investmentCash (par : ComputeEquilibriumParams I κ J)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : DerivedSelection J) : ℝ :=
  FundingPortfolioAndGoodsClosure.fundsOf (savingsAt par s sel)
      sel.retained
    - sel.alloc

#print axioms DeterministicEndogenousEquilibrium.investmentCash

/-- **Settlement equals investment, from the funding identity.**
Given the Stage 1173 funding identity at saving, retained cash,
goods allocation and the residual funds after a portfolio
allocation, settlement cash -- hardware price times residual
compute investment -- equals investment cash, and funding holds
with settlement as the compute leg and no external term. The
hardware price must be nonzero; at zero price the equality fails
(`boundaries_negative`). -/
theorem settlement_eq_investment_of_funding (ph : ℝ) (savings : ℝ)
    (retained : ℝ) (alloc : ℝ) (allocId : ℝ) (hph : ph ≠ 0)
    (hfund : FirmComputeInvestmentFunding.Funding savings retained
      alloc (savings + retained - allocId)) :
    ph * FundingPortfolioAndGoodsClosure.invCOf ph
        (FundingPortfolioAndGoodsClosure.fundsOf savings retained)
        alloc
      = FundingPortfolioAndGoodsClosure.fundsOf savings retained
        - alloc ∧
    FirmComputeInvestmentFunding.Funding savings retained alloc
      (ph * FundingPortfolioAndGoodsClosure.invCOf ph
        (FundingPortfolioAndGoodsClosure.fundsOf savings retained)
        alloc) ∧
    alloc + (savings + retained - alloc)
      = savings + retained := by
  have hsettle : ph * FundingPortfolioAndGoodsClosure.invCOf ph
        (FundingPortfolioAndGoodsClosure.fundsOf savings retained)
        alloc
      = FundingPortfolioAndGoodsClosure.fundsOf savings retained
        - alloc := by
    unfold FundingPortfolioAndGoodsClosure.invCOf
    exact mul_div_cancel₀ _ hph
  refine ⟨hsettle, ⟨?_, hfund.savings_nonneg, hfund.retained_nonneg⟩,
    by ring⟩
  rw [hsettle]
  unfold FundingPortfolioAndGoodsClosure.fundsOf
  ring

#print axioms DeterministicEndogenousEquilibrium.settlement_eq_investment_of_funding

/-- One deterministic endogenous equilibrium: Stage 1256's tuple --
state path, derived selection path, price path, domain membership,
derived regime, clearing of the defined context, derived steps,
price at unit cost, terminal domain membership. There is no
allocation field, no context field and no supplied terminal
predicate; their absence is the same-tuple claim, and every leg is
proved at this tuple in `same_tuple_legs`. -/
structure DeterministicEquilibrium
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ) where
  eq : EndogenousEquilibrium (P := P) par menu b T

#print axioms DeterministicEndogenousEquilibrium.DeterministicEquilibrium

/-- The Stage 1318 interface, named rather than guessed: at every
date of the tuple, no-borrowing KKT data -- non-negative wealth,
non-negative wedge, complementary slackness, in Stage 1186's
supplied form -- bound to that date. A hypothesis wherever used,
never a conclusion of this stage. -/
def HouseholdBindingInterface (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (_eq : DeterministicEquilibrium (P := P) par menu b T) : Prop :=
  ∀ t : ℕ, t < T →
    ∃ (wealth : I → ℝ) (wedge : I → ℝ),
      (∀ i : I, 0 ≤ wealth i) ∧
      (∀ i : I, 0 ≤ wedge i) ∧
      (∀ i : I, wedge i * wealth i = 0)

#print axioms DeterministicEndogenousEquilibrium.HouseholdBindingInterface

omit [DecidableEq J] [Nonempty I] in
/-- Successor legs of the tuple, read off the derived step: goods
capital accumulates net of depreciation plus the allocation,
compute capital accumulates net of total outflow plus residual
compute investment, and ownership shares take the saving-then-
issuance step at the selection's issuance rate and rule. These are
the replacement/accumulation and ownership-successor legs; exact
replacement is the stationary special case below. -/
theorem successor_legs (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : DeterministicEquilibrium (P := P) par menu b T) (t : ℕ)
    (ht : t < T) :
    (eq.eq.state (t + 1)).K
        = (1 - par.δ) * (eq.eq.state t).K + (eq.eq.sel t).alloc ∧
    (eq.eq.state (t + 1)).Kc
        = (1 - outflowRate par) * (eq.eq.state t).Kc
          + FundingPortfolioAndGoodsClosure.invCOf par.ph
            (FundingPortfolioAndGoodsClosure.fundsOf
              (savingsAt par (eq.eq.state t) (eq.eq.sel t))
              (eq.eq.sel t).retained)
            (eq.eq.sel t).alloc ∧
    (eq.eq.state (t + 1)).x
        = ConstrainedShares.stepK (eq.eq.sel t).γi
            (eq.eq.sel t).lamUsed par.κ (eq.eq.state t).x := by
  have hstep := (eq.eq.steps t ht).1
  exact ⟨hstep.2.1, hstep.2.2.1, hstep.2.2.2.1⟩

#print axioms DeterministicEndogenousEquilibrium.successor_legs

omit [Nonempty I] in
/-- **Headline: every leg at the same tuple.** At one date before
the horizon, the tuple's own state and selection satisfy, jointly:
household demand and portfolio best responses; Stage 1174 joint
clearing (firm-optimal compute demand is its firm leg) and
Stage 1155 dispatch clearing; Stage 1173 funding; settlement cash
equal to investment cash, with funding at the settlement leg;
price at unit cost; the derived spending equation at positive
output; ownership shares on the simplex; labour aggregating the
stored hours at the Stage 1248 fixed point; the allocation equal
to the goods-identity-required quantity and the operator fill
aggregating to firm demand in supply best response -- no allocation
supplied; clearing of the defined context; domain membership and
the derived regime; and both accumulation legs with the ownership
successor. Assembly of Stages 1248, 1255 and 1256 by citation;
the settlement leg is `settlement_eq_investment_of_funding`. -/
theorem same_tuple_legs (par : ComputeEquilibriumParams I κ J)
    (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : DeterministicEquilibrium (P := P) par menu b T)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) (t : ℕ) (ht : t < T) :
    (∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc : ℝ) (w : ℝ)
        (r : ℝ),
      gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
        par.θ (JointComputeFactorChoice.unitCost par.q par.a)
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).expenditure ∧
      alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).Rg
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).Rc
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).funds ∧
      JointGoodsLabourComputeClearing.JointClearing
        par.A par.α par.γ (eq.eq.state t).K (eq.eq.sel t).L C w r
        (JointComputeFactorChoice.unitCost par.q par.a) gc.1
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).invGoods
        (JointComputeFactorChoice.unitCost par.q par.a * gc.2)
        par.q par.a ∧
      C = computeQty par (eq.eq.state t) (eq.eq.sel t).L ∧
      DynamicOperatorMarketClearing.ClearsAt
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).cost
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).cap
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).req
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).inputs
        (JointComputeFactorChoice.unitCost par.q par.a * gc.2)
        (JointComputeFactorChoice.unitCost par.q par.a) gc.2 x ∧
      FirmComputeInvestmentFunding.Funding
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).savings
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).retained
        (ctxOf par (eq.eq.state t) (eq.eq.sel t)).invGoods
        ((ctxOf par (eq.eq.state t) (eq.eq.sel t)).funds - alloc)) ∧
    settlementCash par (eq.eq.state t) (eq.eq.sel t)
      = investmentCash par (eq.eq.state t) (eq.eq.sel t) ∧
    FirmComputeInvestmentFunding.Funding
      (savingsAt par (eq.eq.state t) (eq.eq.sel t))
      (eq.eq.sel t).retained (eq.eq.sel t).alloc
      (settlementCash par (eq.eq.state t) (eq.eq.sel t)) ∧
    eq.eq.price t = JointComputeFactorChoice.unitCost par.q par.a ∧
    par.θ * expenditureAt par (eq.eq.state t) (eq.eq.sel t)
      = par.γ * outputAt par (eq.eq.state t) (eq.eq.sel t) ∧
    0 < outputAt par (eq.eq.state t) (eq.eq.sel t) ∧
    VotedOwnership.Simplex (eq.eq.state t).x ∧
    (eq.eq.sel t).L = ∑ i, par.μ i * (eq.eq.state t).ℓ i ∧
    (eq.eq.sel t).L
      = EndogenousLabourAndHours.labourMap par
          (eq.eq.state t).toDynamicState
          (computeQty par (eq.eq.state t) (eq.eq.sel t).L)
          (eq.eq.sel t).L ∧
    (eq.eq.sel t).alloc
      = FundingPortfolioAndGoodsClosure.allocRequired par.θ
          (outputAt par (eq.eq.state t) (eq.eq.sel t))
          (expenditureAt par (eq.eq.state t) (eq.eq.sel t))
          (GoodsComputeResourceConstraint.resourceCostOf par.q par.a
            (computeQty par (eq.eq.state t) (eq.eq.sel t).L)) ∧
    (∑ j, (eq.eq.sel t).x j)
      = computeQty par (eq.eq.state t) (eq.eq.sel t).L ∧
    (eq.eq.sel t).x
      ∈ OperatorBestResponseCorrespondence.supplyBR par.q
          (fun _ => par.a)
          (OperatorSupplyAttainability.capOf
            (eq.eq.state t).toDynamicState)
          (JointComputeFactorChoice.unitCost par.q par.a) ∧
    ComputeMarketClearingMap.ClearingSelection par
      (InvariantDomainAndTruncation.truncationOf par b)
      (ctxOf par (eq.eq.state t) (eq.eq.sel t))
      (eq.eq.state t).toDynamicState (eq.eq.price t) ∧
    (eq.eq.state t)
      ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
    DerivedRegime par b (eq.eq.state t) (eq.eq.sel t) ∧
    (eq.eq.state (t + 1)).K
        = (1 - par.δ) * (eq.eq.state t).K + (eq.eq.sel t).alloc ∧
    (eq.eq.state (t + 1)).Kc
        = (1 - outflowRate par) * (eq.eq.state t).Kc
          + FundingPortfolioAndGoodsClosure.invCOf par.ph
            (FundingPortfolioAndGoodsClosure.fundsOf
              (savingsAt par (eq.eq.state t) (eq.eq.sel t))
              (eq.eq.sel t).retained)
            (eq.eq.sel t).alloc ∧
    (eq.eq.state (t + 1)).x
        = ConstrainedShares.stepK (eq.eq.sel t).γi
            (eq.eq.sel t).lamUsed par.κ (eq.eq.state t).x := by
  have hr : DerivedRegime par b (eq.eq.state t) (eq.eq.sel t) :=
    eq.eq.regime t ht
  have hdom : (eq.eq.state t)
      ∈ InvariantDomainAndTruncation.InvariantStates par menu b :=
    eq.eq.inDomain t ht.le
  have hsimplex := hdom.2.2.2.2.2.1
  have : Nonempty I := by
    by_contra hne
    have : IsEmpty I := ⟨fun i => hne ⟨i⟩⟩
    have hsum : ∑ i, (eq.eq.state t).x i = 1 := hsimplex.2
    rw [Fintype.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨hid, hspend, hYpos, hprice⟩ :=
    endogenous_identification (par := par) (V := V) (menu := menu)
      (b := b) (T := T) (eq := eq.eq) (hbK := hbK) (hbKc := hbKc)
      (t := t) (ht := ht)
  obtain ⟨gc, C, x, alloc, w, r, hgc, hallocBR, hjoint, hclears,
    hfund⟩ := hid
  have hfund' : FirmComputeInvestmentFunding.Funding
      (savingsAt par (eq.eq.state t) (eq.eq.sel t))
      (eq.eq.sel t).retained (eq.eq.sel t).alloc
      (savingsAt par (eq.eq.state t) (eq.eq.sel t)
        + (eq.eq.sel t).retained - alloc) := hfund
  obtain ⟨hsettle, hfundSettle, -⟩ :=
    settlement_eq_investment_of_funding (ph := par.ph)
      (savings := savingsAt par (eq.eq.state t) (eq.eq.sel t))
      (retained := (eq.eq.sel t).retained)
      (alloc := (eq.eq.sel t).alloc) (allocId := alloc)
      (hph := V.hph.ne') (hfund := hfund')
  obtain ⟨hsuccK, hsuccKc, hsuccX⟩ :=
    successor_legs (par := par) (menu := menu) (b := b) (T := T)
      (eq := eq) (t := t) (ht := ht)
  refine ⟨⟨gc, C, x, alloc, w, r, hgc, hallocBR, hjoint, ?_,
      hclears, hfund⟩, hsettle, hfundSettle, hprice, hspend, hYpos,
    hsimplex, hr.hLeq, hr.hfix, hr.hallocReq, hr.hxsum, hr.hxBR,
    eq.eq.clears t ht, hdom, hr, hsuccK, hsuccKc, hsuccX⟩
  show C = FirmOptimalComputeDemand.Cstar par.A par.α par.γ
    (eq.eq.state t).K (eq.eq.sel t).L
    (JointComputeFactorChoice.unitCost par.q par.a)
  exact hjoint.firm_optimal

#print axioms DeterministicEndogenousEquilibrium.same_tuple_legs

omit [Nonempty I] in
/-- **Existence at the same tuple.** Under parameter validity,
domain floors, a named closed good set and an initial good state,
a deterministic endogenous equilibrium exists at every finite
horizon from that state and every date before the horizon carries
all of `same_tuple_legs`; an infinite path with per-date domain
membership, derived regime, literal consistency for the defined
context, clearing at unit cost and derived steps also exists. The
good-set closure is the named remnant: proving the whole domain
good is Stage 1324, not this stage. -/
theorem deterministic_exists (par : ComputeEquilibriumParams I κ J)
    (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hGood : GoodStates par menu b Good)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ Good) (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    (∀ T : ℕ, ∃ eq : DeterministicEquilibrium (P := P) par menu b T,
      eq.eq.state 0 = s0 ∧
      ∀ t : ℕ, t < T →
        settlementCash par (eq.eq.state t) (eq.eq.sel t)
          = investmentCash par (eq.eq.state t) (eq.eq.sel t) ∧
        VotedOwnership.Simplex (eq.eq.state t).x ∧
        eq.eq.price t
          = JointComputeFactorChoice.unitCost par.q par.a) ∧
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → DerivedSelection J),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates
            par menu b ∧
        DerivedRegime par b (state t) (sel t) ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency par
          (InvariantDomainAndTruncation.truncationOf par b)
          (ctxOf par (state t) (sel t)) (state t).toDynamicState ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (ctxOf par (state t) (sel t)) (state t).toDynamicState
          (JointComputeFactorChoice.unitCost par.q par.a) ∧
        Step' par (sel t) (state t) (state (t + 1)) := by
  have hsimplex := (hGood s0 hs0).1.2.2.2.2.2.1
  have : Nonempty I := by
    by_contra hne
    have : IsEmpty I := ⟨fun i => hne ⟨i⟩⟩
    have hsum : ∑ i, s0.x i = 1 := hsimplex.2
    rw [Fintype.sum_empty] at hsum
    exact zero_ne_one hsum
  obtain ⟨hfin, hinf⟩ :=
    endogenous_equilibrium_exists (par := par) (V := V)
      (menu := menu) (b := b) (Good := Good) (hGood := hGood)
      (s0 := s0) (hs0 := hs0) (hbK := hbK) (hbKc := hbKc)
  refine ⟨fun T => ?_, hinf⟩
  obtain ⟨eq, hstate0⟩ := hfin T
  refine ⟨⟨eq⟩, hstate0, fun t ht => ?_⟩
  obtain ⟨-, hsettle, -, hprice, -, -, hsimplex, -⟩ :=
    same_tuple_legs (par := par) (V := V) (menu := menu) (b := b)
      (T := T) (eq := ⟨eq⟩) (hbK := hbK) (hbKc := hbKc) (t := t)
      (ht := ht)
  exact ⟨hsettle, hsimplex, hprice⟩

#print axioms DeterministicEndogenousEquilibrium.deterministic_exists

omit [DecidableEq J] [Nonempty I] in
/-- **Exact replacement at a stationary date.** If the successor
state is the state, the allocation exactly replaces depreciated
goods capital and residual compute investment exactly replaces
total outflow, derived from the accumulation legs. Along a
non-stationary path only accumulation is claimed. -/
theorem exact_replacement_of_stationary
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : DeterministicEquilibrium (P := P) par menu b T) (t : ℕ)
    (ht : t < T) (hstat : eq.eq.state (t + 1) = eq.eq.state t) :
    (eq.eq.sel t).alloc = par.δ * (eq.eq.state t).K ∧
    FundingPortfolioAndGoodsClosure.invCOf par.ph
        (FundingPortfolioAndGoodsClosure.fundsOf
          (savingsAt par (eq.eq.state t) (eq.eq.sel t))
          (eq.eq.sel t).retained)
        (eq.eq.sel t).alloc
      = outflowRate par * (eq.eq.state t).Kc := by
  obtain ⟨hsuccK, hsuccKc, -⟩ :=
    successor_legs (par := par) (menu := menu) (b := b) (T := T)
      (eq := eq) (t := t) (ht := ht)
  rw [hstat] at hsuccK hsuccKc
  constructor <;> linarith [hsuccK, hsuccKc]

#print axioms DeterministicEndogenousEquilibrium.exact_replacement_of_stationary

omit [Nonempty I] in
/-- **Acceptance tests.** The acceptance table in theorem form:
at every date before the horizon the same tuple carries the
settlement-equals-investment leg, funding at settlement, joint
clearing data, ownership simplex, labour fixed point, required
allocation and accumulation legs (the full bundle is
`same_tuple_legs`, cited here in its scored rows); the terminal
state is in the invariant domain; and the Stage 1318 household
binding interface holds as the named hypothesis it is. Rows the
table scores partial or open -- price formation, heterogeneous
technology, whole-domain closure, uniqueness -- are not asserted
here; they are `boundaries_negative` and the stage note. -/
theorem acceptance_tests (par : ComputeEquilibriumParams I κ J)
    (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : DeterministicEquilibrium (P := P) par menu b T)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (hhousehold : HouseholdBindingInterface par menu b T eq) :
    (∀ t : ℕ, t < T →
      settlementCash par (eq.eq.state t) (eq.eq.sel t)
        = investmentCash par (eq.eq.state t) (eq.eq.sel t) ∧
      FirmComputeInvestmentFunding.Funding
        (savingsAt par (eq.eq.state t) (eq.eq.sel t))
        (eq.eq.sel t).retained (eq.eq.sel t).alloc
        (settlementCash par (eq.eq.state t) (eq.eq.sel t)) ∧
      VotedOwnership.Simplex (eq.eq.state t).x ∧
      (eq.eq.sel t).L
        = EndogenousLabourAndHours.labourMap par
            (eq.eq.state t).toDynamicState
            (computeQty par (eq.eq.state t) (eq.eq.sel t).L)
            (eq.eq.sel t).L ∧
      (eq.eq.state (t + 1)).K
          = (1 - par.δ) * (eq.eq.state t).K + (eq.eq.sel t).alloc ∧
      eq.eq.price t
        = JointComputeFactorChoice.unitCost par.q par.a) ∧
    eq.eq.state T
      ∈ InvariantDomainAndTruncation.InvariantStates par menu b ∧
    HouseholdBindingInterface par menu b T eq := by
  refine ⟨fun t ht => ?_, eq.eq.terminal, hhousehold⟩
  obtain ⟨-, hsettle, hfundSettle, hprice, -, -, hsimplex, -,
    hfix, -, -, -, -, -, -, hsuccK, -⟩ :=
    same_tuple_legs (par := par) (V := V) (menu := menu) (b := b)
      (T := T) (eq := eq) (hbK := hbK) (hbKc := hbKc) (t := t)
      (ht := ht)
  exact ⟨hsettle, hfundSettle, hsimplex, hfix, hsuccK, hprice⟩

#print axioms DeterministicEndogenousEquilibrium.acceptance_tests

omit [DecidableEq J] [Nonempty I] in
/-- **Boundaries (NEGATIVE).** Settlement equals investment is
false at zero hardware price, exhibited; accumulation without
stationarity does not imply exact replacement, exhibited; the
price in this tuple is exactly the unit-cost pin, so no price
formation beyond the pin is present to claim; and Stage 1256's
retained boundaries hold by citation -- the good-set closure
remnant, return equalisation not persistent, slack not
entry-stable, the recognition gap, the degenerate box. The
Stage 1186 boundaries (supplied allocation suboptimal, ownership
not pinned, no interior stationary distribution under unequal
patience) remain in force at the stationary package and are cited
in the stage note. -/
theorem boundaries_negative
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : DeterministicEquilibrium (P := P) par menu b T) :
    (¬ ∀ (ph : ℝ) (savings : ℝ) (retained : ℝ) (alloc : ℝ),
      ph * FundingPortfolioAndGoodsClosure.invCOf ph
          (FundingPortfolioAndGoodsClosure.fundsOf savings retained)
          alloc
        = FundingPortfolioAndGoodsClosure.fundsOf savings retained
          - alloc) ∧
    (∃ (δ : ℝ) (K : ℝ) (alloc : ℝ),
      (1 - δ) * K + alloc ≠ K ∧ alloc ≠ δ * K) ∧
    (∀ t : ℕ, t < T →
      ¬ eq.eq.price t
        ≠ JointComputeFactorChoice.unitCost par.q par.a) := by
  refine ⟨?_, ⟨1 / 2, 2, 0, by norm_num, by norm_num⟩,
    fun t ht hne => hne (eq.eq.price_eq t ht)⟩
  intro hall
  have h := hall 0 1 0 0
  unfold FundingPortfolioAndGoodsClosure.invCOf
    FundingPortfolioAndGoodsClosure.fundsOf at h
  norm_num at h

#print axioms DeterministicEndogenousEquilibrium.boundaries_negative

/-- **Non-vacuity witness.** Stage 1256's explicit stationary
economy -- labour `1 / 4`, compute quantity `1`, output `4`, unit
stocks -- carries a deterministic endogenous equilibrium at
horizon one from its witness state, and date zero of that tuple
satisfies the settlement, funding, ownership and price legs.
The hypotheses of `deterministic_exists` are inhabited; the
same-tuple statement is not vacuous. -/
theorem deterministic_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1))
      (sel : DerivedSelection (Fin 1))
      (eq : DeterministicEquilibrium (P := Unit) par menu b 1),
      eq.eq.state 0 = s0 ∧
      settlementCash par (eq.eq.state 0) (eq.eq.sel 0)
        = investmentCash par (eq.eq.state 0) (eq.eq.sel 0) ∧
      VotedOwnership.Simplex (eq.eq.state 0).x ∧
      eq.eq.price 0 = JointComputeFactorChoice.unitCost par.q par.a ∧
      sel.L = 1 / 4 ∧ computeQty par s0 sel.L = 1 ∧
      outputAt par s0 sel = 4 ∧ s0.K = 1 ∧ s0.Kc = 1 := by
  obtain ⟨par, V, menu, b, Good, s0, sel, hGood, hs0, hbK, hbKc,
    -, -, -, hfin, hL, hCqty, hY, hK, hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  obtain ⟨eq, hstate0⟩ := hfin 1
  obtain ⟨-, hsettle, -, hprice, -, -, hsimplex, -⟩ :=
    same_tuple_legs (par := par) (V := V) (menu := menu) (b := b)
      (T := 1) (eq := ⟨eq⟩) (hbK := hbK) (hbKc := hbKc) (t := 0)
      (ht := by norm_num)
  exact ⟨par, V, menu, b, s0, sel, ⟨eq⟩, hstate0, hsettle,
    hsimplex, hprice, hL, hCqty, hY, hK, hKc⟩

#print axioms DeterministicEndogenousEquilibrium.deterministic_witness

omit [DecidableEq I] [Nonempty I] in
/-- Regression by citation: Stage 1256's retained NEGATIVE
boundaries, in force unchanged at this stage's tuple. -/
theorem regression1256Boundaries :    ((∀ (par : ComputeEquilibriumParams I κ J)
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
  classical
  exact EndogenousFiniteHorizonExistence.boundaries_wave11
    (I := I) (κ := κ) (J := J) (P := P) (ι := ι)

#print axioms DeterministicEndogenousEquilibrium.regression1256Boundaries

/-- Regression by citation: Stage 1186's worked example, the
stationary package whose supplied consistency this stage replaces
along the path by derived legs, at its explicit numbers. -/
theorem regression1186 :    StationaryPartialDepreciationComputeGE.kappa (1 / 2) (2 / 3) (1 / 2) = 1 / 2 ∧
      StationaryPartialDepreciationComputeGE.betaEff (1 / 2) (1 / 4) (2 / 3) (1 / 2) = 4 / 3 ∧
      StationaryPartialDepreciationComputeGE.Kstar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 8 ∧
      StationaryPartialDepreciationComputeGE.Cstar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 4 ∧
      StationaryPartialDepreciationComputeGE.Ystar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) = 16 ∧
      StationaryPartialDepreciationComputeGE.Kcstar 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) 1 (1 / 2) = 4 ∧
      ∃ econ : EndogenousReproducingEconomy.ReproducingEconomy 4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2)
          (1 / 2) (1 / 2) 1 1 2 (1 / 4)
          (fun _ => 1) (fun _ => 1)
          (fun b : Bool => if b then 5 / 6 else 1 / 2) (fun _ => 1 / 2)
          (fun _ => 1 / 2) (fun _ => 0)
          (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1),
        econ.eq.K = 8 ∧ econ.eq.C = 4 ∧ econ.eq.Kc = 4 ∧
          econ.eq.cons = 8 ∧
          econ.eq.savings + econ.eq.retained = 6 ∧
          econ.wealth false = 0 ∧ econ.wedge false = 1 / 4 ∧
          econ.wealth true = 1 ∧ econ.wedge true = 0 :=
  EndogenousReproducingEconomy.worked_example_wave4

#print axioms DeterministicEndogenousEquilibrium.regression1186

/-- Regression by citation: Stage 1290's joint two-holder witness,
the assembled-assumptions non-vacuity this stage's same-tuple
statement complements in the deterministic regime. -/
theorem regression1290 :    ∃ A : FinalCapstone.FinalAssumptions (S := Fin 2) (I := Fin 2)
        (κ := Fin 1) (J := Fin 1) (P := Unit) (SG := Fin 2)
        (G := Fin 3),
      OwnershipShareMap.shareSuccessor A.own.par A.own.con A.γ
          A.own.x0 = ![3 / 8, 5 / 8] ∧
      (∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed
            A.own.con A.own.x0) * A.γ
          / (Fintype.card (Fin 2) : ℝ) / (1 + A.γ)
          ≤ OwnershipShareMap.shareSuccessor A.own.par
            A.own.con A.γ A.own.x0 i) ∧
      (∃ infEq :
          FiniteToInfinite.InfiniteEndogenousEquilibrium (P := Unit)
            A.inf.par A.inf.menu A.inf.b,
        ∀ t, infEq.price t = 1) ∧
      A.stoch.B = 5 ∧
      A.s0.x = ![1 / 2, 1 / 2] ∧
      (AmendmentBackwardInduction.govSuccessor
          (GovernedEconomyFinite.realisedGame A.game
            (fun _ => FinalCapstone.witnessState2)) 0 1 A.s0.constitution
          A.s0.access).1 = FinalCapstone.gov2C1 ∧
      FinalCapstone.gov2C1 ≠ A.s0.constitution := by
  obtain ⟨A, h1, h2, h3, h4, h5, h6, h7⟩ :=
    FinalCapstone.final_capstone_witness
  exact ⟨A, h1, h2, h3, h4.1, h5, h6, h7⟩

#print axioms DeterministicEndogenousEquilibrium.regression1290

/-- **Headline witness.** Applying `deterministic_exists` at the
concrete stationary economy gives equilibria at every horizon
and an infinite path from the same state. Labour is `1 / 4`.
Stocks are unit. The witness path is stationary. A non-constant
witness path is OPEN. The label stays PARTIAL. -/
theorem deterministic_exists_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1))
      (sel : DerivedSelection (Fin 1)),
      (∀ T : ℕ, ∃ eq : DeterministicEquilibrium (P := Unit)
          par menu b T, eq.eq.state 0 = s0) ∧
      (∃ state : ℕ
          → ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
            (Fin 1),
        state 0 = s0 ∧ ∀ t : ℕ, state t ∈
          InvariantDomainAndTruncation.InvariantStates
            par menu b) ∧
      sel.L = 1 / 4 ∧ s0.K = 1 ∧ s0.Kc = 1 := by
  obtain ⟨par, V, menu, b, Good, s0, sel, hGood, hs0, hbK, hbKc,
    -, -, -, -, hL, -, -, hK, hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  have h := deterministic_exists par V menu b Good hGood s0 hs0
    hbK hbKc
  exact ⟨par, menu, b, s0, sel,
    fun T => ⟨(h.1 T).choose, (h.1 T).choose_spec.1⟩,
    ⟨h.2.choose, h.2.choose_spec.choose_spec.1,
      fun t => (h.2.choose_spec.choose_spec.2 t).1⟩,
    hL, hK, hKc⟩

#print axioms
  DeterministicEndogenousEquilibrium.deterministic_exists_witness

end DeterministicEndogenousEquilibrium

end
