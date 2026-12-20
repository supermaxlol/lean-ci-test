/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState
import DeterministicEndogenousEquilibrium
import FiniteHorizonEndogenousExistence
import WholeDomainSuccessorClosure

/-!
# Full formula capstone (Stage 1516)

Roadmap 1467--1516 (Full Formula), Stage 1516: `FullFormulaCapstone`.
Integrated in v2.33. The formula is S_{t+1} = T(S_t, Gamma(S_t)) with
S_0 in the viability kernel V-infinity. This stage composes the landed
base only: it does not redefine the canonical state, the viability
kernel, the ESC layer or the organs, and it does not claim the
neighbouring stages 1467--1515, which are mentioned in prose only.

**Headline.** `bridge_headline` composes, inside its proof, Stage 1324
`WholeDomainSuccessorClosure.kernel_subset_domain`, `kernel_good`,
`kernel_maximal`, `mem_kernel_iff_successor`, `kernel_labour_pos`,
`kernel_floors` and `equilibrium_from_kernel` (which itself applies
Stage 1256 `equilibrium_from_supplied_good_set` with the constructed
kernel, via `kernel_good`, as its good set; no good set is supplied
here). From supplied parameters, validity, menu, bounds with
`0 < b.Kmin` and `0 ≤ b.Kcmin`, and a kernel-selected initial state, it
derives: the kernel is contained in the invariant domain; the kernel is
good; every good set is contained in the kernel, so the kernel is the
maximal good set; the initial state is in the domain; a derived
selection and step take the initial state to a successor again in the
kernel, so viability is preserved one step, not merely at the initial
date; stored-hours aggregate labour at the initial state is positive;
the initial state sits above the compute, cash and reserve floors with
reserve inside cash and non-negative escrow; an endogenous equilibrium
exists at every finite horizon starting at the initial state; and an
infinite path from there carries domain membership, the derived regime,
date consistency, clearing at unit cost and derived steps at every date.
That is the viability-kernel content of the formula at this stage:
S_0 in the kernel, successors staying viable. It is not the whole
Full Formula: the state buffer, decision-architecture enlargement,
transition drift, valuation and reconciliation legs of the roadmap,
and the ultimate test joining them to measured quantities, are not
composed here and remain OPEN.

**Same-tuple headline.** `bridge_headline_same_tuple_PARTIAL` is the
audit-sketch composition, as in Stage 1656: Stage 1324 `kernel_good`
feeds the constructed kernel to Stage 1321
`DeterministicEndogenousEquilibrium.deterministic_exists`, and
`DeterministicEndogenousEquilibrium.same_tuple_legs` is applied at
every date before every horizon to that one deterministic tuple. It
derives, at the same state and selection at each date: settlement cash
equal to investment cash with the funding identity at the settlement
leg; price at unit cost; derived spending at positive output; simplex
ownership; labour aggregating stored hours at its fixed point;
clearing of the defined context; domain membership and the derived
regime; both accumulation legs and the ownership successor; household
demand and portfolio best responses with joint and dispatch clearing;
the allocation equal to the goods-identity-required quantity; and the
operator fill aggregating to firm demand in supply best response. The
infinite viable path is derived with it. The scalar buffer,
enlargement and detachment legs are not conjoined to this headline:
no landed definition joins them to this tuple, so they remain OPEN.

**Changed statements (old to new).** Old: beside the kernel headline
sat a scalar layer, `fullFormulaLegs` with `fullFormulaLegs_unfolding`
packing its own three hypotheses (`0 ≤ buffer`, `0 < enlargement`,
`detachment ≤ bound`) as its conclusion, a scalar buffer NEGATIVE and
witness, and two projection re-exports (`bridge_headline_kernel_subset`,
`bridge_witness`). New: the scalar layer and both projections are
removed. No landed definition links buffer, enlargement or detachment
to the kernel tuple `(par, menu, b, s0)`: Stages 1471, 1473 and 1476
state them over free reals, so composing them here would be a glued
conjunction of unrelated statements, and those legs are OPEN below
instead. The headline conclusion adds the derived successor-in-kernel,
positive-labour and floors legs; its hypotheses are unchanged.
`bridge_headline_same_tuple_PARTIAL` and its concrete witness are new,
with the same hypotheses as `bridge_headline`. The NEGATIVE adds the
derived leg that the whole domain is not a good set, and applies to
both headlines. The witness exports the added legs at the concrete
economy.

**Hypotheses left, and why.** `V : ParamsValid par` remains supplied
because the Stage 1256 clearing and date-consistency derivations
require parameter validity and no landed theorem derives validity from
an arbitrary `par`. `hs0 : s0 ∈ SuccessorViabilityKernel par menu b`
remains supplied because kernel membership is not derivable from domain
feasibility: the NEGATIVE exhibits a domain-feasible zero-hours state
outside the kernel and shows the whole domain is not good, so no
theorem puts an arbitrary feasible initial state in the kernel.
`hbK : 0 < b.Kmin` and `hbKc : 0 ≤ b.Kcmin` remain supplied because the
Stage 1256 clearing and consistency derivations require positive
floors; `kernel_floors` derives where a kernel state sits relative to
the floors, not the sign of the floors themselves. `par`, `menu` and
`b` are the supplied objects of the model.

**NEGATIVE.** `feasible_not_viable_NEGATIVE` is same-model, from
Stage 1324 `feasible_not_viable_kernel`: a domain-feasible zero-hours
state is outside the kernel, the whole domain is not a good set, the
kernel is a proper subset of the domain, and whole-domain successor
closure fails. Kernel selection of the initial state is therefore
load-bearing; the headline cannot be stated from an arbitrary feasible
state, and `hs0` cannot be weakened to domain membership.

**Non-vacuity.** `witness_concrete` applies `bridge_headline` at the
Stage 1256 `equilibrium_witness` economy, which supplies validity, a
good set, bounds with positive floors and a unit-stock initial state;
Stage 1324 `kernel_maximal` puts that state in the kernel. The
witness exports the headline conclusion, successor, labour and floors
legs included, at that concrete economy.

**Supplied:** parameters, validity, menu, bounds, and the
kernel-selected initial state, for the exact reasons above.
**Derived:** kernel subset, goodness and maximality, successor staying
in the kernel, positive labour, floors, finite-horizon existence at
every horizon, and the infinite viable path, all composed from the
imported theorems named above. No conclusion leg is a supplied
hypothesis, a structure field, an unfolded definition or a checklist.

**Built on.** `CanonicalEconomicState`,
`DeterministicEndogenousEquilibrium` (Stage 1321
`deterministic_exists` and `same_tuple_legs`),
`FiniteHorizonEndogenousExistence`, `WholeDomainSuccessorClosure`, and
through them `EndogenousFiniteHorizonExistence`.

**Status: PARTIAL, with OPEN items.** The kernel composition above is
proved as stated. OPEN: the buffer, enlargement, detachment,
valuation, reconciliation and transition-drift legs, because no landed
definition joins those free-real quantities to the kernel tuple, and
the ultimate test; no claim that the ultimate test is passed.
Measurable state, architecture, transition and kernel with
preregistered falsifier and holdout remain the empirical obligation.
The witness numbers are illustrative stated numbers, not
measurements.
-/

namespace FullFormulaCapstone

noncomputable section

/-- Bridge headline (PARTIAL composition): from a kernel-selected
initial state, the kernel is contained in the domain, is good, and is
the maximal good set (Stage 1324 `kernel_subset_domain`, `kernel_good`,
`kernel_maximal`); a derived step takes the initial state to a successor
again in the kernel (`mem_kernel_iff_successor`), with positive
stored-hours labour (`kernel_labour_pos`) and the domain floors
(`kernel_floors`); and Stage 1324 `equilibrium_from_kernel`, applying
Stage 1256 `equilibrium_from_supplied_good_set` to the constructed
kernel, gives an endogenous equilibrium at every finite horizon and an
infinite viable path with domain, regime, date consistency, clearing at
unit cost and derived steps at every date. No good set is supplied.
Hypotheses left supplied, with exact reasons, and the OPEN Full Formula
legs are listed in the header. -/
theorem bridge_headline {I κ J P : Type*} [Fintype I] [DecidableEq I]
    [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
      (P := P) par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
        par menu b ⊆
      InvariantDomainAndTruncation.InvariantStates (P := P) par menu b ∧
    EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b
        (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
          par menu b) ∧
    (∀ S : Set (ESCBookBudgetDynamics.EndogenousState I P J),
      EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b S →
      S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
        par menu b) ∧
    s0 ∈ InvariantDomainAndTruncation.InvariantStates (P := P)
        par menu b ∧
    (∃ (sel : EndogenousDateConsistency.DerivedSelection J)
        (s1 : ESCBookBudgetDynamics.EndogenousState I P J),
      EndogenousDateConsistency.DerivedRegime (P := P) par b s0 sel ∧
      EndogenousFiniteHorizonExistence.Step' (P := P) par sel s0 s1 ∧
      s1 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := P) par menu b) ∧
    0 < InvariantDomainAndTruncation.labourOf par s0 ∧
    b.Kcmin ≤ s0.Kc ∧
    b.cashMin ≤ s0.stocks.cash ∧
    b.reserveMin ≤ s0.stocks.reserve ∧
    s0.stocks.reserve ≤ s0.stocks.cash ∧
    0 ≤ s0.stocks.escrow ∧
    (∀ T : ℕ, ∃ eq :
        EndogenousFiniteHorizonExistence.EndogenousEquilibrium (P := P)
          par menu b T,
      eq.state 0 = s0) ∧
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates (P := P)
            par menu b ∧
        EndogenousDateConsistency.DerivedRegime (P := P) par b
          (state t) (sel t) ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (state t) (sel t))
          (state t).toDynamicState ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (state t) (sel t))
          (state t).toDynamicState
          (JointComputeFactorChoice.unitCost par.q par.a) ∧
        EndogenousFiniteHorizonExistence.Step' (P := P) par (sel t)
          (state t) (state (t + 1)) := by
  have hsubset :=
    WholeDomainSuccessorClosure.kernel_subset_domain (P := P) par menu b
  have hgood :=
    WholeDomainSuccessorClosure.kernel_good (P := P) par menu b
  obtain ⟨-, sel0, s1, hregime0, hstep0, hs1⟩ :=
    (WholeDomainSuccessorClosure.mem_kernel_iff_successor (P := P)
      par menu b s0).mp hs0
  have hlabour :=
    WholeDomainSuccessorClosure.kernel_labour_pos (P := P) par menu b
      s0 hs0
  obtain ⟨hKcmin, hcashMin, hreserveMin, hreserve_le_cash, hescrow⟩ :=
    WholeDomainSuccessorClosure.kernel_floors (P := P) par menu b s0 hs0
  obtain ⟨hfin, hinf⟩ :=
    WholeDomainSuccessorClosure.equilibrium_from_kernel (P := P)
      par V menu b s0 hs0 hbK hbKc
  exact ⟨hsubset, hgood,
    fun S hS =>
      WholeDomainSuccessorClosure.kernel_maximal (P := P) par menu b S hS,
    hsubset hs0, ⟨sel0, s1, hregime0, hstep0, hs1⟩, hlabour,
    hKcmin, hcashMin, hreserveMin, hreserve_le_cash, hescrow,
    hfin, hinf⟩

/-- Same-tuple bridge headline (PARTIAL composition, audit sketch, as
in Stage 1656): Stage 1324 `kernel_good` feeds the constructed kernel
to Stage 1321 `DeterministicEndogenousEquilibrium.deterministic_exists`,
and `DeterministicEndogenousEquilibrium.same_tuple_legs` is applied at
every date before every horizon to that one deterministic tuple,
deriving settlement equal to investment, funding, unit-cost price,
derived spending, simplex ownership, labour aggregation and fixed
point, clearing, domain and regime, accumulation and ownership
successor, best responses with joint and dispatch clearing, required
allocation and operator supply legs at the same state and selection.
The infinite viable path is derived with it. The scalar buffer,
enlargement and detachment legs are not conjoined: no landed
definition joins them to this tuple, so they remain OPEN (see header).
Hypotheses are those of `bridge_headline`, left supplied for the exact
reasons in the header. -/
theorem bridge_headline_same_tuple_PARTIAL {I κ J P : Type*} [Fintype I]
    [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I]
    [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hs0 : s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
      (P := P) par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b
        (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
          par menu b) ∧
    (∀ S : Set (ESCBookBudgetDynamics.EndogenousState I P J),
      EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b S →
      S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
        par menu b) ∧
    0 < InvariantDomainAndTruncation.labourOf par s0 ∧
    (b.Kcmin ≤ s0.Kc ∧ b.cashMin ≤ s0.stocks.cash ∧
      b.reserveMin ≤ s0.stocks.reserve ∧
      s0.stocks.reserve ≤ s0.stocks.cash ∧ 0 ≤ s0.stocks.escrow) ∧
    (∀ T : ℕ, ∃ eq :
        DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := P) par menu b T,
      eq.eq.state 0 = s0 ∧
      ∀ t : ℕ, t < T →
        DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state t) (eq.eq.sel t)
          = DeterministicEndogenousEquilibrium.investmentCash par
            (eq.eq.state t) (eq.eq.sel t) ∧
        FirmComputeInvestmentFunding.Funding
          (EndogenousDateConsistency.savingsAt par (eq.eq.state t)
            (eq.eq.sel t))
          (eq.eq.sel t).retained (eq.eq.sel t).alloc
          (DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state t) (eq.eq.sel t)) ∧
        eq.eq.price t
          = JointComputeFactorChoice.unitCost par.q par.a ∧
        par.θ * EndogenousDateConsistency.expenditureAt par
            (eq.eq.state t) (eq.eq.sel t)
          = par.γ * EndogenousDateConsistency.outputAt par
            (eq.eq.state t) (eq.eq.sel t) ∧
        VotedOwnership.Simplex (eq.eq.state t).x ∧
        (eq.eq.sel t).L = ∑ i, par.μ i * (eq.eq.state t).ℓ i ∧
        (eq.eq.sel t).L
          = EndogenousLabourAndHours.labourMap par
              (eq.eq.state t).toDynamicState
              (EndogenousDateConsistency.computeQty par
                (eq.eq.state t) (eq.eq.sel t).L)
              (eq.eq.sel t).L ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
            (eq.eq.sel t))
          (eq.eq.state t).toDynamicState (eq.eq.price t) ∧
        (eq.eq.state t)
          ∈ InvariantDomainAndTruncation.InvariantStates (P := P)
            par menu b ∧
        EndogenousDateConsistency.DerivedRegime (P := P) par b
          (eq.eq.state t) (eq.eq.sel t) ∧
        (eq.eq.state (t + 1)).K
          = (1 - par.δ) * (eq.eq.state t).K + (eq.eq.sel t).alloc ∧
        (eq.eq.state (t + 1)).Kc
          = (1 - DynamicComputeEquilibriumState.outflowRate par)
              * (eq.eq.state t).Kc
            + FundingPortfolioAndGoodsClosure.invCOf par.ph
                (FundingPortfolioAndGoodsClosure.fundsOf
                  (EndogenousDateConsistency.savingsAt par
                    (eq.eq.state t) (eq.eq.sel t))
                  (eq.eq.sel t).retained)
                (eq.eq.sel t).alloc ∧
        (eq.eq.state (t + 1)).x
          = ConstrainedShares.stepK (eq.eq.sel t).γi
              (eq.eq.sel t).lamUsed par.κ (eq.eq.state t).x ∧
        (∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc : ℝ) (w : ℝ)
            (r : ℝ),
          gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
            par.θ (JointComputeFactorChoice.unitCost par.q par.a)
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).expenditure ∧
          alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).Rg
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).Rc
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).funds ∧
          JointGoodsLabourComputeClearing.JointClearing
            par.A par.α par.γ (eq.eq.state t).K (eq.eq.sel t).L C w r
            (JointComputeFactorChoice.unitCost par.q par.a) gc.1
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).invGoods
            (JointComputeFactorChoice.unitCost par.q par.a * gc.2)
            par.q par.a ∧
          C = EndogenousDateConsistency.computeQty par (eq.eq.state t)
            (eq.eq.sel t).L ∧
          DynamicOperatorMarketClearing.ClearsAt
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).cost
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).cap
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).req
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).inputs
            (JointComputeFactorChoice.unitCost par.q par.a * gc.2)
            (JointComputeFactorChoice.unitCost par.q par.a) gc.2 x ∧
          FirmComputeInvestmentFunding.Funding
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).savings
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).retained
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).invGoods
            ((EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).funds - alloc)) ∧
        0 < EndogenousDateConsistency.outputAt par (eq.eq.state t)
            (eq.eq.sel t) ∧
        (eq.eq.sel t).alloc
          = FundingPortfolioAndGoodsClosure.allocRequired par.θ
              (EndogenousDateConsistency.outputAt par (eq.eq.state t)
                (eq.eq.sel t))
              (EndogenousDateConsistency.expenditureAt par
                (eq.eq.state t) (eq.eq.sel t))
              (GoodsComputeResourceConstraint.resourceCostOf par.q par.a
                (EndogenousDateConsistency.computeQty par
                  (eq.eq.state t) (eq.eq.sel t).L)) ∧
        (∑ j, (eq.eq.sel t).x j)
          = EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L ∧
        (eq.eq.sel t).x
          ∈ OperatorBestResponseCorrespondence.supplyBR par.q
              (fun _ => par.a)
              (OperatorSupplyAttainability.capOf
                (eq.eq.state t).toDynamicState)
              (JointComputeFactorChoice.unitCost par.q par.a) ∧
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates (P := P)
            par menu b ∧
        EndogenousDateConsistency.DerivedRegime (P := P) par b
          (state t) (sel t) ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (state t) (sel t))
          (state t).toDynamicState ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (state t) (sel t))
          (state t).toDynamicState
          (JointComputeFactorChoice.unitCost par.q par.a) ∧
        EndogenousFiniteHorizonExistence.Step' (P := P) par (sel t)
          (state t) (state (t + 1)) := by
  obtain ⟨hfin, hinf⟩ :=
    DeterministicEndogenousEquilibrium.deterministic_exists (P := P) par V
      menu b
      (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
        par menu b)
      (WholeDomainSuccessorClosure.kernel_good (P := P) par menu b)
      s0 hs0 hbK hbKc
  refine ⟨WholeDomainSuccessorClosure.kernel_good (P := P) par menu b,
    fun S hS =>
      WholeDomainSuccessorClosure.kernel_maximal (P := P) par menu b S hS,
    WholeDomainSuccessorClosure.kernel_labour_pos (P := P) par menu b
      s0 hs0,
    WholeDomainSuccessorClosure.kernel_floors (P := P) par menu b s0 hs0,
    fun T => ?_, hinf⟩
  obtain ⟨eq, hstate0, -⟩ := hfin T
  refine ⟨eq, hstate0, fun t ht => ?_⟩
  obtain ⟨hbr, hsettle, hfund, hprice, hspend, hYpos, hsimplex, hLagg,
    hLfix, hallocReq, hsumx, hsupply, hclear, hdom, hregime, hsuccK,
    hsuccKc, hsuccX⟩ :=
    DeterministicEndogenousEquilibrium.same_tuple_legs (P := P) par V menu
      b T eq hbK hbKc t ht
  exact ⟨hsettle, hfund, hprice, hspend, hsimplex, hLagg, hLfix,
    hclear, hdom, hregime, hsuccK, hsuccKc, hsuccX, hbr, hYpos,
    hallocReq, hsumx, hsupply⟩

/-- Non-vacuity witness for `bridge_headline_same_tuple_PARTIAL`:
applied at the Stage 1256 `equilibrium_witness` economy, with kernel
membership from Stage 1324 `kernel_maximal`, it exports a horizon-one
deterministic tuple starting at the unit-stock state whose date-zero
settlement cash equals investment cash, at unit-cost price, with
simplex ownership. -/
theorem witness_same_tuple_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (_V : DynamicComputeEquilibriumState.ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1))
      (eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
        (P := Unit) par menu b 1),
      0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit) par menu b ∧
      s0.K = 1 ∧ s0.Kc = 1 ∧
      eq.eq.state 0 = s0 ∧
      DeterministicEndogenousEquilibrium.settlementCash par
          (eq.eq.state 0) (eq.eq.sel 0)
        = DeterministicEndogenousEquilibrium.investmentCash par
            (eq.eq.state 0) (eq.eq.sel 0) ∧
      eq.eq.price 0 = JointComputeFactorChoice.unitCost par.q par.a ∧
      VotedOwnership.Simplex (eq.eq.state 0).x := by
  obtain ⟨par, V, menu, b, Good, s0, -, hGood, hs0Good, hbK, hbKc,
    -, -, -, -, -, -, -, hK, hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  have hs0 : s0 ∈
      WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
        par menu b :=
    WholeDomainSuccessorClosure.kernel_maximal par menu b Good hGood
      hs0Good
  obtain ⟨-, -, -, -, hfin, -⟩ :=
    bridge_headline_same_tuple_PARTIAL par V menu b s0 hs0 hbK hbKc
  obtain ⟨eq, hstate0, hlegs⟩ := hfin 1
  obtain ⟨hsettle, -, hprice, -, hsimplex, -⟩ := hlegs 0 (by norm_num)
  exact ⟨par, V, menu, b, s0, eq, hbK, hbKc, hs0, hK, hKc, hstate0,
    hsettle, hprice, hsimplex⟩

/-- NEGATIVE (same model): the zero-hours state is domain-feasible
but outside the kernel, the whole domain is not a good set, the kernel
is a proper subset of the domain, and whole-domain successor closure
fails (Stage 1324 `feasible_not_viable_kernel`). Viability does not
follow from feasibility; kernel selection is load-bearing, and `hs0`
in `bridge_headline` cannot be weakened to domain membership. -/
theorem feasible_not_viable_NEGATIVE :
    WholeDomainSuccessorClosure.zeroHoursState ∈
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      WholeDomainSuccessorClosure.zeroHoursState ∉
        WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      ¬ EndogenousFiniteHorizonExistence.GoodStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds
          (InvariantDomainAndTruncation.InvariantStates (P := Unit)
            EndogenousFiniteHorizonExistence.stationaryParams
            EndogenousDateConsistency.witnessMenu
            EndogenousDateConsistency.witnessBounds) ∧
      WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ⊂
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      ¬ WholeDomainSuccessorClosure.WholeDomainClosureClauses
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds := by
  obtain ⟨hdom, -, hnot, hnotgood, hproper, hclauses⟩ :=
    WholeDomainSuccessorClosure.feasible_not_viable_kernel
  exact ⟨hdom, hnot, hnotgood, hproper, hclauses⟩

/-- Non-vacuity witness: `bridge_headline` applied at the Stage 1256
`equilibrium_witness` economy. Validity, bounds with `0 < b.Kmin` and
`0 ≤ b.Kcmin`, and the unit-stock initial state come from that
witness; kernel membership comes from Stage 1324 `kernel_maximal`
applied to its good set. The full headline conclusion, successor,
labour and floors legs included, is exported at that concrete
economy. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (_V : DynamicComputeEquilibriumState.ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit) par menu b ∧
      s0.K = 1 ∧ s0.Kc = 1 ∧
      WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          par menu b ⊆
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          par menu b ∧
      EndogenousFiniteHorizonExistence.GoodStates (P := Unit) par menu b
          (WholeDomainSuccessorClosure.SuccessorViabilityKernel
            (P := Unit) par menu b) ∧
      (∀ S : Set (ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
            (Fin 1)),
        EndogenousFiniteHorizonExistence.GoodStates (P := Unit) par menu b
            S →
        S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel
            (P := Unit) par menu b) ∧
      (∃ (sel : EndogenousDateConsistency.DerivedSelection (Fin 1))
          (s1 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
            (Fin 1)),
        EndogenousDateConsistency.DerivedRegime (P := Unit) par b
            s0 sel ∧
        EndogenousFiniteHorizonExistence.Step' (P := Unit) par sel
            s0 s1 ∧
        s1 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
            (P := Unit) par menu b) ∧
      0 < InvariantDomainAndTruncation.labourOf par s0 ∧
      b.Kcmin ≤ s0.Kc ∧
      b.cashMin ≤ s0.stocks.cash ∧
      b.reserveMin ≤ s0.stocks.reserve ∧
      s0.stocks.reserve ≤ s0.stocks.cash ∧
      0 ≤ s0.stocks.escrow ∧
      (∀ T : ℕ, ∃ eq :
          EndogenousFiniteHorizonExistence.EndogenousEquilibrium
            (P := Unit) par menu b T,
        eq.state 0 = s0) ∧
      ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
            (Fin 1))
        (sel : ℕ → EndogenousDateConsistency.DerivedSelection (Fin 1)),
        state 0 = s0 ∧
        ∀ t : ℕ,
          state t ∈ InvariantDomainAndTruncation.InvariantStates
              (P := Unit) par menu b ∧
          EndogenousDateConsistency.DerivedRegime (P := Unit) par b
            (state t) (sel t) ∧
          FiniteHorizonComputeEquilibriumExistence.DateConsistency par
            (InvariantDomainAndTruncation.truncationOf par b)
            (EndogenousDateConsistency.ctxOf par (state t) (sel t))
            (state t).toDynamicState ∧
          ComputeMarketClearingMap.ClearingSelection par
            (InvariantDomainAndTruncation.truncationOf par b)
            (EndogenousDateConsistency.ctxOf par (state t) (sel t))
            (state t).toDynamicState
            (JointComputeFactorChoice.unitCost par.q par.a) ∧
          EndogenousFiniteHorizonExistence.Step' (P := Unit) par (sel t)
            (state t) (state (t + 1)) := by
  obtain ⟨par, V, menu, b, Good, s0, -, hGood, hs0Good, hbK, hbKc,
    -, -, -, -, -, -, -, hK, hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  have hs0 : s0 ∈
      WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
        par menu b :=
    WholeDomainSuccessorClosure.kernel_maximal par menu b Good hGood
      hs0Good
  obtain ⟨hsubset, hgood, hmax, -, hsuccessor, hlabour, hKcmin,
    hcashMin, hreserveMin, hreserve_le_cash, hescrow, hfin, hinf⟩ :=
    bridge_headline par V menu b s0 hs0 hbK hbKc
  exact ⟨par, V, menu, b, s0, hbK, hbKc, hs0, hK, hKc, hsubset,
    hgood, hmax, hsuccessor, hlabour, hKcmin, hcashMin, hreserveMin,
    hreserve_le_cash, hescrow, hfin, hinf⟩

#print axioms FullFormulaCapstone.bridge_headline
#print axioms FullFormulaCapstone.bridge_headline_same_tuple_PARTIAL
#print axioms FullFormulaCapstone.witness_same_tuple_concrete
#print axioms FullFormulaCapstone.feasible_not_viable_NEGATIVE
#print axioms FullFormulaCapstone.witness_concrete

end

end FullFormulaCapstone
