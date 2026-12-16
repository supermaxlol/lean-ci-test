/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalEconomicState
import EndogenousFiniteHorizonExistence
import OwnershipShareMap
import NoBorrowingComputeEquilibrium
import HouseholdBestResponseCorrespondence
import EndogenousIncomeExpenditureSaving

/-!
# Household optimality binding (Stage 1318)

Milestone 1 of the closure programme, second stage. The base
already has the household pieces as separate results at separate
tuples: Stage 1240 household, portfolio and saving best-response
correspondences; Stage 1248 hours optimal at the labour fixed
point on dividend income; Stage 1249 income, expenditure and
no-borrowing saving derived at that labour; Stage 1183 KKT
conditions for no-borrowing plans; Stage 1255 the derived context
`ctxOf` and regime at one date; Stage 1256 the equilibrium path
tuple `EndogenousEquilibrium` whose dates carry that regime;
Stage 1257 the share successor at weights derived from patience.
What no landed stage states is that these are optimality
conditions of one household plan read off the actual equilibrium
path tuple — the same state, the same selection, the same
labour, compute quantity, distribution, returns and funds at
every leg — nor what exactly pins the saving weights `par.κ`
that Stage 1237 `StepWith` consumes.

This stage states that binding. `Binding par s sel` is the
per-date package: intratemporal labour optimality and chosen
hours aggregating to the selection labour, stored hours
aggregating to the same labour, the consumption bundle the
unique Stage 1240 best response at the unit-cost price and the
derived expenditure, per-type income and saving at the Stage
1249 rate, the Stage 1183 no-borrowing KKT conditions at that
saving (non-negative saving, non-negative Euler wedge,
complementary slackness, saving zero in the constrained region,
Euler equality outside it), the selection allocation in the
Stage 1240 portfolio best response at the derived returns and
funds, the `ctxOf` fields identified with the derived
quantities, and the spending equation. `binding_of_regime`
proves the package at any date in the Stage 1254 domain
satisfying the Stage 1255 regime, citing Stages 1248, 1249,
1240 and 1183 at the tuple's own quantities; nothing is
restated. `equilibrium_household_binding` reads it off the
Stage 1256 equilibrium tuple at every date before the horizon,
with the price and the successor-share equation of the same
tuple. `canonical_lift_binding` transports the reading to a
Stage 1317 canonical state projecting to the date's endogenous
state.

**Pinning `κ`.** `kappa_pinned`: under the named identification
`par.κ = OwnershipShareMap.weightsOf par` (Stage 1257) and vote
agreement, the successor shares of the equilibrium tuple are
Stage 1257 `shareSuccessor` at patience weights, the Stage 1240
saving best response at log curvature is the singleton patience
of each type, and `par.κ = par.βi`. The identification is a
hypothesis, not a theorem: the NEGATIVE below shows the
successor shares cannot identify it beyond scale.

**Results.**

* `Binding`: the per-date household optimality package at one
  state and selection, each field on its own line.
* `binding_of_regime`: the package holds on the Stage 1254
  domain under the Stage 1255 regime. Labour is Stage 1248
  `hours_optimal` at the regime fixed point; income, saving
  rate and the constrained/unconstrained dichotomy are Stage
  1249 `savings_nonneg_identity`; the wedge and complementary
  slackness are assembled from that dichotomy in Stage 1183
  form; demand is the Stage 1240 singleton at unit cost;
  portfolio membership is the regime clause itself, identified
  with the context funds.
* `equilibrium_household_binding`: at every date `t < T` of a
  Stage 1256 equilibrium, the binding package at
  `(eq.state t, eq.sel t)`, price at unit cost, successor
  shares by `stepK` at `par.κ`, and stored hours at `t + 1`
  aggregating to `eq.sel (t + 1)` labour when `t + 1 < T`.
* `kappa_pinned`: as above.
* `canonical_lift_binding`: a Stage 1317 canonical state over
  the date's endogenous state has the same capital, ownership
  and chosen hours, and carries the same binding package.
* `binding_witness`: non-vacuity at the Stage 1256 stationary
  witness — labour `1 / 4`, compute quantity `1`, output `4`,
  unit stocks, positive expenditure, binding package satisfied.

**NEGATIVE.**

* `kappa_not_identified_on_path`: on the equilibrium tuple,
  positive weights different from patience, and every rescaling
  of patience, give the same saving step at the tuple's shares
  (Stage 1249 `saving_weights_not_identified`). `par.κ` is
  pinned by household choices only up to positive scale; the
  identification `par.κ = par.βi` in `kappa_pinned` is a named
  modelling choice, not recovered from the successor.
* `equal_patience_saveStep` (with `saveStep_const_weights`):
  at equal patience the saving step is the identity on simplex
  shares — pinned only up to the initial split, which the
  saving step then preserves exactly.
* `portfolio_unpinned_on_path`: when the derived goods and
  compute returns equalise and funds are positive, the
  portfolio best response at the tuple's funds contains
  distinct splits (Stage 1240); the selection allocation is
  optimal but not identified by returns.
* `euler_equality_false_constrained_on_path`: at a type with
  positive derived income and `par.βi i * Rg < 1`, desired
  saving is negative and no feasible no-borrowing plan
  satisfies Euler equality (Stage 1183
  `unconstrained_euler_false` at the derived income). The KKT
  inequality in `Binding` cannot be strengthened to equality.

**Built on.** Stage 1317 (`State`, `projectEndogenous`,
`projectDynamic`, `capital`, `ownership`), Stage 1256
(`EndogenousEquilibrium`, `Step'`, `equilibrium_witness`),
Stage 1255 (`DerivedSelection`, `DerivedRegime`, `computeQty`,
`goodsReturn`, `computeReturnOf`, `outputAt`, `expenditureAt`,
`savingsAt`, `ctxOf`), Stage 1257 (`weightsOf`, `shareSuccessor`,
`weights_derived_log`, `regression_stepWith`), Stage 1249
(`incomeOf`, `savingOf`, `marginalSavingRate`,
`savings_nonneg_identity`, `saving_weights_not_identified`),
Stage 1248 (`hoursOf`, `dividendIncome`, `labourMap`,
`hours_optimal`), Stage 1240 (`householdDemandBR`, `portfolioBR`,
`savingBR`, `householdDemandBR_singleton_continuous`,
`portfolio_split_unpinned_at_equal_returns`), Stage 1183
(`wedge`, `desiredSaving`, `unconstrained_euler_false`), and
through them the production, demand and share-step objects those
stages already carry. Every cited result is the original
theorem at the tuple's quantities.

**Status: PARTIAL.** The binding package is proved at regime
dates of the equilibrium tuple and `κ` is pinned up to the
named identification and scale. What remains supplied: the
Stage 1255 regime itself at each date (labour consistency,
spending equation, allocation optimality and the rest are
regime hypotheses, discharged along a path only through the
Stage 1256 good-set closure, whose whole-domain form is open);
the identification `par.κ = weightsOf par` and vote agreement
in `kappa_pinned`; stationary expected income in the saving
concept (Stage 1249: resources and expected future income both
current income), so the KKT leg is a two-date condition at
derived income, not optimality of a full intertemporal plan
along the path; stored hours are bound only in aggregate —
pointwise equality of stored and chosen hours is not a regime
clause and is not claimed; the price is unit cost in the slack
regime (Stage 1255), not formed by household demand. Draft,
not yet compiled; CI is the first compiler. Manifest, lakefile
and axiom-log entries follow CI confirmation.

**Not claimed.** That every feasible state or every selection
satisfies the binding package; that household optimality
selects the equilibrium path, the distribution, or the
allocation at equal returns; CRRA demand uniqueness (Stage
1240 leaves it open; the demand leg is the log singleton);
intertemporal optimality beyond the two-date KKT form; any
number about a real economy.
-/

noncomputable section

namespace HouseholdOptimalityBinding

open Finset
open DynamicComputeEquilibriumState
open EndogenousDateConsistency

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The household optimality package at one date's state and
selection: every leg read at the same labour `sel.L`, compute
quantity `computeQty par s sel.L`, distribution `sel.D`, goods
return `goodsReturn par s sel.L` and funds `savingsAt par s sel
+ sel.retained`. Labour optimality is Stage 1248 `Intra` at the
joined wage on dividend income; demand is the Stage 1240
interior best response at unit cost and derived expenditure;
saving is Stage 1249 no-borrowing saving with Stage 1183 KKT
conditions at consumption `income - saving` today and
`Rg * saving + income` tomorrow (stationary expected income);
the allocation is in the Stage 1240 portfolio best response.
Each field carries its own type on its own line. -/
structure Binding (par : ComputeEquilibriumParams I κ J)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : DerivedSelection J) : Prop where
  labour_intra : ∀ i : I, HouseholdPlan.Intra
    (ComputeAugmentedProduction.wageC par.A par.α par.γ s.K sel.L
      (computeQty par s sel.L))
    (par.φ i)
    (EndogenousLabourAndHours.dividendIncome par s.toDynamicState
        sel.L (computeQty par s sel.L) i
      + ComputeAugmentedProduction.wageC par.A par.α par.γ s.K
          sel.L (computeQty par s sel.L)
        * EndogenousLabourAndHours.hoursOf par s.toDynamicState
            sel.L (computeQty par s sel.L) i)
    (EndogenousLabourAndHours.hoursOf par s.toDynamicState sel.L
      (computeQty par s sel.L) i)
  labour_chosen_agg :
    ∑ i, par.μ i * EndogenousLabourAndHours.hoursOf par
        s.toDynamicState sel.L (computeQty par s sel.L) i
      = sel.L
  labour_stored_agg : ∑ i, par.μ i * s.ℓ i = sel.L
  demand_bound :
    HouseholdBestResponseCorrespondence.householdDemandBR par.θ
        (JointComputeFactorChoice.unitCost par.q par.a)
        (expenditureAt par s sel)
      = {(HouseholdComputeDemand.goodsDemand par.θ
            (expenditureAt par s sel),
          HouseholdComputeDemand.computeDemand par.θ
            (JointComputeFactorChoice.unitCost par.q par.a)
            (expenditureAt par s sel))} ∧
    HouseholdComputeDemand.goodsDemand par.θ
        (expenditureAt par s sel)
      + JointComputeFactorChoice.unitCost par.q par.a
        * HouseholdComputeDemand.computeDemand par.θ
            (JointComputeFactorChoice.unitCost par.q par.a)
            (expenditureAt par s sel)
      = expenditureAt par s sel ∧
    JointComputeFactorChoice.unitCost par.q par.a
        * HouseholdComputeDemand.computeDemand par.θ
            (JointComputeFactorChoice.unitCost par.q par.a)
            (expenditureAt par s sel)
      = par.θ * expenditureAt par s sel
  income_saving : ∀ i : I,
    0 ≤ EndogenousIncomeExpenditureSaving.incomeOf par
        s.toDynamicState sel.L (computeQty par s sel.L) sel.D i ∧
    EndogenousIncomeExpenditureSaving.savingOf par
        s.toDynamicState sel.L (computeQty par s sel.L) sel.D
        (goodsReturn par s sel.L) i
      = EndogenousIncomeExpenditureSaving.marginalSavingRate
          (par.βi i) (goodsReturn par s sel.L)
        * EndogenousIncomeExpenditureSaving.incomeOf par
            s.toDynamicState sel.L (computeQty par s sel.L) sel.D i
  saving_kkt : ∀ i : I,
    0 ≤ EndogenousIncomeExpenditureSaving.savingOf par
        s.toDynamicState sel.L (computeQty par s sel.L) sel.D
        (goodsReturn par s sel.L) i ∧
    0 ≤ NoBorrowingComputeEquilibrium.wedge (par.βi i)
        (goodsReturn par s sel.L)
        (EndogenousIncomeExpenditureSaving.incomeOf par
            s.toDynamicState sel.L (computeQty par s sel.L) sel.D i
          - EndogenousIncomeExpenditureSaving.savingOf par
              s.toDynamicState sel.L (computeQty par s sel.L) sel.D
              (goodsReturn par s sel.L) i)
        (goodsReturn par s sel.L
            * EndogenousIncomeExpenditureSaving.savingOf par
                s.toDynamicState sel.L (computeQty par s sel.L)
                sel.D (goodsReturn par s sel.L) i
          + EndogenousIncomeExpenditureSaving.incomeOf par
              s.toDynamicState sel.L (computeQty par s sel.L)
              sel.D i) ∧
    EndogenousIncomeExpenditureSaving.savingOf par
        s.toDynamicState sel.L (computeQty par s sel.L) sel.D
        (goodsReturn par s sel.L) i
      * NoBorrowingComputeEquilibrium.wedge (par.βi i)
          (goodsReturn par s sel.L)
          (EndogenousIncomeExpenditureSaving.incomeOf par
              s.toDynamicState sel.L (computeQty par s sel.L)
              sel.D i
            - EndogenousIncomeExpenditureSaving.savingOf par
                s.toDynamicState sel.L (computeQty par s sel.L)
                sel.D (goodsReturn par s sel.L) i)
          (goodsReturn par s sel.L
              * EndogenousIncomeExpenditureSaving.savingOf par
                  s.toDynamicState sel.L (computeQty par s sel.L)
                  sel.D (goodsReturn par s sel.L) i
            + EndogenousIncomeExpenditureSaving.incomeOf par
                s.toDynamicState sel.L (computeQty par s sel.L)
                sel.D i)
      = 0 ∧
    (par.βi i * goodsReturn par s sel.L ≤ 1 →
      EndogenousIncomeExpenditureSaving.savingOf par
          s.toDynamicState sel.L (computeQty par s sel.L) sel.D
          (goodsReturn par s sel.L) i = 0) ∧
    (1 < par.βi i * goodsReturn par s sel.L →
      goodsReturn par s sel.L
          * EndogenousIncomeExpenditureSaving.savingOf par
              s.toDynamicState sel.L (computeQty par s sel.L)
              sel.D (goodsReturn par s sel.L) i
        + EndogenousIncomeExpenditureSaving.incomeOf par
            s.toDynamicState sel.L (computeQty par s sel.L) sel.D i
      = par.βi i * goodsReturn par s sel.L
        * (EndogenousIncomeExpenditureSaving.incomeOf par
              s.toDynamicState sel.L (computeQty par s sel.L)
              sel.D i
          - EndogenousIncomeExpenditureSaving.savingOf par
              s.toDynamicState sel.L (computeQty par s sel.L)
              sel.D (goodsReturn par s sel.L) i))
  portfolio_mem : sel.alloc
    ∈ HouseholdBestResponseCorrespondence.portfolioBR
        (goodsReturn par s sel.L) (computeReturnOf par)
        (FundingPortfolioAndGoodsClosure.fundsOf
          (savingsAt par s sel) sel.retained)
  context_fields :
    (ctxOf par s sel).labour = sel.L ∧
    (ctxOf par s sel).expenditure = expenditureAt par s sel ∧
    (ctxOf par s sel).savings = savingsAt par s sel ∧
    (ctxOf par s sel).funds = savingsAt par s sel + sel.retained ∧
    (ctxOf par s sel).Rg = goodsReturn par s sel.L ∧
    (ctxOf par s sel).Rc = computeReturnOf par ∧
    (ctxOf par s sel).invGoods = sel.alloc
  spending :
    par.θ * expenditureAt par s sel
        = par.γ * outputAt par s sel ∧
      0 < expenditureAt par s sel ∧
      0 < outputAt par s sel
  aggregate_saving_nonneg : 0 ≤ savingsAt par s sel

#print axioms HouseholdOptimalityBinding.Binding

omit [Nonempty I] [DecidableEq J] in
/-- **The binding package at a regime date.** On the Stage 1254
invariant domain, at a selection satisfying the Stage 1255
regime, labour, consumption demand, saving with no-borrowing
KKT conditions, and the portfolio allocation are simultaneously
optimal at the quantities the tuple itself determines. The
wedge leg is assembled from Stage 1249's constrained /
unconstrained dichotomy: in the constrained region saving is
zero and the wedge at hand-to-mouth consumption is
`(1 - βi * Rg) / income ≥ 0`; outside it Euler equality makes
the wedge zero; complementary slackness holds in both. At zero
income saving and wedge are both zero. -/
theorem binding_of_regime (par : ComputeEquilibriumParams I κ J)
    (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : DerivedSelection J)
    (hs : s ∈ InvariantDomainAndTruncation.InvariantStates
      par menu b)
    (hbK : 0 < b.Kmin) (_hbKc : 0 ≤ b.Kcmin)
    (hr : DerivedRegime par b s sel) :
    Binding par s sel := by
  obtain ⟨hKmin, -, hKcmin, -, -, hsimplex, -, -, -, -, -, -, -,
    -⟩ := hs
  have hK : 0 < s.K := lt_of_lt_of_le hbK hKmin
  have hC : 0 < computeQty par s sel.L :=
    FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ s.K sel.L
      (JointComputeFactorChoice.unitCost par.q par.a) V.toValid.hA
      hK hr.hLpos V.hγ hr.hucost
  have hY : 0 < outputAt par s sel :=
    ComputeAugmentedProduction.output_pos par.A par.α par.γ s.K
      sel.L (computeQty par s sel.L) V.toValid.hA hK hr.hLpos hC
  have hRg : 0 < goodsReturn par s sel.L :=
    PartialDepreciationHouseholdSaving.grossReturn_pos
      V.toValid.hα V.hγ V.hαγ V.toValid.hA V.toValid.hδ1.le hK
      hr.hLpos hC
  have hhours := EndogenousLabourAndHours.hours_optimal par
    s.toDynamicState (computeQty par s sel.L) sel.L V hr.hμ
    hsimplex hK hC hr.hLpos hr.hfix
  have hident :=
    EndogenousIncomeExpenditureSaving.savings_nonneg_identity par
      s.toDynamicState sel.L (computeQty par s sel.L)
      (goodsReturn par s sel.L) V hr.hμ hsimplex hK hC hr.hLpos
      hr.hfix hRg sel.D
  have hexpPos : 0 < expenditureAt par s sel := by
    rw [hr.hspend]
    exact div_pos (mul_pos V.hγ hY) hr.hθ0
  have hspendθ : par.θ * expenditureAt par s sel
      = par.γ * outputAt par s sel := by
    rw [hr.hspend, mul_comm par.θ _,
      div_mul_cancel₀ _ hr.hθ0.ne']
  have hdemand :=
    (HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0}
      (θ := par.θ)
      (pmin := JointComputeFactorChoice.unitCost par.q par.a)
      (pmax := JointComputeFactorChoice.unitCost par.q par.a)
      hr.hθ0 hr.hθ1 hr.hucost).1
      (JointComputeFactorChoice.unitCost par.q par.a)
      (expenditureAt par s sel) ⟨le_refl _, le_refl _⟩ hexpPos
  refine ⟨hhours.1, hhours.2, hr.hLeq.symm, hdemand,
    fun i => hident.1 i hr.hD, fun i => ?_, hr.hallocBR,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hspendθ, hexpPos, hY⟩, hident.2.1⟩
  obtain ⟨hinc, hsavEq⟩ := hident.1 i hr.hD
  obtain ⟨hrate0, hrate1⟩ := hident.2.2.2.1 i
  have hsav0 : par.βi i * goodsReturn par s sel.L ≤ 1 →
      EndogenousIncomeExpenditureSaving.savingOf par
          s.toDynamicState sel.L (computeQty par s sel.L) sel.D
          (goodsReturn par s sel.L) i = 0 := by
    intro hle
    rcases hinc.eq_or_lt with hzero | hpos
    · rw [hsavEq, ← hzero, mul_zero]
    · exact (hident.2.2.2.2.1 i hpos hle).1
  have heuler : 1 < par.βi i * goodsReturn par s sel.L →
      goodsReturn par s sel.L
          * EndogenousIncomeExpenditureSaving.savingOf par
              s.toDynamicState sel.L (computeQty par s sel.L)
              sel.D (goodsReturn par s sel.L) i
        + EndogenousIncomeExpenditureSaving.incomeOf par
            s.toDynamicState sel.L (computeQty par s sel.L) sel.D i
      = par.βi i * goodsReturn par s sel.L
        * (EndogenousIncomeExpenditureSaving.incomeOf par
              s.toDynamicState sel.L (computeQty par s sel.L)
              sel.D i
          - EndogenousIncomeExpenditureSaving.savingOf par
              s.toDynamicState sel.L (computeQty par s sel.L)
              sel.D (goodsReturn par s sel.L) i) :=
    fun hgt => hident.2.2.2.2.2 i hr.hD hgt
  have hsavNonneg : 0 ≤
      EndogenousIncomeExpenditureSaving.savingOf par
        s.toDynamicState sel.L (computeQty par s sel.L) sel.D
        (goodsReturn par s sel.L) i := by
    rw [hsavEq]
    exact mul_nonneg hrate0 hinc
  refine ⟨hsavNonneg, ?_, ?_, hsav0, heuler⟩
  · rcases le_or_gt (par.βi i * goodsReturn par s sel.L) 1
      with hle | hgt
    · rw [hsav0 hle]
      simp only [sub_zero, mul_zero, zero_add]
      rcases hinc.eq_or_lt with hzero | hpos
      · rw [← hzero]
        simp [NoBorrowingComputeEquilibrium.wedge]
      · unfold NoBorrowingComputeEquilibrium.wedge
        rw [← sub_div]
        exact div_nonneg (by linarith) hinc
    · have hwedge : NoBorrowingComputeEquilibrium.wedge
            (par.βi i) (goodsReturn par s sel.L)
            (EndogenousIncomeExpenditureSaving.incomeOf par
                s.toDynamicState sel.L (computeQty par s sel.L)
                sel.D i
              - EndogenousIncomeExpenditureSaving.savingOf par
                  s.toDynamicState sel.L (computeQty par s sel.L)
                  sel.D (goodsReturn par s sel.L) i)
            (goodsReturn par s sel.L
                * EndogenousIncomeExpenditureSaving.savingOf par
                    s.toDynamicState sel.L (computeQty par s sel.L)
                    sel.D (goodsReturn par s sel.L) i
              + EndogenousIncomeExpenditureSaving.incomeOf par
                  s.toDynamicState sel.L (computeQty par s sel.L)
                  sel.D i) = 0 := by
        rcases hinc.eq_or_lt with hzero | hpos
        · have hs0 :
              EndogenousIncomeExpenditureSaving.savingOf par
                  s.toDynamicState sel.L (computeQty par s sel.L)
                  sel.D (goodsReturn par s sel.L) i = 0 := by
            rw [hsavEq, ← hzero, mul_zero]
          rw [hs0, ← hzero]
          simp [NoBorrowingComputeEquilibrium.wedge]
        · have hc0 : 0 <
              EndogenousIncomeExpenditureSaving.incomeOf par
                  s.toDynamicState sel.L (computeQty par s sel.L)
                  sel.D i
                - EndogenousIncomeExpenditureSaving.savingOf par
                    s.toDynamicState sel.L (computeQty par s sel.L)
                    sel.D (goodsReturn par s sel.L) i := by
            have hlt :
                EndogenousIncomeExpenditureSaving.savingOf par
                    s.toDynamicState sel.L (computeQty par s sel.L)
                    sel.D (goodsReturn par s sel.L) i
                  < EndogenousIncomeExpenditureSaving.incomeOf
                      par s.toDynamicState sel.L
                      (computeQty par s sel.L) sel.D i := by
              rw [hsavEq]
              calc EndogenousIncomeExpenditureSaving.marginalSavingRate
                      (par.βi i)
                      (goodsReturn par s sel.L)
                    * EndogenousIncomeExpenditureSaving.incomeOf
                        par s.toDynamicState sel.L
                        (computeQty par s sel.L) sel.D i
                  < 1 * EndogenousIncomeExpenditureSaving.incomeOf
                      par s.toDynamicState sel.L
                      (computeQty par s sel.L) sel.D i :=
                    mul_lt_mul_of_pos_right hrate1 hpos
                _ = EndogenousIncomeExpenditureSaving.incomeOf
                      par s.toDynamicState sel.L
                      (computeQty par s sel.L) sel.D i :=
                    one_mul _
            linarith
          unfold NoBorrowingComputeEquilibrium.wedge
          rw [heuler hgt, sub_eq_zero]
          rw [div_eq_div_iff hc0.ne'
            (mul_ne_zero (mul_pos (V.hβi i) hRg).ne' hc0.ne')]
          ring
      rw [hwedge]
  · rcases le_or_gt (par.βi i * goodsReturn par s sel.L) 1
      with hle | hgt
    · rw [hsav0 hle, zero_mul]
    · have hwedge : NoBorrowingComputeEquilibrium.wedge
            (par.βi i) (goodsReturn par s sel.L)
            (EndogenousIncomeExpenditureSaving.incomeOf par
                s.toDynamicState sel.L (computeQty par s sel.L)
                sel.D i
              - EndogenousIncomeExpenditureSaving.savingOf par
                  s.toDynamicState sel.L (computeQty par s sel.L)
                  sel.D (goodsReturn par s sel.L) i)
            (goodsReturn par s sel.L
                * EndogenousIncomeExpenditureSaving.savingOf par
                    s.toDynamicState sel.L (computeQty par s sel.L)
                    sel.D (goodsReturn par s sel.L) i
              + EndogenousIncomeExpenditureSaving.incomeOf par
                  s.toDynamicState sel.L (computeQty par s sel.L)
                  sel.D i) = 0 := by
        rcases hinc.eq_or_lt with hzero | hpos
        · have hs0 :
              EndogenousIncomeExpenditureSaving.savingOf par
                  s.toDynamicState sel.L (computeQty par s sel.L)
                  sel.D (goodsReturn par s sel.L) i = 0 := by
            rw [hsavEq, ← hzero, mul_zero]
          rw [hs0, ← hzero]
          simp [NoBorrowingComputeEquilibrium.wedge]
        · have hc0 : 0 <
              EndogenousIncomeExpenditureSaving.incomeOf par
                  s.toDynamicState sel.L (computeQty par s sel.L)
                  sel.D i
                - EndogenousIncomeExpenditureSaving.savingOf par
                    s.toDynamicState sel.L (computeQty par s sel.L)
                    sel.D (goodsReturn par s sel.L) i := by
            have hlt :
                EndogenousIncomeExpenditureSaving.savingOf par
                    s.toDynamicState sel.L (computeQty par s sel.L)
                    sel.D (goodsReturn par s sel.L) i
                  < EndogenousIncomeExpenditureSaving.incomeOf
                      par s.toDynamicState sel.L
                      (computeQty par s sel.L) sel.D i := by
              rw [hsavEq]
              calc EndogenousIncomeExpenditureSaving.marginalSavingRate
                      (par.βi i)
                      (goodsReturn par s sel.L)
                    * EndogenousIncomeExpenditureSaving.incomeOf
                        par s.toDynamicState sel.L
                        (computeQty par s sel.L) sel.D i
                  < 1 * EndogenousIncomeExpenditureSaving.incomeOf
                      par s.toDynamicState sel.L
                      (computeQty par s sel.L) sel.D i :=
                    mul_lt_mul_of_pos_right hrate1 hpos
                _ = EndogenousIncomeExpenditureSaving.incomeOf
                      par s.toDynamicState sel.L
                      (computeQty par s sel.L) sel.D i :=
                    one_mul _
            linarith
          unfold NoBorrowingComputeEquilibrium.wedge
          rw [heuler hgt, sub_eq_zero]
          rw [div_eq_div_iff hc0.ne'
            (mul_ne_zero (mul_pos (V.hβi i) hRg).ne' hc0.ne')]
          ring
      rw [hwedge, mul_zero]

#print axioms HouseholdOptimalityBinding.binding_of_regime

omit [Nonempty I] [DecidableEq J] in
/-- **Binding on the equilibrium path tuple.** At every date
before the horizon of a Stage 1256 equilibrium, the household
package holds at that date's own state and selection — not at
a supplied context — the price is unit cost, successor shares
are the `stepK` step at `par.κ` from the same tuple, and, when
the next date is before the horizon, its stored hours
aggregate to its selection labour. -/
theorem equilibrium_household_binding
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := P) par menu b T)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) (t : ℕ) (ht : t < T) :
    Binding par (eq.state t) (eq.sel t) ∧
    eq.price t
      = JointComputeFactorChoice.unitCost par.q par.a ∧
    (eq.state (t + 1)).x
      = ConstrainedShares.stepK (eq.sel t).γi (eq.sel t).lamUsed
          par.κ (eq.state t).x ∧
    (t + 1 < T →
      ∑ i, par.μ i * (eq.state (t + 1)).ℓ i = (eq.sel (t + 1)).L) :=
  ⟨binding_of_regime par V menu b (eq.state t) (eq.sel t)
      (eq.inDomain t ht.le) hbK hbKc (eq.regime t ht),
    eq.price_eq t ht,
    (eq.steps t ht).1.2.2.2.1,
    fun ht1 => (eq.regime (t + 1) ht1).hLeq.symm⟩

#print axioms HouseholdOptimalityBinding.equilibrium_household_binding

omit [DecidableEq J] in
/-- **Pinning `κ` from household choices, under the named
identification.** If `par.κ = OwnershipShareMap.weightsOf par`
(Stage 1257) and the used rule agrees with the capped voted
rule at the tuple's constitution and shares, then the
equilibrium successor shares are Stage 1257 `shareSuccessor`
at patience weights, the Stage 1240 saving best response at
log curvature and the derived goods return is each type's
patience singleton, and `par.κ = par.βi`. The identification
and vote agreement are hypotheses; see
`kappa_not_identified_on_path` for what the successor alone
cannot pin. -/
theorem kappa_pinned (par : ComputeEquilibriumParams I κ J)
    (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := P) par menu b T)
    (hbK : 0 < b.Kmin) (t : ℕ) (ht : t < T)
    (hσ : par.σ = 1)
    (hκ : par.κ = OwnershipShareMap.weightsOf par)
    (hlam : (eq.sel t).lamUsed
      = GovernanceFeedbackAndAmendment.lamUsed
          (eq.state t).constitution (eq.state t).x) :
    OwnershipShareMap.weightsOf par = par.βi ∧
    (∀ i : I,
      HouseholdBestResponseCorrespondence.savingBR par.σ
          (par.βi i) (goodsReturn par (eq.state t) (eq.sel t).L)
        = {par.βi i}) ∧
    (eq.state (t + 1)).x
      = OwnershipShareMap.shareSuccessor par
          (eq.state t).constitution (eq.sel t).γi
          (eq.state t).x ∧
    par.κ = par.βi := by
  have hr := eq.regime t ht
  obtain ⟨hKmin, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
    eq.inDomain t ht.le
  have hK : 0 < (eq.state t).K := lt_of_lt_of_le hbK hKmin
  have hC : 0 < computeQty par (eq.state t) (eq.sel t).L :=
    FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ
      (eq.state t).K (eq.sel t).L
      (JointComputeFactorChoice.unitCost par.q par.a) V.toValid.hA
      hK hr.hLpos V.hγ hr.hucost
  have hRg : 0 < goodsReturn par (eq.state t) (eq.sel t).L :=
    PartialDepreciationHouseholdSaving.grossReturn_pos
      V.toValid.hα V.hγ V.hαγ V.toValid.hA V.toValid.hδ1.le hK
      hr.hLpos hC
  have hweights := (OwnershipShareMap.weights_derived_log par V
    hσ (goodsReturn par (eq.state t) (eq.sel t).L) hRg
    (fun _ => 1) (fun _ => one_pos) (eq.state t).constitution
    (eq.sel t).γi hr.hγi).1
  have hsucc := OwnershipShareMap.regression_stepWith
    (I := I) (κ := κ) (J := J) (P := P) par
    (eq.state t).constitution (eq.sel t).γi (eq.state t).x
    ⟨(eq.sel t).L, (eq.sel t).alloc,
      FundingPortfolioAndGoodsClosure.invCOf par.ph
        (FundingPortfolioAndGoodsClosure.fundsOf
          (savingsAt par (eq.state t) (eq.sel t))
          (eq.sel t).retained) (eq.sel t).alloc,
      (eq.sel t).γi, (eq.sel t).lamUsed⟩
    (eq.state t).toDynamicState (eq.state (t + 1)).toDynamicState
    hκ rfl hlam rfl (eq.steps t ht).1
  exact ⟨rfl, hweights, hsucc, hκ⟩

#print axioms HouseholdOptimalityBinding.kappa_pinned

omit [DecidableEq J] [Nonempty I] in
/-- **NEGATIVE: `κ` is not identified by the successor.**
Positive weights different from patience, and every rescaling
of patience, give the same saving step at the equilibrium
tuple's shares (Stage 1249). Household choices pin `par.κ`
only up to positive scale; `par.κ = par.βi` is the named
identification of `kappa_pinned`, not a consequence of the
path. -/
theorem kappa_not_identified_on_path [DecidableEq J]
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ)
    (eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
      (P := P) par menu b T)
    (t : ℕ) (ht : t < T) :
    (∃ w : I → ℝ, (∀ i, 0 < w i) ∧ w ≠ par.βi ∧
      ConstrainedShares.saveStep w (eq.state t).x
        = ConstrainedShares.saveStep par.βi (eq.state t).x) ∧
    ∀ c : ℝ, c ≠ 0 →
      ConstrainedShares.saveStep (fun i => c * par.βi i)
          (eq.state t).x
        = ConstrainedShares.saveStep par.βi (eq.state t).x := by
  obtain ⟨-, -, -, -, -, hsimplex, -, -, -, -, -, -, -, -⟩ :=
    eq.inDomain t ht.le
  have h := EndogenousIncomeExpenditureSaving.saving_weights_not_identified
    par (eq.state t).toDynamicState
    V hsimplex
  exact ⟨h.2.1, fun c hc => h.1 c par.βi hc⟩

#print axioms HouseholdOptimalityBinding.kappa_not_identified_on_path

omit [DecidableEq I] [Nonempty I] in
/-- Constant saving weights leave simplex shares unchanged:
the saving step at equal weights is the identity, so the
split it preserves is exactly the initial split. -/
theorem saveStep_const_weights (w x : I → ℝ) (c : ℝ)
    (hw : ∀ i, w i = c) (hc : c ≠ 0)
    (hx : VotedOwnership.Simplex x) :
    ConstrainedShares.saveStep w x = x := by
  funext i
  unfold ConstrainedShares.saveStep
  have hsum : ∑ j, w j * x j = c := by
    calc ∑ j, w j * x j = ∑ j, c * x j :=
          Finset.sum_congr rfl fun j _ => by rw [hw j]
      _ = c * ∑ j, x j := by rw [Finset.mul_sum]
      _ = c := by rw [hx.2, mul_one]
  rw [hsum, hw i, div_eq_iff hc]
  ring

#print axioms HouseholdOptimalityBinding.saveStep_const_weights

omit [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq I] [Nonempty I] in
/-- **NEGATIVE: equal patience pins nothing beyond the initial
split.** When every type has the same patience, the derived
saving weights give the identity saving step at any simplex
shares: successor shares before issuance equal current shares
whatever the split, so the split is carried, not selected. -/
theorem equal_patience_saveStep
    (par : ComputeEquilibriumParams I κ J) (c : ℝ)
    (hβ : ∀ i, par.βi i = c) (hc : c ≠ 0) (x : I → ℝ)
    (hx : VotedOwnership.Simplex x) :
    ConstrainedShares.saveStep (OwnershipShareMap.weightsOf par) x
      = x :=
  saveStep_const_weights (OwnershipShareMap.weightsOf par) x c
    hβ hc hx

#print axioms HouseholdOptimalityBinding.equal_patience_saveStep

omit [DecidableEq I] [DecidableEq J] [Nonempty I] in
/-- **NEGATIVE: the portfolio split is unpinned at equal
returns.** When the derived goods and compute returns
equalise and funds at the date are positive, distinct splits
of the tuple's funds are both portfolio-optimal (Stage 1240),
while the selection allocation is optimal by the binding
package: optimality holds, identification does not. -/
theorem portfolio_unpinned_on_path
    (par : ComputeEquilibriumParams I κ J)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : DerivedSelection J) (hbind : Binding par s sel)
    (heq : goodsReturn par s sel.L = computeReturnOf par)
    (hfunds : 0 < FundingPortfolioAndGoodsClosure.fundsOf
      (savingsAt par s sel) sel.retained) :
    ∃ x y : ℝ,
      x ∈ HouseholdBestResponseCorrespondence.portfolioBR
          (goodsReturn par s sel.L) (computeReturnOf par)
          (FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt par s sel) sel.retained) ∧
      y ∈ HouseholdBestResponseCorrespondence.portfolioBR
          (goodsReturn par s sel.L) (computeReturnOf par)
          (FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt par s sel) sel.retained) ∧
      x ≠ y ∧
      sel.alloc
        ∈ HouseholdBestResponseCorrespondence.portfolioBR
            (goodsReturn par s sel.L) (computeReturnOf par)
            (FundingPortfolioAndGoodsClosure.fundsOf
              (savingsAt par s sel) sel.retained) := by
  have h := (HouseholdBestResponseCorrespondence.portfolio_split_unpinned_at_equal_returns
    (R := goodsReturn par s sel.L)
    (F := FundingPortfolioAndGoodsClosure.fundsOf
      (savingsAt par s sel) sel.retained) hfunds.le).2.2 hfunds
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  refine ⟨x, y, ?_, ?_, hxy, hbind.portfolio_mem⟩
  · rw [← heq]
    exact hx
  · rw [← heq]
    exact hy

#print axioms HouseholdOptimalityBinding.portfolio_unpinned_on_path

omit [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **NEGATIVE: Euler equality is false at a constrained type
on the path.** At a type with positive derived income and
`par.βi i * Rg < 1`, desired saving at that income is
negative and no feasible no-borrowing plan satisfies Euler
equality (Stage 1183 at the derived income). The KKT
inequality in `Binding` is the correct condition there. -/
theorem euler_equality_false_constrained_on_path
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : DerivedSelection J) (i : I)
    (hRg : 0 < goodsReturn par s sel.L)
    (hinc : 0 < EndogenousIncomeExpenditureSaving.incomeOf par
      s.toDynamicState sel.L (computeQty par s sel.L) sel.D i)
    (hbind : par.βi i * goodsReturn par s sel.L < 1) :
    NoBorrowingComputeEquilibrium.desiredSaving (par.βi i)
        (goodsReturn par s sel.L)
        (EndogenousIncomeExpenditureSaving.incomeOf par
          s.toDynamicState sel.L (computeQty par s sel.L) sel.D i)
        (EndogenousIncomeExpenditureSaving.incomeOf par
          s.toDynamicState sel.L (computeQty par s sel.L) sel.D i)
      < 0 ∧
    ¬ ∃ c₀ c₁ a : ℝ,
      c₀ + a = EndogenousIncomeExpenditureSaving.incomeOf par
          s.toDynamicState sel.L (computeQty par s sel.L) sel.D i ∧
      c₁ = goodsReturn par s sel.L * a
        + EndogenousIncomeExpenditureSaving.incomeOf par
            s.toDynamicState sel.L (computeQty par s sel.L)
            sel.D i ∧
      0 ≤ a ∧
      c₁ = par.βi i * goodsReturn par s sel.L * c₀ := by
  have hgen : ∀ c₀ c₁ a : ℝ,
      NoBorrowingComputeEquilibrium.desiredSaving (par.βi i)
          (goodsReturn par s sel.L)
          (EndogenousIncomeExpenditureSaving.incomeOf par
            s.toDynamicState sel.L (computeQty par s sel.L)
            sel.D i)
          (EndogenousIncomeExpenditureSaving.incomeOf par
            s.toDynamicState sel.L (computeQty par s sel.L)
            sel.D i) < 0 ∧
        ¬ (c₀ + a
            = EndogenousIncomeExpenditureSaving.incomeOf par
                s.toDynamicState sel.L (computeQty par s sel.L)
                sel.D i ∧
          c₁ = goodsReturn par s sel.L * a
            + EndogenousIncomeExpenditureSaving.incomeOf par
                s.toDynamicState sel.L (computeQty par s sel.L)
                sel.D i ∧
          0 ≤ a ∧
          c₁ = par.βi i * goodsReturn par s sel.L * c₀) := by
    intro c₀ c₁ a
    have h := NoBorrowingComputeEquilibrium.unconstrained_euler_false
      (par.βi i)
      (goodsReturn par s sel.L)
      (EndogenousIncomeExpenditureSaving.incomeOf par
        s.toDynamicState sel.L (computeQty par s sel.L) sel.D i)
      (EndogenousIncomeExpenditureSaving.incomeOf par
        s.toDynamicState sel.L (computeQty par s sel.L) sel.D i)
      c₀ c₁ a (V.hβi i) hRg hinc hinc
      (mul_lt_of_lt_one_left hinc hbind)
    exact ⟨h.1, fun hplan => h.2.2
      ⟨hplan.1, hplan.2.1, hplan.2.2.1,
        by rw [hplan.2.2.2]⟩⟩
  exact ⟨(hgen 0 0 0).1,
    fun ⟨c₀, c₁, a, hplan⟩ => (hgen c₀ c₁ a).2 hplan⟩

#print axioms HouseholdOptimalityBinding.euler_equality_false_constrained_on_path

omit [DecidableEq I] [DecidableEq J] [Nonempty I] in
/-- **Binding read on the canonical state.** A Stage 1317
canonical state projecting to the date's endogenous state has
the same capital and ownership, the same chosen hours at the
date's labour and compute quantity, and carries the same
binding package: household optimality is a property of the
shared state through its projection, with register, claims and
date as the extra data Stage 1317 identified. -/
theorem canonical_lift_binding
    (par : ComputeEquilibriumParams I κ J)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : DerivedSelection J)
    (scan : CanonicalEconomicState.State I P J)
    (hproj : CanonicalEconomicState.projectEndogenous scan = s)
    (hbind : Binding par s sel) :
    CanonicalEconomicState.capital scan = s.K ∧
    CanonicalEconomicState.ownership scan = s.x ∧
    (∀ i : I,
      EndogenousLabourAndHours.hoursOf par
          (CanonicalEconomicState.projectDynamic scan) sel.L
          (computeQty par s sel.L) i
        = EndogenousLabourAndHours.hoursOf par s.toDynamicState
            sel.L (computeQty par s sel.L) i) ∧
    Binding par s sel := by
  have hd : CanonicalEconomicState.projectDynamic scan
      = s.toDynamicState :=
    congrArg
      (fun e : ESCBookBudgetDynamics.EndogenousState I P J =>
        e.toDynamicState) hproj
  exact ⟨congrArg
      (fun e : ESCBookBudgetDynamics.EndogenousState I P J =>
        e.K) hproj,
    congrArg
      (fun e : ESCBookBudgetDynamics.EndogenousState I P J =>
        e.x) hproj,
    fun i => by rw [hd], hbind⟩

#print axioms HouseholdOptimalityBinding.canonical_lift_binding

/-- **Non-vacuity witness.** At the Stage 1256 stationary
witness economy the binding package holds with non-degenerate
values: labour `1 / 4`, compute quantity `1`, output `4`, unit
goods and compute stocks, positive expenditure. The package,
the regime and the domain are simultaneously inhabited away
from the boundaries. -/
theorem binding_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (_b : InvariantDomainAndTruncation.DomainBounds)
      (s : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1))
      (sel : DerivedSelection (Fin 1)),
      Binding par s sel ∧ sel.L = 1 / 4 ∧
      computeQty par s sel.L = 1 ∧ outputAt par s sel = 4 ∧
      s.K = 1 ∧ s.Kc = 1 ∧ 0 < expenditureAt par s sel := by
  obtain ⟨par, V, menu, b, -, s0, sel, -, -, hbK, hbKc, hdom,
    hregime, -, -, hL, hC, hY, hK, hKc⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  have hbind := binding_of_regime par V menu b s0 sel hdom hbK
    hbKc hregime
  exact ⟨par, menu, b, s0, sel, hbind, hL, hC, hY, hK, hKc,
    hbind.spending.2.1⟩

#print axioms HouseholdOptimalityBinding.binding_witness

end HouseholdOptimalityBinding

end
