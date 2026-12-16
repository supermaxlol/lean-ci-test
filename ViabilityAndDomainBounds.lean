/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeProjectViabilityPath
import ComputeSystemViability
import ComputeEquilibriumViability
import ViabilityForever
import DynamicComputeEquilibriumState
import ESCBookBudgetDynamics

/-!
# Viability and domain bounds (Stage 1323)

Milestone 2 of the closure programme (1322--1326). Stages 1156,
1204, 1246 and 1275 characterised viability cumulatively, but on
supplied paths and budgets: the capacity path, the budget and the
clearing predicate entered as separate objects, and no stage read
the bounds off the transition rules of one state. This stage does
that reading. A `CanonicalPath` is the named interface hypothesis
for a path of the Stage 1317 canonical state: the scalar readings
(goods stock, compute capacity, cash, reserve earmarking, escrow,
receivables), the dated budget and the clearing predicate, bound
by exactly the transition equations the landed rules imply --
Stage 1237 `StepWith` for the two stocks, Stage 1252 `stepStocks`
for the dated stocks, and the budget identification of Stage 1252
`budgetOf`. Stage 1317 itself is a draft and is not imported; the
register, claims and date fields of its state are not read here,
and `canonicalPath_of_steps` constructs the interface from landed
Stage 1237/1252 steps, so the interface is the projection of the
canonical transition onto the quantities viability bounds read,
nothing invented. Stage 1322's admissible domain is likewise not
imported: admissibility supplies floors, this stage derives what
the transitions force above and below them.

**Results.**

* `CanonicalPath`, `canonicalPath_of_steps`: the interface, and
  its construction from a landed endogenous-state path stepping
  by Stage 1237 `StepWith` and Stage 1252 `stepStocks` with the
  budget identified as Stage 1252 `budgetOf`. The budget cash and
  reserve paths then equal the dated-stock paths by Stage 1252
  `budgetOf_cash_reserve`, cited.
* `RateBounds`, `rateBounds_of_paramsValid`: the rate ranges the
  bounds use, extracted from Stage 1237 `ParamsValid`.
* `stock_path_bounds`, `flow_path_eq`: the two inductions every
  bound below is read from -- a depreciating stock with dated
  investment, and a stock moving by a dated flow.
* `step_bounds`: one transition, exact bounds. Positivity of both
  stocks, the depreciation lower bound and the investment upper
  bound at one date; and the exact one-step criteria: capacity
  stays at or above a floor iff investment covers the floor less
  the undepreciated stock, cash stays non-negative iff net flow
  covers opening cash, the reserve stays inside cash iff
  earmarking less draws less net flow fits the free cash, the
  reserve and escrow stay non-negative iff draws and outflows
  are covered. No bound is asserted without its exact hypothesis.
* `path_bounds`: positivity at every date, the geometric decay
  lower bounds `(1 - δ) ^ t * K 0` and
  `(1 - outflowRate par) ^ t * Kc 0`, and the cumulative-investment
  upper bounds, for both stocks, from non-negative opening stocks
  and non-negative investment.
* `cash_reserve_formulas`, `solvency_reserve_iff_cumulative`,
  `escrow_receivables_bounds`: cash, reserve, escrow and
  receivables are opening stock plus cumulative flow; solvency
  and reserve integrity to a horizon are exactly the two
  cumulative inequalities on net flow and on earmarking less net
  flow against opening cash and free cash.
* `ViableBounds`, `viableBounds_iff_viable`,
  `viableBounds_iff_cumulative` (headline): viability read on the
  canonical path -- clearing, capacity floor, solvency, reserve
  inside cash -- is Stage 1156 `Viable` at the path's own budget,
  capacity path, investment path and clearing predicate, and is
  exactly clearing plus the cumulative shortfall bound against
  capacity slack, the cumulative cash bound against opening cash,
  and the cumulative reserve-gap bound against opening free cash.
  Stage 1156 `viable_iff_cumulative` is cited for the shortfall
  leg; the cash and reserve legs are the transition formulas.
* `ViableBoundsForever`, `viableBoundsForever_iff_cumulative`,
  `opening_cash_exact_forever`: the all-horizons form, and the
  exact opening-cash criterion -- forever solvency iff prefix
  deficits of net flow are bounded and Stage 1275 `prefixDeficit`
  fits opening cash (`reserve_criterion`, cited). Opening cash
  and the reserve earmarking inside it are kept distinct: the
  criterion prices cash, the reserve-gap bound prices the
  earmarking.
* `governance_cost_bound`: a dated governance cost path booked on
  maintenance preserves viability of the canonical path exactly
  when cumulative cost fits Stage 1246 `viabilitySlack` at every
  date. `system_cash_reserve_bounds`: the aggregate cash and
  reserve bounds of Stage 1204 system viability, shared reserve
  counted once. `equilibrium_viability_bounds`: the cumulative
  bounds on a Stage 1244 equilibrium path, Stage 1246 cited.
  `replacement_funded_bounds`: viability forces cumulative
  replacement to be paid for, Stage 1156 cited at the path.
  `failure_date_bounds`: the first failure date with the binding
  constraint named in canonical readings, Stage 1156 cited.
* `witnessPath`, `witness_viableBounds_and_values`: an explicit
  non-vacuity witness -- goods stock `2`, capacity `4` at floor
  `3`, cash `5`, reserve `2`, escrow `3 / 2`, receivables `1`,
  investment exactly replacing depreciation and outflow, net
  flow zero -- viable forever, every hypothesis discharged.

**NEGATIVE.**

* `negative_positivity_not_bounds`: the transition rules plus
  positivity and initial floor, solvency and reserve integrity
  imply none of the successor bounds. One explicit step, all
  signs satisfied, breaks the capacity floor, solvency and
  reserve integrity together: zero investment lets capacity decay
  through the floor, a negative net flow larger than cash breaks
  solvency, and earmarking faster than cash arrives puts the
  reserve outside cash. Each bound needs its named hypothesis in
  `step_bounds`; none comes free from the transitions.
* `negative_no_uniform_cap`: there is no uniform capacity cap
  and no solvency or reserve bound from opening stocks alone:
  above any stated cap, non-negative investment, net flow and
  earmarking exist breaking all three at one step. Upper bounds
  are cumulative-investment bounds, not domain caps.
* `finite_reserve_negative_bounds`: permanently positive net
  upkeep defeats viability at a finite horizon from any opening
  cash, with the explicit bound, Stage 1156
  `finite_reserve_negative_upkeep` read on the canonical path.
  A reserve delays the date; it does not change the sign.

**Built on.** Stage 1156 (`Viable`, `viable_iff_cumulative`,
`replacement_funded_of_viable`, `failure_date`,
`finite_reserve_negative_upkeep`, `netUpkeep`), Stage 1204
(`SystemViable`, `system_viable_iff_cumulative`), Stage 1246
(`viabilitySlack`, `governanceBudget`,
`governance_decision_preserves_viability`,
`viable_iff_cumulative_of_supplied_equilibrium`), Stage 1275
(`prefixDeficit`, `reserve_criterion`), Stage 1237
(`ComputeEquilibriumParams`, `ParamsValid`, `outflowRate`,
`Selection`, `StepWith`), Stage 1252 (`EndogenousState`,
`DatedStocks`, `ClearingQuantities`, `stepStocks`, `stocksPath`,
`budgetOf`, `budgetLinesOf`, `netOf`, `budgetOf_cash_reserve`),
Stage 1149 (`Budget` and its cash, reserve and net paths) and
Stage 1150 (`shortfall`, `required`) through Stage 1156. Nothing
from those stages is re-proved. Stages 1317 and 1322 are drafts
and are not imported; the canonical state enters only through
the `CanonicalPath` interface and its landed construction.

**Status: PARTIAL.** Supplied: the path itself (equivalently, in
`canonicalPath_of_steps`, the endogenous-state path, selections,
recognition fractions, clearing quantities, budget identification
and clearing predicate), the capacity floor, the governance cost
path, the shared reserve in the system form, and every sign
hypothesis `step_bounds` names -- investment, net flow and
earmarking are not chosen or derived here. Derived: the exact
one-step criteria, positivity, geometric lower and
cumulative-investment upper bounds, the cash/reserve/escrow/
receivables formulas, the cumulative characterisation of
viability on the canonical path at finite and infinite horizon,
the exact opening-cash criterion, and the governance, system,
equilibrium, replacement-funding and failure-date bounds read
off the transitions. Not derived: that every admissible state
has a successor staying in the domain or viable (Stage 1324,
the core gap of the programme -- no feasible or admissible
state is forced viable by anything here, and the NEGATIVEs show
the transitions alone cannot force it); register and claims
successors (unpinned in Stage 1317, unread here); regularity of
the equilibrium correspondence (Stage 1325); existence from the
characterised domain (Stage 1326). Integrated in the integrated library, compiled in the library; CI
compiles the integrated library. Manifest, lakefile and axiom-log entries
follow CI confirmation.

**Not claimed.** Successor closure of the admissible or viable
domain; that the floors are derived from primitives; endogenous
investment, finance-in or earmarking choice; stochastic or
almost-sure viability; welfare ranking of viable paths; any
number about a real economy.
-/

noncomputable section

namespace ViabilityAndDomainBounds

open scoped BigOperators

variable {I κ J P ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Fintype ι]

/-- The canonical-path interface: the scalar readings of a path of
the Stage 1317 canonical state that viability bounds read, bound
by the transition equations the landed rules imply. Goods and
compute stocks follow Stage 1237 `StepWith` at the parameters'
depreciation and total outflow rates; cash, reserve, escrow and
receivables follow Stage 1252 `stepStocks`; the dated budget's
cash, reserve and net paths are the readings. Register, claims
and date are deliberately absent: no bound here reads them, and
their successors are unpinned. Each field carries its own type
on its own line. -/
structure CanonicalPath
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J) where
  goods : ℕ → ℝ
  capacity : ℕ → ℝ
  cash : ℕ → ℝ
  reserve : ℕ → ℝ
  escrow : ℕ → ℝ
  receivables : ℕ → ℝ
  invGoods : ℕ → ℝ
  invCapacity : ℕ → ℝ
  netFlow : ℕ → ℝ
  reserveIn : ℕ → ℝ
  reserveDraw : ℕ → ℝ
  escrowIn : ℕ → ℝ
  escrowOut : ℕ → ℝ
  unrecognised : ℕ → ℝ
  budget : ComputeFirmBudgetPath.Budget
  clearing : ℕ → Prop
  goods_step : ∀ t : ℕ, goods (t + 1)
    = (1 - par.δ) * goods t + invGoods t
  capacity_step : ∀ t : ℕ, capacity (t + 1)
    = (1 - DynamicComputeEquilibriumState.outflowRate par)
        * capacity t + invCapacity t
  cash_step : ∀ t : ℕ, cash (t + 1) = cash t + netFlow t
  reserve_step : ∀ t : ℕ, reserve (t + 1)
    = reserve t + reserveIn t - reserveDraw t
  escrow_step : ∀ t : ℕ, escrow (t + 1)
    = escrow t + escrowIn t - escrowOut t
  receivables_step : ∀ t : ℕ, receivables (t + 1)
    = receivables t + unrecognised t
  budget_cash : ∀ t : ℕ, budget.cash t = cash t
  budget_reserve : ∀ t : ℕ, budget.reserve t = reserve t
  budget_net : ∀ t : ℕ, budget.net t = netFlow t

#print axioms ViabilityAndDomainBounds.CanonicalPath

/-- The rate ranges the bounds use: goods depreciation and total
compute outflow in `[0, 1]`. Each field carries its own type on
its own line. -/
structure RateBounds
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J) : Prop where
  goods_rate_nonneg : 0 ≤ par.δ
  goods_rate_le_one : par.δ ≤ 1
  outflow_nonneg :
    0 ≤ DynamicComputeEquilibriumState.outflowRate par
  outflow_le_one :
    DynamicComputeEquilibriumState.outflowRate par ≤ 1

#print axioms ViabilityAndDomainBounds.RateBounds

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- Stage 1237 parameter validity gives the rate ranges. -/
theorem rateBounds_of_paramsValid
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par) :
    RateBounds par :=
  ⟨V.toValid.hδ.le, V.toValid.hδ1.le, V.hδc_pos.le,
    V.hδc_lt.le⟩

#print axioms ViabilityAndDomainBounds.rateBounds_of_paramsValid

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **The interface is inhabited by landed steps.** A path of
Stage 1252 endogenous states stepping by Stage 1237 `StepWith`
and Stage 1252 `stepStocks`, with the dated budget identified as
Stage 1252 `budgetOf` at the opening stocks, is a canonical path:
stock readings from the state, investment from the selections,
net flow from the derived budget lines, earmarking, escrow and
unrecognised sales from the clearing quantities. Budget cash and
reserve equal the dated stocks by Stage 1252
`budgetOf_cash_reserve`, cited. The clearing predicate is
supplied: which dates clear is Stage 1320/1321 content, not a
bound. -/
theorem canonicalPath_of_steps [Fintype J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (σ : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : ℕ → DynamicComputeEquilibriumState.Selection)
    (psi : ℕ → ℝ)
    (q : ℕ → ESCBookBudgetDynamics.ClearingQuantities J)
    (Clearing : ℕ → Prop)
    (hstep : ∀ t : ℕ,
      DynamicComputeEquilibriumState.StepWith par (sel t)
        (σ t).toDynamicState (σ (t + 1)).toDynamicState)
    (hstocks : ∀ t : ℕ, (σ (t + 1)).stocks
      = ESCBookBudgetDynamics.stepStocks (psi t) (q t)
          (σ t).stocks)
    (hbudget : ∀ t : ℕ, (σ t).budget
      = ESCBookBudgetDynamics.budgetOf (σ 0).stocks psi q) :
    Nonempty (CanonicalPath par) := by
  have hpath : ∀ t : ℕ, (σ t).stocks
      = ESCBookBudgetDynamics.stocksPath (σ 0).stocks psi q t := by
    intro t
    induction t with
    | zero => rfl
    | succ n ih =>
      rw [hstocks n, ih]
      rfl
  refine ⟨{
    goods := fun t : ℕ => (σ t).K
    capacity := fun t : ℕ => (σ t).Kc
    cash := fun t : ℕ => (σ t).stocks.cash
    reserve := fun t : ℕ => (σ t).stocks.reserve
    escrow := fun t : ℕ => (σ t).stocks.escrow
    receivables := fun t : ℕ => (σ t).stocks.receivables
    invGoods := fun t : ℕ => (sel t).invG
    invCapacity := fun t : ℕ => (sel t).invC
    netFlow := fun t : ℕ => ESCBookBudgetDynamics.netOf
      (ESCBookBudgetDynamics.budgetLinesOf (psi t) (q t))
    reserveIn := fun t : ℕ => (q t).reserveIn
    reserveDraw := fun t : ℕ => (q t).reserveDraw
    escrowIn := fun t : ℕ => (q t).escrowIn
    escrowOut := fun t : ℕ => (q t).escrowOut
    unrecognised := fun t : ℕ =>
      (1 - psi t) * (q t).p * (q t).C
    budget := (σ 0).budget
    clearing := Clearing
    goods_step := fun t : ℕ => (hstep t).2.1
    capacity_step := fun t : ℕ => (hstep t).2.2.1
    cash_step := fun t : ℕ => by
      have h := congrArg ESCBookBudgetDynamics.DatedStocks.cash
        (hstocks t)
      simpa only [ESCBookBudgetDynamics.stepStocks] using h
    reserve_step := fun t : ℕ => by
      have h := congrArg ESCBookBudgetDynamics.DatedStocks.reserve
        (hstocks t)
      simpa only [ESCBookBudgetDynamics.stepStocks] using h
    escrow_step := fun t : ℕ => by
      have h := congrArg ESCBookBudgetDynamics.DatedStocks.escrow
        (hstocks t)
      simpa only [ESCBookBudgetDynamics.stepStocks] using h
    receivables_step := fun t : ℕ => by
      have h := congrArg
        ESCBookBudgetDynamics.DatedStocks.receivables (hstocks t)
      simpa only [ESCBookBudgetDynamics.stepStocks] using h
    budget_cash := fun t : ℕ => by
      have hcash : (ESCBookBudgetDynamics.budgetOf
            (σ 0).stocks psi q).cash t
          = (ESCBookBudgetDynamics.stocksPath
            (σ 0).stocks psi q t).cash :=
        (ESCBookBudgetDynamics.budgetOf_cash_reserve
          (σ 0).stocks psi q t).1
      rw [hbudget 0, hcash, ← hpath t]
    budget_reserve := fun t : ℕ => by
      have hreserve : (ESCBookBudgetDynamics.budgetOf
            (σ 0).stocks psi q).reserve t
          = (ESCBookBudgetDynamics.stocksPath
            (σ 0).stocks psi q t).reserve :=
        (ESCBookBudgetDynamics.budgetOf_cash_reserve
          (σ 0).stocks psi q t).2
      rw [hbudget 0, hreserve, ← hpath t]
    budget_net := fun t : ℕ => by
      rw [hbudget 0]
      unfold ComputeFirmBudgetPath.Budget.net
        ESCBookBudgetDynamics.budgetOf
        ESCBookBudgetDynamics.budgetLinesOf
        ESCBookBudgetDynamics.netOf
      ring
  }⟩

#print axioms ViabilityAndDomainBounds.canonicalPath_of_steps

/-- **A depreciating stock with dated investment.** Non-negative
opening stock and investment at a rate in `[0, 1]` give
positivity at every date, the geometric decay lower bound, and
the cumulative-investment upper bound. The induction both stock
bounds are read from. -/
theorem stock_path_bounds (x inv : ℕ → ℝ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hstep : ∀ t : ℕ, x (t + 1) = (1 - r) * x t + inv t)
    (hx0 : 0 ≤ x 0) (hinv : ∀ t : ℕ, 0 ≤ inv t) (t : ℕ) :
    0 ≤ x t ∧ (1 - r) ^ t * x 0 ≤ x t ∧
      x t ≤ x 0 + ∑ s ∈ Finset.range t, inv s := by
  induction t with
  | zero => exact ⟨hx0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨ihpos, ihlow, ihup⟩ := ih
    have hfactor : (0 : ℝ) ≤ 1 - r := by linarith
    have hupper_step : x (n + 1) ≤ x n + inv n := by
      rw [hstep n]
      have hle : (1 - r) * x n ≤ x n := by
        have h := mul_nonneg hr0 ihpos
        linarith
      linarith [hinv n]
    have hpos : 0 ≤ x (n + 1) := by
      rw [hstep n]
      exact add_nonneg (mul_nonneg hfactor ihpos) (hinv n)
    refine ⟨hpos, ?_, ?_⟩
    · rw [pow_succ']
      calc (1 - r) * (1 - r) ^ n * x 0
          = (1 - r) * ((1 - r) ^ n * x 0) := by ring
        _ ≤ (1 - r) * x n :=
            mul_le_mul_of_nonneg_left ihlow hfactor
        _ ≤ x (n + 1) := by
            rw [hstep n]; linarith [hinv n]
    · rw [Finset.sum_range_succ]
      linarith [hupper_step, ihup]

#print axioms ViabilityAndDomainBounds.stock_path_bounds

/-- **A stock moving by a dated flow** is its opening stock plus
cumulative flow. The induction the cash, reserve, escrow and
receivables formulas are read from. -/
theorem flow_path_eq (x f : ℕ → ℝ)
    (hstep : ∀ t : ℕ, x (t + 1) = x t + f t) (t : ℕ) :
    x t = x 0 + ∑ s ∈ Finset.range t, f s := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [hstep n, ih, Finset.sum_range_succ]
    ring

#print axioms ViabilityAndDomainBounds.flow_path_eq

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **One transition, exact bounds.** At any date of a canonical
path with rate bounds and non-negative stocks and investment:
both successor stocks are non-negative, at least the
undepreciated stock, and at most the stock plus investment; and
the successor bounds hold exactly under their named hypotheses
-- capacity floor iff investment covers the floor less the
undepreciated capacity, solvency iff net flow covers cash,
reserve inside cash iff earmarking less draws less net flow
fits free cash, reserve and escrow non-negative iff draws and
outflows are covered. -/
theorem step_bounds
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (rates : RateBounds par)
    (t : ℕ) (B : ℝ)
    (hgoods : 0 ≤ path.goods t)
    (hcapacity : 0 ≤ path.capacity t)
    (hinvGoods : 0 ≤ path.invGoods t)
    (hinvCapacity : 0 ≤ path.invCapacity t) :
    0 ≤ path.goods (t + 1) ∧
    (1 - par.δ) * path.goods t ≤ path.goods (t + 1) ∧
    path.goods (t + 1) ≤ path.goods t + path.invGoods t ∧
    0 ≤ path.capacity (t + 1) ∧
    (1 - DynamicComputeEquilibriumState.outflowRate par)
        * path.capacity t ≤ path.capacity (t + 1) ∧
    path.capacity (t + 1)
      ≤ path.capacity t + path.invCapacity t ∧
    (B ≤ path.capacity (t + 1) ↔
      B - (1 - DynamicComputeEquilibriumState.outflowRate par)
          * path.capacity t ≤ path.invCapacity t) ∧
    (0 ≤ path.cash (t + 1) ↔ -path.cash t ≤ path.netFlow t) ∧
    (path.reserve (t + 1) ≤ path.cash (t + 1) ↔
      path.reserveIn t - path.reserveDraw t - path.netFlow t
        ≤ path.cash t - path.reserve t) ∧
    (0 ≤ path.reserve (t + 1) ↔
      path.reserveDraw t ≤ path.reserve t + path.reserveIn t) ∧
    (0 ≤ path.escrow (t + 1) ↔
      path.escrowOut t ≤ path.escrow t + path.escrowIn t) := by
  have hgoods_le : (1 - par.δ) * path.goods t ≤ path.goods t := by
    have h := mul_nonneg rates.goods_rate_nonneg hgoods
    linarith
  have hcapacity_le :
      (1 - DynamicComputeEquilibriumState.outflowRate par)
          * path.capacity t ≤ path.capacity t := by
    have h := mul_nonneg rates.outflow_nonneg hcapacity
    linarith
  rw [path.goods_step t, path.capacity_step t, path.cash_step t,
    path.reserve_step t, path.escrow_step t]
  refine ⟨add_nonneg
      (mul_nonneg (by linarith [rates.goods_rate_le_one]) hgoods)
      hinvGoods,
    by linarith, by linarith,
    add_nonneg
      (mul_nonneg (by linarith [rates.outflow_le_one]) hcapacity)
      hinvCapacity,
    by linarith, by linarith,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

#print axioms ViabilityAndDomainBounds.step_bounds

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Path bounds for both stocks.** Positivity at every date,
geometric decay lower bounds and cumulative-investment upper
bounds for goods stock and compute capacity, from non-negative
opening stocks and investment. No cap is asserted: the upper
bound is opening stock plus cumulative investment, and the
NEGATIVE below shows nothing smaller is available in general. -/
theorem path_bounds
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (rates : RateBounds par)
    (hgoods0 : 0 ≤ path.goods 0)
    (hcapacity0 : 0 ≤ path.capacity 0)
    (hinvGoods : ∀ t : ℕ, 0 ≤ path.invGoods t)
    (hinvCapacity : ∀ t : ℕ, 0 ≤ path.invCapacity t)
    (t : ℕ) :
    0 ≤ path.goods t ∧
    (1 - par.δ) ^ t * path.goods 0 ≤ path.goods t ∧
    path.goods t
      ≤ path.goods 0 + ∑ s ∈ Finset.range t, path.invGoods s ∧
    0 ≤ path.capacity t ∧
    (1 - DynamicComputeEquilibriumState.outflowRate par) ^ t
        * path.capacity 0 ≤ path.capacity t ∧
    path.capacity t ≤ path.capacity 0
      + ∑ s ∈ Finset.range t, path.invCapacity s :=
  ⟨(stock_path_bounds path.goods path.invGoods par.δ
      rates.goods_rate_nonneg rates.goods_rate_le_one
      path.goods_step hgoods0 hinvGoods t).1,
    (stock_path_bounds path.goods path.invGoods par.δ
      rates.goods_rate_nonneg rates.goods_rate_le_one
      path.goods_step hgoods0 hinvGoods t).2.1,
    (stock_path_bounds path.goods path.invGoods par.δ
      rates.goods_rate_nonneg rates.goods_rate_le_one
      path.goods_step hgoods0 hinvGoods t).2.2,
    (stock_path_bounds path.capacity path.invCapacity
      (DynamicComputeEquilibriumState.outflowRate par)
      rates.outflow_nonneg rates.outflow_le_one
      path.capacity_step hcapacity0 hinvCapacity t).1,
    (stock_path_bounds path.capacity path.invCapacity
      (DynamicComputeEquilibriumState.outflowRate par)
      rates.outflow_nonneg rates.outflow_le_one
      path.capacity_step hcapacity0 hinvCapacity t).2.1,
    (stock_path_bounds path.capacity path.invCapacity
      (DynamicComputeEquilibriumState.outflowRate par)
      rates.outflow_nonneg rates.outflow_le_one
      path.capacity_step hcapacity0 hinvCapacity t).2.2⟩

#print axioms ViabilityAndDomainBounds.path_bounds

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Cash, reserve, escrow and receivables formulas.** Each
dated stock is its opening stock plus cumulative flow along the
canonical transition. -/
theorem cash_reserve_formulas
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (t : ℕ) :
    path.cash t = path.cash 0
        + ∑ s ∈ Finset.range t, path.netFlow s ∧
    path.reserve t = path.reserve 0
        + ∑ s ∈ Finset.range t,
            (path.reserveIn s - path.reserveDraw s) ∧
    path.escrow t = path.escrow 0
        + ∑ s ∈ Finset.range t,
            (path.escrowIn s - path.escrowOut s) ∧
    path.receivables t = path.receivables 0
        + ∑ s ∈ Finset.range t, path.unrecognised s := by
  refine ⟨flow_path_eq path.cash path.netFlow path.cash_step t,
    ?_, ?_,
    flow_path_eq path.receivables path.unrecognised
      path.receivables_step t⟩
  · have h := flow_path_eq path.reserve
      (fun s : ℕ => path.reserveIn s - path.reserveDraw s)
      (fun s : ℕ => by rw [path.reserve_step s]; ring) t
    exact h
  · have h := flow_path_eq path.escrow
      (fun s : ℕ => path.escrowIn s - path.escrowOut s)
      (fun s : ℕ => by rw [path.escrow_step s]; ring) t
    exact h

#print axioms ViabilityAndDomainBounds.cash_reserve_formulas

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Solvency and reserve integrity are cumulative bounds.**
To horizon `T`: cash non-negative at every date and the reserve
inside cash at every date, exactly when cumulative net flow
never falls below opening cash and cumulative earmarking less
draws less net flow never exceeds opening free cash. The second
bound is the reserve-gap bound: earmarking may run ahead of net
flow only by the free cash it started with. -/
theorem solvency_reserve_iff_cumulative
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (T : ℕ) :
    ((∀ t : ℕ, t ≤ T → 0 ≤ path.cash t) ∧
      ∀ t : ℕ, t ≤ T → path.reserve t ≤ path.cash t) ↔
    (∀ t : ℕ, t ≤ T →
      -path.cash 0 ≤ ∑ s ∈ Finset.range t, path.netFlow s) ∧
    ∀ t : ℕ, t ≤ T →
      (∑ s ∈ Finset.range t,
          (path.reserveIn s - path.reserveDraw s
            - path.netFlow s))
        ≤ path.cash 0 - path.reserve 0 := by
  have hgap : ∀ t : ℕ, path.reserve t - path.cash t
      = (path.reserve 0 - path.cash 0)
        + ∑ s ∈ Finset.range t,
            (path.reserveIn s - path.reserveDraw s
              - path.netFlow s) := by
    intro t
    obtain ⟨hcash, hreserve, -, -⟩ :=
      cash_reserve_formulas par path t
    rw [hcash, hreserve]
    simp only [Finset.sum_sub_distrib]
    ring
  constructor
  · rintro ⟨hcash, hreserve⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h := (cash_reserve_formulas par path t).1
      have hnn := hcash t ht
      linarith
    · have h := hgap t
      have hle := hreserve t ht
      linarith
  · rintro ⟨hcash, hgapcum⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h := (cash_reserve_formulas par path t).1
      have hle := hcash t ht
      linarith
    · have h := hgap t
      have hle := hgapcum t ht
      linarith

#print axioms ViabilityAndDomainBounds.solvency_reserve_iff_cumulative

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Escrow and receivables bounds.** Escrow non-negative to a
horizon exactly when cumulative escrow inflow less outflow
never falls below opening escrow; receivables are non-negative
and non-decreasing when the unrecognised share is non-negative
at every date. Escrow never enters cash: no escrow term appears
in any cash bound above. -/
theorem escrow_receivables_bounds
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (T : ℕ)
    (hreceivables0 : 0 ≤ path.receivables 0)
    (hunrecognised : ∀ t : ℕ, 0 ≤ path.unrecognised t) :
    ((∀ t : ℕ, t ≤ T → 0 ≤ path.escrow t) ↔
      ∀ t : ℕ, t ≤ T →
        -path.escrow 0 ≤ ∑ s ∈ Finset.range t,
            (path.escrowIn s - path.escrowOut s)) ∧
    (∀ t : ℕ, 0 ≤ path.receivables t) ∧
    ∀ t : ℕ, path.receivables t ≤ path.receivables (t + 1) := by
  refine ⟨⟨fun h t ht => ?_, fun h t ht => ?_⟩,
    fun t => ?_, fun t => ?_⟩
  · have hformula := (cash_reserve_formulas par path t).2.2.1
    have hnn := h t ht
    linarith
  · have hformula := (cash_reserve_formulas par path t).2.2.1
    have hle := h t ht
    linarith
  · have hformula := (cash_reserve_formulas par path t).2.2.2
    rw [hformula]
    have hsum : (0 : ℝ) ≤ ∑ s ∈ Finset.range t,
        path.unrecognised s :=
      Finset.sum_nonneg fun (s : ℕ) (_ : s ∈ Finset.range t) =>
        hunrecognised s
    linarith
  · rw [path.receivables_step t]
    linarith [hunrecognised t]

#print axioms ViabilityAndDomainBounds.escrow_receivables_bounds

/-- Viability read on the canonical path: clearing before the
horizon, capacity at or above the floor to the horizon, cash
non-negative to the horizon, reserve inside cash to the horizon.
The Stage 1156 legs, in canonical readings. -/
def ViableBounds
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (B : ℝ) (T : ℕ) : Prop :=
  (∀ t : ℕ, t < T → path.clearing t) ∧
  (∀ t : ℕ, t ≤ T → B ≤ path.capacity t) ∧
  (∀ t : ℕ, t ≤ T → 0 ≤ path.cash t) ∧
  ∀ t : ℕ, t ≤ T → path.reserve t ≤ path.cash t

#print axioms ViabilityAndDomainBounds.ViableBounds

/-- Viability of the canonical path at every horizon. -/
def ViableBoundsForever
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (B : ℝ) : Prop :=
  ∀ T : ℕ, ViableBounds par path B T

#print axioms ViabilityAndDomainBounds.ViableBoundsForever

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- The capacity transition in Stage 1156's dated-rate form at
constant component rates: total outflow is wear plus retirement
plus obsolescence, by definition of `outflowRate`. -/
theorem capacity_step_dated
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (t : ℕ) :
    path.capacity (t + 1)
      = (1 - ((fun _ : ℕ => par.δw) t
            + (fun _ : ℕ => par.δr) t
            + (fun _ : ℕ => par.δo) t))
          * path.capacity t + path.invCapacity t :=
  path.capacity_step t

#print axioms ViabilityAndDomainBounds.capacity_step_dated

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Canonical viability is Stage 1156 viability** at the
path's own budget, capacity path, investment path, constant
component rates and clearing predicate. The budget identification
in the interface is what makes the two statements one. -/
theorem viableBounds_iff_viable
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (B : ℝ) (T : ℕ) :
    ViableBounds par path B T ↔
      ComputeProjectViabilityPath.Viable path.budget
        path.capacity path.invCapacity (fun _ : ℕ => par.δw)
        (fun _ : ℕ => par.δr) (fun _ : ℕ => par.δo)
        path.clearing B T := by
  constructor
  · rintro ⟨hclear, hfloor, hcash, hreserve⟩
    refine ⟨hclear, hfloor, fun t ht => ?_, fun t ht => ?_⟩
    · rw [path.budget_cash t]
      exact hcash t ht
    · rw [path.budget_reserve t, path.budget_cash t]
      exact hreserve t ht
  · rintro ⟨hclear, hfloor, hsolvent, hreserve⟩
    refine ⟨hclear, hfloor, fun t ht => ?_, fun t ht => ?_⟩
    · have h := hsolvent t ht
      rwa [path.budget_cash t] at h
    · have h := hreserve t ht
      rwa [path.budget_reserve t, path.budget_cash t] at h

#print axioms ViabilityAndDomainBounds.viableBounds_iff_viable

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Viability on the canonical path is a cumulative condition
(headline).** Clearing, plus three cumulative bounds derived
from the transition rules: cumulative replacement shortfall
against capacity slack (Stage 1156, cited), cumulative net flow
against opening cash, and cumulative earmarking less draws less
net flow against opening free cash. No per-date simulation is
needed, and each bound names the supplied path it prices. -/
theorem viableBounds_iff_cumulative
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (B : ℝ) (T : ℕ) :
    ViableBounds par path B T ↔
      (∀ t : ℕ, t < T → path.clearing t) ∧
      (∀ t : ℕ, t ≤ T →
        ∑ s ∈ Finset.range t,
            ComputeReplacementPolicy.shortfall path.capacity
              path.invCapacity (fun _ : ℕ => par.δw)
              (fun _ : ℕ => par.δr) (fun _ : ℕ => par.δo) s
          ≤ path.capacity 0 - B) ∧
      (∀ t : ℕ, t ≤ T →
        -path.cash 0 ≤ ∑ s ∈ Finset.range t, path.netFlow s) ∧
      ∀ t : ℕ, t ≤ T →
        (∑ s ∈ Finset.range t,
            (path.reserveIn s - path.reserveDraw s
              - path.netFlow s))
          ≤ path.cash 0 - path.reserve 0 := by
  have h1156 := ComputeProjectViabilityPath.viable_iff_cumulative
    (b := path.budget) (Kc := path.capacity)
    (I := path.invCapacity) (δw := fun _ : ℕ => par.δw)
    (δr := fun _ : ℕ => par.δr) (δo := fun _ : ℕ => par.δo)
    (Clearing := path.clearing) (B := B)
    (fun t : ℕ => capacity_step_dated par path t) T
  constructor
  · intro h
    have hc := h1156.mp ((viableBounds_iff_viable par path B T).mp h)
    have hsolv := (solvency_reserve_iff_cumulative par path T).mp
      ⟨h.2.2.1, h.2.2.2⟩
    exact ⟨hc.1, hc.2.1, hsolv.1, hsolv.2⟩
  · rintro ⟨hclear, hshortfall, hcashcum, hgapcum⟩
    have hsolv := (solvency_reserve_iff_cumulative par path T).mpr
      ⟨hcashcum, hgapcum⟩
    have hcashbudget : ∀ t : ℕ, t ≤ T →
        0 ≤ path.budget.cash0
          + ∑ s ∈ Finset.range t, path.budget.net s := by
      intro t ht
      have hcash0 : path.budget.cash0 = path.cash 0 := by
        have h := path.budget_cash 0
        simpa [ComputeFirmBudgetPath.Budget.cash] using h
      rw [hcash0,
        Finset.sum_congr rfl
          (fun s (_ : s ∈ Finset.range t) => path.budget_net s)]
      linarith [hcashcum t ht]
    have hreservebudget : ∀ t : ℕ, t ≤ T →
        path.budget.reserve t ≤ path.budget.cash t := by
      intro t ht
      rw [path.budget_reserve t, path.budget_cash t]
      exact hsolv.2 t ht
    have hviable := h1156.mpr
      ⟨hclear, hshortfall, hcashbudget, hreservebudget⟩
    exact ⟨hclear, hviable.2.1, hsolv.1, hsolv.2⟩

#print axioms ViabilityAndDomainBounds.viableBounds_iff_cumulative

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Forever viability on the canonical path is a cumulative
condition at every date**: clearing everywhere, and the three
cumulative bounds of the headline at every date. -/
theorem viableBoundsForever_iff_cumulative
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (B : ℝ) :
    ViableBoundsForever par path B ↔
      (∀ t : ℕ, path.clearing t) ∧
      (∀ t : ℕ,
        ∑ s ∈ Finset.range t,
            ComputeReplacementPolicy.shortfall path.capacity
              path.invCapacity (fun _ : ℕ => par.δw)
              (fun _ : ℕ => par.δr) (fun _ : ℕ => par.δo) s
          ≤ path.capacity 0 - B) ∧
      (∀ t : ℕ,
        -path.cash 0 ≤ ∑ s ∈ Finset.range t, path.netFlow s) ∧
      ∀ t : ℕ,
        (∑ s ∈ Finset.range t,
            (path.reserveIn s - path.reserveDraw s
              - path.netFlow s))
          ≤ path.cash 0 - path.reserve 0 := by
  constructor
  · intro h
    have hc : ∀ T : ℕ,
        (∀ t : ℕ, t < T → path.clearing t) ∧
        (∀ t : ℕ, t ≤ T →
          ∑ s ∈ Finset.range t,
              ComputeReplacementPolicy.shortfall path.capacity
                path.invCapacity (fun _ : ℕ => par.δw)
                (fun _ : ℕ => par.δr) (fun _ : ℕ => par.δo) s
            ≤ path.capacity 0 - B) ∧
        (∀ t : ℕ, t ≤ T →
          -path.cash 0 ≤ ∑ s ∈ Finset.range t, path.netFlow s) ∧
        ∀ t : ℕ, t ≤ T →
          (∑ s ∈ Finset.range t,
              (path.reserveIn s - path.reserveDraw s
                - path.netFlow s))
            ≤ path.cash 0 - path.reserve 0 :=
      fun T : ℕ =>
        (viableBounds_iff_cumulative par path B T).mp (h T)
    exact ⟨fun t : ℕ => (hc (t + 1)).1 t (by omega),
      fun t : ℕ => (hc t).2.1 t le_rfl,
      fun t : ℕ => (hc t).2.2.1 t le_rfl,
      fun t : ℕ => (hc t).2.2.2 t le_rfl⟩
  · rintro ⟨hclear, hshortfall, hcashcum, hgapcum⟩ T
    exact (viableBounds_iff_cumulative par path B T).mpr
      ⟨fun (t : ℕ) (_ : t < T) => hclear t,
        fun (t : ℕ) (_ : t ≤ T) => hshortfall t,
        fun (t : ℕ) (_ : t ≤ T) => hcashcum t,
        fun (t : ℕ) (_ : t ≤ T) => hgapcum t⟩

#print axioms ViabilityAndDomainBounds.viableBoundsForever_iff_cumulative

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **The exact opening-cash criterion.** Cash stays
non-negative forever exactly when the prefix deficits of net
flow are bounded above and Stage 1275 `prefixDeficit` of net
flow fits opening cash: Stage 1275 `reserve_criterion`, cited at
the canonical cash formula. This prices opening cash; the
reserve earmarking inside it is priced separately by the
reserve-gap bound. -/
theorem opening_cash_exact_forever
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) :
    (∀ t : ℕ, 0 ≤ path.cash t) ↔
      BddAbove (Set.range fun t : ℕ =>
          -(∑ s ∈ Finset.range t, path.netFlow s)) ∧
        ViabilityForever.prefixDeficit path.netFlow
          ≤ path.cash 0 := by
  have h := ViabilityForever.reserve_criterion path.netFlow
    (path.cash 0)
  constructor
  · intro hcash
    refine h.mp (fun t : ℕ => ?_)
    have hformula := (cash_reserve_formulas par path t).1
    have hnn := hcash t
    linarith
  · intro hbound t
    have hle := h.mpr hbound t
    have hformula := (cash_reserve_formulas par path t).1
    linarith

#print axioms ViabilityAndDomainBounds.opening_cash_exact_forever

omit [DecidableEq I] [DecidableEq J] in
omit [Fintype κ] in
/-- **A governance cost preserves canonical viability exactly
when it fits the slack.** Booking a non-negative dated cost path
on the maintenance line of the path's budget preserves Stage
1156 viability exactly when the path is viable and cumulative
cost never exceeds Stage 1246 `viabilitySlack` at any date to
the horizon: Stage 1246, cited. -/
theorem governance_cost_bound [Fintype κ]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (B : ℝ) (T : ℕ) (c : ℕ → ℝ)
    (hc : ∀ t : ℕ, 0 ≤ c t) :
    ComputeProjectViabilityPath.Viable
        (ComputeEquilibriumViability.governanceBudget
          path.budget c)
        path.capacity path.invCapacity (fun _ : ℕ => par.δw)
        (fun _ : ℕ => par.δr) (fun _ : ℕ => par.δo)
        path.clearing B T ↔
      ViableBounds par path B T ∧
        ∀ t : ℕ, t ≤ T →
          ∑ s ∈ Finset.range t, c s
            ≤ ComputeEquilibriumViability.viabilitySlack
                path.budget t := by
  classical
  have h : ComputeProjectViabilityPath.Viable
          (ComputeEquilibriumViability.governanceBudget
            path.budget c)
          path.capacity path.invCapacity (fun _ : ℕ => par.δw)
          (fun _ : ℕ => par.δr) (fun _ : ℕ => par.δo)
          path.clearing B T ↔
        ComputeProjectViabilityPath.Viable path.budget
            path.capacity path.invCapacity (fun _ : ℕ => par.δw)
            (fun _ : ℕ => par.δr) (fun _ : ℕ => par.δo)
            path.clearing B T ∧
          ∀ t : ℕ, t ≤ T →
            ∑ s ∈ Finset.range t, c s
              ≤ ComputeEquilibriumViability.viabilitySlack
                  path.budget t :=
    (ComputeEquilibriumViability.governance_decision_preserves_viability.{_, _, _, _, _, 0, 0, 0, 0, 0, 0}
      (I := I) (κ := κ) (J := J) (P := Unit) (ι := Fin 1)
      path.budget path.capacity path.invCapacity
      (fun _ : ℕ => par.δw) (fun _ : ℕ => par.δr)
      (fun _ : ℕ => par.δo) path.clearing B T c hc).1
  constructor
  · intro hgov
    obtain ⟨hviable, hslack⟩ := h.mp hgov
    exact ⟨(viableBounds_iff_viable par path B T).mpr hviable,
      hslack⟩
  · rintro ⟨hbounds, hslack⟩
    exact h.mpr
      ⟨(viableBounds_iff_viable par path B T).mp hbounds, hslack⟩

#print axioms ViabilityAndDomainBounds.governance_cost_bound

/-- **System cash and reserve bounds.** Stage 1204 system
viability of a family of budgets with one shared reserve gives
the aggregate cumulative cash bound with the shared reserve
counted exactly once, and aggregate reserve integrity: Stage
1204 `system_viable_iff_cumulative`, cited. -/
theorem system_cash_reserve_bounds {J' : Type*} [Fintype J']
    (b : J' → ComputeFirmBudgetPath.Budget)
    (Kc I δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop)
    (B R : ℝ) (T : ℕ)
    (hKc : ∀ t : ℕ, Kc (t + 1)
      = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (h : ComputeSystemViability.SystemViable b Kc I δw δr δo
      Clearing B R T) :
    (∀ t : ℕ, t ≤ T →
      0 ≤ ((∑ j : J', (b j).cash0) + R)
        + ∑ s ∈ Finset.range t, ∑ j : J', (b j).net s) ∧
    ∀ t : ℕ, t ≤ T →
      R + ∑ j : J', (b j).reserve t
        ≤ R + ∑ j : J', (b j).cash t := by
  have hc := (ComputeSystemViability.system_viable_iff_cumulative
    b (Kc := Kc) (I := I) (δw := δw) (δr := δr) (δo := δo)
    (Clearing := Clearing) (B := B) (R := R) hKc T).mp h
  exact ⟨hc.2.2.1, hc.2.2.2⟩

#print axioms ViabilityAndDomainBounds.system_cash_reserve_bounds

omit [DecidableEq I] [DecidableEq J] in
/-- **Equilibrium viability bounds.** A Stage 1244 equilibrium
path viable at its own budget, stock path and clearing predicate
satisfies the cumulative shortfall, cash and reserve bounds
along the path: Stage 1246
`viable_iff_cumulative_of_supplied_equilibrium`, cited. The
investment path is the extracted one of Stage 1246
`equilibrium_paths` at instantiation, not supplied here. -/
theorem equilibrium_viability_bounds
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation) (T : ℕ)
    (Terminal :
      DynamicComputeEquilibriumState.DynamicState I P → Prop)
    (eq : FiniteHorizonComputeEquilibriumExistence.FiniteHorizonEquilibrium
      (ι := ι) par tr T Terminal)
    (inv : ℕ → ℝ)
    (hinv : ∀ t : ℕ, t < T → (eq.state (t + 1)).Kc
      = (1 - DynamicComputeEquilibriumState.outflowRate par)
          * (eq.state t).Kc + inv t)
    (B : ℝ)
    (h : ComputeProjectViabilityPath.Viable (eq.state 0).budget
      (fun t : ℕ => (eq.state t).Kc) inv (fun _ : ℕ => par.δw)
      (fun _ : ℕ => par.δr) (fun _ : ℕ => par.δo)
      (fun t : ℕ => ComputeMarketClearingMap.ClearingSelection
        par tr (eq.ctx t) (eq.state t) (eq.price t)) B T) :
    (∀ t : ℕ, t ≤ T →
      ∑ s ∈ Finset.range t,
          ComputeReplacementPolicy.shortfall
            (fun t : ℕ => (eq.state t).Kc) inv
            (fun _ : ℕ => par.δw) (fun _ : ℕ => par.δr)
            (fun _ : ℕ => par.δo) s
        ≤ (eq.state 0).Kc - B) ∧
    (∀ t : ℕ, t ≤ T →
      0 ≤ (eq.state 0).budget.cash0
        + ∑ s ∈ Finset.range t, (eq.state 0).budget.net s) ∧
    ∀ t : ℕ, t ≤ T →
      (eq.state 0).budget.reserve t
        ≤ (eq.state 0).budget.cash t := by
  classical
  exact (ComputeEquilibriumViability.viable_iff_cumulative_of_supplied_equilibrium.{_, _, _, _, _, 0}
    par tr T Terminal eq inv hinv B).1.mp h

#print axioms ViabilityAndDomainBounds.equilibrium_viability_bounds

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **Viability forces replacement to be paid for**, read on
the canonical path: cumulative capex is the hardware price times
cumulative capacity investment, cumulative required replacement
is at most cumulative investment plus capacity slack, and
cumulative capex is covered by opening cash plus cumulative
inflows, finance-in explicit. Stage 1156
`replacement_funded_of_viable`, cited. -/
theorem replacement_funded_bounds
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (B q : ℝ) (T : ℕ)
    (hcapex : ∀ t : ℕ, path.budget.capex t
      = q * path.invCapacity t)
    (hvalid : path.budget.Valid)
    (h : ViableBounds par path B T) :
    (∑ t ∈ Finset.range T, path.budget.capex t)
        = q * ∑ t ∈ Finset.range T, path.invCapacity t ∧
    (∑ t ∈ Finset.range T,
        ComputeReplacementPolicy.required path.capacity
          (fun _ : ℕ => par.δw) (fun _ : ℕ => par.δr)
          (fun _ : ℕ => par.δo) t)
      ≤ (∑ t ∈ Finset.range T, path.invCapacity t)
        + (path.capacity 0 - B) ∧
    (∑ t ∈ Finset.range T, path.budget.capex t)
      ≤ path.budget.cash0
        + ∑ t ∈ Finset.range T,
            (path.budget.receipts t
              + path.budget.resaleProceeds t
              + path.budget.financeIn t) :=
  ComputeProjectViabilityPath.replacement_funded_of_viable
    (b := path.budget) (Kc := path.capacity)
    (I := path.invCapacity) (δw := fun _ : ℕ => par.δw)
    (δr := fun _ : ℕ => par.δr) (δo := fun _ : ℕ => par.δo)
    (Clearing := path.clearing) (q := q) (B := B)
    (fun t : ℕ => capacity_step_dated par path t) hcapex hvalid
    ((viableBounds_iff_viable par path B T).mp h)

#print axioms ViabilityAndDomainBounds.replacement_funded_bounds

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **First failure date, in canonical readings.** If viability
of the canonical path fails by `T`, there is a first date at or
before `T` at which clearing, the capacity floor, solvency or
reserve integrity binds, and no earlier date binds: Stage 1156
`failure_date`, cited and translated by the budget
identification. -/
theorem failure_date_bounds
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (B : ℝ) (T : ℕ)
    (h : ¬ ViableBounds par path B T) :
    ∃ t : ℕ, t ≤ T ∧
      ((t < T ∧ ¬ path.clearing t) ∨ path.capacity t < B ∨
        path.cash t < 0 ∨ path.cash t < path.reserve t) ∧
      ∀ s : ℕ, s < t →
        ¬ ((s < T ∧ ¬ path.clearing s) ∨ path.capacity s < B ∨
          path.cash s < 0 ∨ path.cash s < path.reserve s) := by
  have hnot : ¬ ComputeProjectViabilityPath.Viable path.budget
      path.capacity path.invCapacity (fun _ : ℕ => par.δw)
      (fun _ : ℕ => par.δr) (fun _ : ℕ => par.δo)
      path.clearing B T :=
    fun hviable => h
      ((viableBounds_iff_viable par path B T).mpr hviable)
  obtain ⟨t, htT, hbind, hfirst⟩ :=
    ComputeProjectViabilityPath.failure_date
      (b := path.budget) (Kc := path.capacity)
      (I := path.invCapacity) (δw := fun _ : ℕ => par.δw)
      (δr := fun _ : ℕ => par.δr) (δo := fun _ : ℕ => par.δo)
      (Clearing := path.clearing) (B := B) hnot
  have hbind' : (t < T ∧ ¬ path.clearing t)
        ∨ path.capacity t < B ∨ path.cash t < 0
        ∨ path.cash t < path.reserve t := by
    rcases hbind with hclear | hfloor | hcash | hreserve
    · exact Or.inl hclear
    · exact Or.inr (Or.inl hfloor)
    · refine Or.inr (Or.inr (Or.inl ?_))
      rwa [path.budget_cash t] at hcash
    · refine Or.inr (Or.inr (Or.inr ?_))
      rwa [path.budget_cash t, path.budget_reserve t] at hreserve
  have hfirst' : ∀ s : ℕ, s < t →
      ¬ ((s < T ∧ ¬ path.clearing s) ∨ path.capacity s < B ∨
        path.cash s < 0 ∨ path.cash s < path.reserve s) := by
    intro s hs hscalar
    apply hfirst s hs
    rcases hscalar with hclear | hfloor | hcash | hreserve
    · exact Or.inl hclear
    · exact Or.inr (Or.inl hfloor)
    · refine Or.inr (Or.inr (Or.inl ?_))
      rwa [path.budget_cash s]
    · refine Or.inr (Or.inr (Or.inr ?_))
      rwa [path.budget_cash s, path.budget_reserve s]
  exact ⟨t, htT, hbind', hfirst'⟩

#print axioms ViabilityAndDomainBounds.failure_date_bounds

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] in
/-- **NEGATIVE: finite opening cash does not defeat permanently
positive net upkeep**, read on the canonical path. With capex
the hardware bill for capacity investment, no finance-in or
distributions, and net upkeep above a positive floor at every
date, viability fails at some finite horizon however large
opening cash is, with the explicit bound pricing both legs:
Stage 1156 `finite_reserve_negative_upkeep`, cited. -/
theorem finite_reserve_negative_bounds
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (path : CanonicalPath par) (B q s : ℝ)
    (hcapex : ∀ t : ℕ, path.budget.capex t
      = q * path.invCapacity t)
    (hq : 0 ≤ q)
    (hfin : ∀ t : ℕ, path.budget.financeIn t = 0
      ∧ path.budget.distributions t = 0)
    (hs : 0 < s)
    (hupkeep : ∀ t : ℕ, s
      ≤ ComputeProjectViabilityPath.netUpkeep path.budget
          path.capacity (fun _ : ℕ => par.δw)
          (fun _ : ℕ => par.δr) (fun _ : ℕ => par.δo) q t) :
    ∃ T : ℕ, ¬ ViableBounds par path B T ∧
      path.budget.cash0 + q * (path.capacity 0 - B) < T * s := by
  obtain ⟨T, hnot, hbound⟩ :=
    ComputeProjectViabilityPath.finite_reserve_negative_upkeep
      (b := path.budget) (Kc := path.capacity)
      (I := path.invCapacity) (δw := fun _ : ℕ => par.δw)
      (δr := fun _ : ℕ => par.δr) (δo := fun _ : ℕ => par.δo)
      (Clearing := path.clearing) (q := q) (B := B) (s := s)
      (fun t : ℕ => capacity_step_dated par path t) hcapex hq
      hfin hs hupkeep
  exact ⟨T, fun hbounds => hnot
    ((viableBounds_iff_viable par path B T).mp hbounds), hbound⟩

#print axioms ViabilityAndDomainBounds.finite_reserve_negative_bounds

/-- **NEGATIVE: positivity and the transitions imply none of
the successor bounds.** One explicit step at outflow rate
`1 / 4`, every sign hypothesis of `step_bounds` satisfied,
opening capacity above the floor, opening cash positive and the
opening reserve inside cash, breaks the capacity floor,
solvency and reserve integrity together: zero investment decays
capacity `4` to `3`, below floor `7 / 2`; net flow `-6` takes
cash `5` to `-1`; earmarking `1` with no draw takes the reserve
`2` to `3`, outside cash. Each bound needs its named hypothesis;
no feasible path is forced viable by the transitions. -/
theorem negative_positivity_not_bounds :
    ∃ (capacity0 capacity1 invCapacity B cash0 cash1 netFlow
        reserve0 reserve1 reserveIn reserveDraw : ℝ),
      0 ≤ capacity0 ∧ 0 ≤ invCapacity ∧ B ≤ capacity0 ∧
      0 ≤ cash0 ∧ 0 ≤ reserve0 ∧ reserve0 ≤ cash0 ∧
      0 ≤ reserveIn ∧ 0 ≤ reserveDraw ∧
      capacity1 = (1 - 1 / 4) * capacity0 + invCapacity ∧
      cash1 = cash0 + netFlow ∧
      reserve1 = reserve0 + reserveIn - reserveDraw ∧
      capacity1 < B ∧ cash1 < 0 ∧ cash1 < reserve1 :=
  ⟨4, 3, 0, 7 / 2, 5, -1, -6, 2, 3, 1, 0,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

#print axioms ViabilityAndDomainBounds.negative_positivity_not_bounds

/-- **NEGATIVE: no uniform cap from opening stocks.** Above any
stated cap there are non-negative capacity investment, net flow
and earmarking breaking the cap, solvency and reserve integrity
at one step from opening capacity `4`, cash `5` and reserve `2`.
Upper bounds are cumulative-investment bounds; a domain cap is
an extra supplied restriction, not a consequence of the
transitions. -/
theorem negative_no_uniform_cap (M : ℝ) :
    ∃ (invCapacity netFlow reserveIn : ℝ),
      0 ≤ invCapacity ∧ 0 ≤ reserveIn ∧
      M < (1 - 1 / 4) * 4 + invCapacity ∧
      5 + netFlow < 0 ∧ 5 + netFlow < 2 + reserveIn := by
  refine ⟨|M| + 1, -6, 1, by positivity, by norm_num,
    by linarith [le_abs_self M], by norm_num, by norm_num⟩

#print axioms ViabilityAndDomainBounds.negative_no_uniform_cap

/-- The witness parameters: goods depreciation `1 / 2`, wear
rate `1 / 4`, retirement and obsolescence zero, so total outflow
is `1 / 4`. -/
def witnessPar :
    DynamicComputeEquilibriumState.ComputeEquilibriumParams
      Bool (Fin 1) (Fin 1) :=
  ⟨⟨fun _ : Bool => 1, fun _ : Bool => 1, fun _ : Bool => 0,
      fun _ : Bool => 1 / 2, false, 1, 1 / 4, 1 / 2, 1 / 2,
      1 / 2, 0, 1, fun _ : Bool => 1 / 2⟩,
    1 / 2, 1 / 4, 0, 0, 1 / 2, 2, 1, 1,
    fun _ : Bool => 1 / 2, fun _ : Fin 1 => 1,
    fun _ : Fin 1 => 1, 0⟩

#print axioms ViabilityAndDomainBounds.witnessPar

/-- The witness budget: receipts `4` against input, wage,
maintenance and capex lines of `1` each, net flow zero, opening
cash `5`, opening reserve `2`, earmarking and draws `1 / 2`. -/
def witnessBudget : ComputeFirmBudgetPath.Budget where
  receipts := fun _ : ℕ => 4
  resaleProceeds := fun _ : ℕ => 0
  financeIn := fun _ : ℕ => 0
  inputCost := fun _ : ℕ => 1
  wages := fun _ : ℕ => 1
  maintenance := fun _ : ℕ => 1
  capex := fun _ : ℕ => 1
  distributions := fun _ : ℕ => 0
  reserveIn := fun _ : ℕ => 1 / 2
  reserveDraw := fun _ : ℕ => 1 / 2
  cash0 := 5
  reserve0 := 2

#print axioms ViabilityAndDomainBounds.witnessBudget

/-- The witness canonical path: goods stock `2` held by
investment `1` against depreciation `1 / 2`, capacity `4` held
by investment `1` against outflow `1 / 4`, cash `5`, reserve
`2`, escrow `3 / 2`, receivables `1`, all constant, clearing at
every date. -/
def witnessPath : CanonicalPath witnessPar where
  goods := fun _ : ℕ => 2
  capacity := fun _ : ℕ => 4
  cash := fun _ : ℕ => 5
  reserve := fun _ : ℕ => 2
  escrow := fun _ : ℕ => 3 / 2
  receivables := fun _ : ℕ => 1
  invGoods := fun _ : ℕ => 1
  invCapacity := fun _ : ℕ => 1
  netFlow := fun _ : ℕ => 0
  reserveIn := fun _ : ℕ => 1 / 2
  reserveDraw := fun _ : ℕ => 1 / 2
  escrowIn := fun _ : ℕ => 1 / 4
  escrowOut := fun _ : ℕ => 1 / 4
  unrecognised := fun _ : ℕ => 0
  budget := witnessBudget
  clearing := fun _ : ℕ => True
  goods_step := fun _ : ℕ => by
    show (2 : ℝ) = (1 - 1 / 2) * 2 + 1
    norm_num
  capacity_step := fun _ : ℕ => by
    show (4 : ℝ) = (1 - (1 / 4 + 0 + 0)) * 4 + 1
    norm_num
  cash_step := fun _ : ℕ => by norm_num
  reserve_step := fun _ : ℕ => by norm_num
  escrow_step := fun _ : ℕ => by norm_num
  receivables_step := fun _ : ℕ => by norm_num
  budget_cash := fun t : ℕ => by
    have hnet : ∀ s : ℕ, witnessBudget.net s = 0 :=
      fun s : ℕ => by
        norm_num [witnessBudget,
          ComputeFirmBudgetPath.Budget.net]
    show witnessBudget.cash t = 5
    unfold ComputeFirmBudgetPath.Budget.cash
    rw [Finset.sum_eq_zero
      (fun (s : ℕ) (_ : s ∈ Finset.range t) => hnet s)]
    norm_num [witnessBudget]
  budget_reserve := fun t : ℕ => by
    show witnessBudget.reserve t = 2
    unfold ComputeFirmBudgetPath.Budget.reserve
    have hline : ∀ s : ℕ,
        witnessBudget.reserveIn s - witnessBudget.reserveDraw s
          = 0 :=
      fun s : ℕ => by norm_num [witnessBudget]
    rw [Finset.sum_eq_zero
      (fun (s : ℕ) (_ : s ∈ Finset.range t) => hline s)]
    norm_num [witnessBudget]
  budget_net := fun t : ℕ => by
    show witnessBudget.net t = 0
    norm_num [witnessBudget, ComputeFirmBudgetPath.Budget.net]

#print axioms ViabilityAndDomainBounds.witnessPath

/-- **Non-vacuity witness.** The witness path satisfies the rate
bounds, opening positivity and non-negative investment, is
viable forever at floor `3` -- strictly inside its capacity
`4`, cash `5` and reserve `2` -- and carries the non-degenerate
values goods `2`, capacity `4`, cash `5`, reserve `2`, escrow
`3 / 2`, receivables `1` at every date. Every hypothesis of the
headline, path-bound and forever theorems is discharged on
these numbers, so none of them is vacuous. -/
theorem witness_viableBounds_and_values :
    RateBounds witnessPar ∧
    0 ≤ witnessPath.goods 0 ∧ 0 ≤ witnessPath.capacity 0 ∧
    (∀ t : ℕ, 0 ≤ witnessPath.invGoods t) ∧
    (∀ t : ℕ, 0 ≤ witnessPath.invCapacity t) ∧
    ViableBoundsForever witnessPar witnessPath 3 ∧
    (∀ t : ℕ, witnessPath.goods t = 2
      ∧ witnessPath.capacity t = 4
      ∧ witnessPath.cash t = 5
      ∧ witnessPath.reserve t = 2
      ∧ witnessPath.escrow t = 3 / 2
      ∧ witnessPath.receivables t = 1) ∧
    ∀ t : ℕ, 0 ≤ witnessPath.goods t
      ∧ 0 ≤ witnessPath.capacity t
      ∧ witnessPath.goods t ≤ witnessPath.goods 0
          + ∑ s ∈ Finset.range t, witnessPath.invGoods s
      ∧ witnessPath.capacity t ≤ witnessPath.capacity 0
          + ∑ s ∈ Finset.range t, witnessPath.invCapacity s := by
  have hrates : RateBounds witnessPar :=
    ⟨by show (0 : ℝ) ≤ 1 / 2; norm_num,
      by show (1 / 2 : ℝ) ≤ 1; norm_num,
      by show (0 : ℝ) ≤ 1 / 4 + 0 + 0; norm_num,
      by show (1 / 4 + 0 + 0 : ℝ) ≤ 1; norm_num⟩
  refine ⟨hrates, by norm_num [witnessPath],
    by norm_num [witnessPath],
    fun t : ℕ => by norm_num [witnessPath],
    fun t : ℕ => by norm_num [witnessPath],
    fun T : ℕ => ⟨fun (t : ℕ) (_ : t < T) => trivial,
      fun (t : ℕ) (_ : t ≤ T) => by norm_num [witnessPath],
      fun (t : ℕ) (_ : t ≤ T) => by norm_num [witnessPath],
      fun (t : ℕ) (_ : t ≤ T) => by norm_num [witnessPath]⟩,
    fun t : ℕ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun t : ℕ => ?_⟩
  obtain ⟨h1, -, h3, h4, -, h6⟩ :=
    path_bounds witnessPar witnessPath hrates
      (by norm_num [witnessPath]) (by norm_num [witnessPath])
      (fun s : ℕ => by norm_num [witnessPath])
      (fun s : ℕ => by norm_num [witnessPath]) t
  exact ⟨h1, h4, h3, h6⟩

#print axioms ViabilityAndDomainBounds.witness_viableBounds_and_values

end ViabilityAndDomainBounds

end
