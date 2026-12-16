/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import TransversalityNoBubble
import ComputeFirmBudgetPath
import ESCBookBudgetDynamics

/-!
# Intertemporal budget and transversality (Stage 1328)

Milestone 3, target 1328. Stage 1272 derived household
transversality on Stage 1271 infinite paths and Stage 1149
proved the dated firm budget identity, but the two were never
joined: Stage 1276 quantified its viability leg over budgets
and recorded that joining a budget to the path's dated stocks
was not a landed identification. This stage closes that named
gap on the Stage 1252 endogenous state (the state Stage 1317
canonicalises; the draft canonical type is not imported, the
originals are).

**Route.** A Stage 1271 step `Step'` carries, at every date,
an existential recognition fraction and clearing-quantity
record whose `stepStocks` update is the successor's dated
stocks. Extracting those witnesses along the path
(`linked_of_infinite`) and feeding them to Stage 1252
`budgetOf` gives a Stage 1149 `Budget` whose cash and reserve
paths are *proved* equal to the equilibrium state's cash and
reserve stocks at every date (`budget_cash_eq_stocks`,
`budget_reserve_eq_stocks`, through Stage 1252
`budgetOf_cash_reserve`). The budget is therefore not a second
object quantified over separately: it is the path's own dated
stocks read as a budget. Stage 1149 horizon and reserve
accounting then transport verbatim to an intertemporal budget
identity on the canonical stocks, and summation by parts
(`discounted_net_identity`) gives its discounted form with an
explicit terminal term `β ^ T * cash T`.

**Transversality, justified and bounded.** Household TVC needs
no new hypothesis: shares lie in the domain simplex, so
Stage 1272 `tvc_derived` applies on the linked path. Firm
cash is different: the Stage 1254 domain bounds cash below
and reserve above by cash, but does not bound cash above, so
discounted terminal cash vanishing is derived only under an
explicit bounded-cash hypothesis, named as supplied
(`discounted_budget_limit`), where it also yields the
present-value form of the intertemporal budget. The NEGATIVE
`budget_identity_not_tvc` shows the bound cannot be dropped:
a budget satisfying the dated identity at every date with
cash `β⁻¹ ^ t` has discounted terminal cash identically `1`.
A second NEGATIVE, `cash_path_not_lines`, records that the
cash path does not identify the budget lines: shifting
receipts and distributions together leaves every dated cash
stock unchanged, so the linkage identifies stocks, not a
unique line decomposition.

**Supplied:** the Stage 1271 infinite equilibrium itself
(domain, regime, clearing, steps, price pin are its fields);
parameter validity; for the discounted limit only, a discount
factor in `(0, 1)` and a bound on dated cash. The recognition
fractions and clearing quantities in `LinkedBudgetPath` are
extracted witnesses of the step existential, not new
primitives, and by `cash_path_not_lines` they are not claimed
unique. **Derived:** the budget-to-stock linkage, the
intertemporal budget and reserve identities on the state's
stocks, the discounted identity with terminal term, household
and claim TVC on the linked path, and under bounded cash the
vanishing discounted terminal cash and present-value budget.

**Results.**

* `LinkedBudgetPath`, `linked_of_infinite`: every Stage 1271
  infinite equilibrium carries extracted per-date recognition
  and clearing witnesses updating its dated stocks.
* `budgetOfPath`, `budget_cash_eq_stocks`,
  `budget_reserve_eq_stocks`, `budget_net_eq`: the Stage 1149
  budget built from those witnesses has cash, reserve and net
  flow equal to the state's stocks and derived net flow at
  every date — the Stage 1276 named gap, closed.
* `intertemporal_budget` (headline identity): closing cash
  stock plus cumulative dated outflows equals opening cash
  stock plus cumulative dated inflows over every horizon,
  with the reserve identity alongside; lines are the derived
  Stage 1252 budget lines of the path's clearing quantities.
* `discounted_net_identity`, `discounted_budget_identity`:
  summation by parts — discounted cumulative net flow is
  opening cash negated, plus `(1 - β)` times discounted
  successor cash stocks, plus the terminal term
  `β ^ T * cash T`, kept explicit rather than assumed away.
* `intertemporal_budget_and_tvc` (headline): the identities
  above jointly with Stage 1272 household TVC for every type
  and claim-price TVC on the same linked path, and, under the
  named bounded-cash hypothesis, vanishing discounted
  terminal cash and the present-value budget limit.
* `budget_identity_not_tvc` (NEGATIVE): dated budget identity
  at every date with non-negative receipts and cash
  `β⁻¹ ^ t`; discounted terminal cash is `1`, not vanishing.
  Bounded positions are what justify TVC, for cash as for
  shares (Stage 1272 `bubble_without_tvc`).
* `cash_path_not_lines` (NEGATIVE): two budgets with identical
  cash paths and different receipts and distributions at every
  date; stocks do not identify lines.
* `intertemporal_witness` (non-vacuity): the Stage 1271
  witness infinite equilibrium is linked, its budget cash
  equals its dated cash stocks, the intertemporal identity
  holds at every horizon, and household and claim TVC hold
  there.

**Built on.** Stage 1272 (`tvc_derived`, `HouseholdTVC`,
`sdfOf`, `claimPrice`), Stage 1271
(`InfiniteEndogenousEquilibrium`, `finite_to_infinite_witness`,
the `Step'` stock existential), Stage 1252 (`EndogenousState`,
`stepStocks`, `budgetOf`, `budgetLinesOf`, `netOf`,
`budgetOf_cash_reserve`), Stage 1149 (`Budget`,
`horizon_accounting`, `reserve_accounting`, `budget_identity`).

**Status: PARTIAL.** Budget-to-stock linkage and the
intertemporal budget derived on Stage 1271 paths; household
TVC unconditional in regime, firm-cash TVC and the
present-value form under an explicit bounded-cash hypothesis
the domain does not supply.
**Not claimed:** that dated cash is bounded above on general
equilibrium paths, or that the domain implies it; uniqueness
of the extracted recognition fractions, clearing quantities
or budget lines; a general consumption-path discount factor
beyond Stage 1272's stationary-consumption regime; pricing
regime or claim-price formation beyond Stage 1272; that the
Stage 1317 canonical type (draft, not imported) changes any
statement here; any number about a real economy.
-/

noncomputable section

namespace IntertemporalBudgetAndTVC

open Filter Topology
open DynamicComputeEquilibriumState

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- **A Stage 1271 path with its budget witnesses extracted.**
The equilibrium, a recognition-fraction path and a
clearing-quantity path, and the per-date statement that the
successor's dated stocks are the Stage 1252 `stepStocks`
update of the current stocks. The last field is exactly the
existential inside Stage 1271's `Step'`, extracted by
`linked_of_infinite`; it is not a new economic hypothesis.
Each field carries its own type on its own line. -/
structure LinkedBudgetPath where
  par : ComputeEquilibriumParams I κ J
  menu : GovernanceFeedbackAndAmendment.GovernanceMenu I
  b : InvariantDomainAndTruncation.DomainBounds
  eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
    par menu b
  ψ : ℕ → ℝ
  q : ℕ → ESCBookBudgetDynamics.ClearingQuantities J
  stocks_step : ∀ t : ℕ, (eq.state (t + 1)).stocks
    = ESCBookBudgetDynamics.stepStocks (ψ t) (q t)
      (eq.state t).stocks

#print axioms IntertemporalBudgetAndTVC.LinkedBudgetPath

omit [DecidableEq J] [Nonempty I] in
/-- **The linkage exists on every infinite path.** Each
Stage 1271 step supplies a recognition fraction and clearing
quantities updating the dated stocks; choosing them date by
date gives a `LinkedBudgetPath` over the same equilibrium.
The equilibrium equality is heterogeneous because its type
depends on the parameters, menu and bounds. Nothing is
assumed beyond the equilibrium's own fields. -/
theorem linked_of_infinite
    (par : ComputeEquilibriumParams I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      par menu b) :
    ∃ L : LinkedBudgetPath (I := I) (κ := κ) (J := J) (P := P),
      L.par = par ∧ L.menu = menu ∧ L.b = b ∧ HEq L.eq eq := by
  have h2 : ∀ t : ℕ, ∃ (ψ : ℝ)
      (q : ESCBookBudgetDynamics.ClearingQuantities J),
      (eq.state (t + 1)).stocks
        = ESCBookBudgetDynamics.stepStocks ψ q
          (eq.state t).stocks := by
    intro t
    obtain ⟨-, ψ, q, hψq⟩ := eq.steps t
    exact ⟨ψ, q, hψq⟩
  choose ψ q hq using h2
  exact ⟨{
            par := par
            menu := menu
            b := b
            eq := eq
            ψ := ψ
            q := q
            stocks_step := hq }, rfl, rfl, rfl, HEq.rfl⟩

#print axioms IntertemporalBudgetAndTVC.linked_of_infinite

/-- **The path's own Stage 1149 budget.** Stage 1252
`budgetOf` at the opening dated stocks, the extracted
recognition fractions and the extracted clearing quantities.
Its lines are the derived budget lines of the path, not
supplied flow lines. -/
def budgetOfPath
    (L : LinkedBudgetPath (I := I) (κ := κ) (J := J) (P := P)) :
    ComputeFirmBudgetPath.Budget :=
  ESCBookBudgetDynamics.budgetOf (L.eq.state 0).stocks L.ψ L.q

#print axioms IntertemporalBudgetAndTVC.budgetOfPath

omit [DecidableEq J] [Nonempty I] in
/-- **Iterated stocks are the path's stocks.** Stage 1252
`stocksPath` from the opening stocks along the extracted
witnesses equals the equilibrium state's dated stocks at
every date, by induction on the step update. -/
theorem stocksPath_eq_state
    (L : LinkedBudgetPath (I := I) (κ := κ) (J := J) (P := P))
    (t : ℕ) :
    ESCBookBudgetDynamics.stocksPath (L.eq.state 0).stocks
        L.ψ L.q t
      = (L.eq.state t).stocks := by
  induction t with
  | zero => rfl
  | succ n ih =>
    show ESCBookBudgetDynamics.stepStocks (L.ψ n) (L.q n)
        (ESCBookBudgetDynamics.stocksPath (L.eq.state 0).stocks
          L.ψ L.q n)
      = (L.eq.state (n + 1)).stocks
    rw [ih]
    exact (L.stocks_step n).symm

#print axioms IntertemporalBudgetAndTVC.stocksPath_eq_state

omit [DecidableEq J] [Nonempty I] in
/-- **Budget cash is the dated cash stock.** At every date,
the linked budget's Stage 1149 cash path equals the
equilibrium state's cash stock: Stage 1252
`budgetOf_cash_reserve` composed with `stocksPath_eq_state`.
This is the budget-to-stock linkage Stage 1276 left open. -/
theorem budget_cash_eq_stocks
    (L : LinkedBudgetPath (I := I) (κ := κ) (J := J) (P := P))
    (t : ℕ) :
    (budgetOfPath L).cash t = (L.eq.state t).stocks.cash := by
  have h := (ESCBookBudgetDynamics.budgetOf_cash_reserve
    (L.eq.state 0).stocks L.ψ L.q t).1
  rw [stocksPath_eq_state L t] at h
  exact h

#print axioms IntertemporalBudgetAndTVC.budget_cash_eq_stocks

omit [DecidableEq J] [Nonempty I] in
/-- **Budget reserve is the dated reserve stock.** The
reserve half of the linkage, same route: the earmarking in
the budget is the reserve stock inside the state's cash, not
a second pile of money (Stage 1149). -/
theorem budget_reserve_eq_stocks
    (L : LinkedBudgetPath (I := I) (κ := κ) (J := J) (P := P))
    (t : ℕ) :
    (budgetOfPath L).reserve t
      = (L.eq.state t).stocks.reserve := by
  have h := (ESCBookBudgetDynamics.budgetOf_cash_reserve
    (L.eq.state 0).stocks L.ψ L.q t).2
  rw [stocksPath_eq_state L t] at h
  exact h

#print axioms IntertemporalBudgetAndTVC.budget_reserve_eq_stocks

omit [DecidableEq J] [Nonempty I] in
/-- **Budget net flow is the derived net flow.** The linked
budget's Stage 1149 net at each date is Stage 1252 `netOf`
of that date's derived budget lines, and the cash stock steps
by exactly that amount. -/
theorem budget_net_eq
    (L : LinkedBudgetPath (I := I) (κ := κ) (J := J) (P := P))
    (t : ℕ) :
    (budgetOfPath L).net t
        = ESCBookBudgetDynamics.netOf
          (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t))
      ∧ (L.eq.state (t + 1)).stocks.cash
        = (L.eq.state t).stocks.cash + (budgetOfPath L).net t := by
  constructor
  · unfold budgetOfPath ComputeFirmBudgetPath.Budget.net
      ESCBookBudgetDynamics.budgetOf
      ESCBookBudgetDynamics.netOf
    ring
  · have hstep : (L.eq.state (t + 1)).stocks.cash
        = (L.eq.state t).stocks.cash
          + ESCBookBudgetDynamics.netOf
            (ESCBookBudgetDynamics.budgetLinesOf
              (L.ψ t) (L.q t)) := by
      rw [L.stocks_step t]
      rfl
    rw [hstep]
    congr 1

#print axioms IntertemporalBudgetAndTVC.budget_net_eq

omit [DecidableEq J] [Nonempty I] in
/-- **Headline identity: the intertemporal budget on the
state's stocks.** Over every horizon, closing cash stock
plus cumulative dated outflows (input cost, wages,
maintenance, capex, distributions, as derived budget lines of
the path's clearing quantities) equals opening cash stock
plus cumulative dated inflows (receipts, resale, finance-in);
and closing reserve stock plus cumulative reserve draws
equals opening reserve stock plus cumulative earmarking.
Stage 1149 `horizon_accounting` and `reserve_accounting`
transported through the linkage — no budget is quantified
over separately from the path. -/
theorem intertemporal_budget
    (L : LinkedBudgetPath (I := I) (κ := κ) (J := J) (P := P))
    (T : ℕ) :
    (L.eq.state T).stocks.cash
        + ∑ t ∈ Finset.range T,
            ((ESCBookBudgetDynamics.budgetLinesOf
                (L.ψ t) (L.q t)).inputCost
              + (ESCBookBudgetDynamics.budgetLinesOf
                  (L.ψ t) (L.q t)).wages
              + (ESCBookBudgetDynamics.budgetLinesOf
                  (L.ψ t) (L.q t)).maintenance
              + (ESCBookBudgetDynamics.budgetLinesOf
                  (L.ψ t) (L.q t)).capex
              + (ESCBookBudgetDynamics.budgetLinesOf
                  (L.ψ t) (L.q t)).distributions)
      = (L.eq.state 0).stocks.cash
        + ∑ t ∈ Finset.range T,
            ((ESCBookBudgetDynamics.budgetLinesOf
                (L.ψ t) (L.q t)).receipts
              + (ESCBookBudgetDynamics.budgetLinesOf
                  (L.ψ t) (L.q t)).resaleProceeds
              + (ESCBookBudgetDynamics.budgetLinesOf
                  (L.ψ t) (L.q t)).financeIn)
    ∧ (L.eq.state T).stocks.reserve
        + ∑ t ∈ Finset.range T, (L.q t).reserveDraw
      = (L.eq.state 0).stocks.reserve
        + ∑ t ∈ Finset.range T, (L.q t).reserveIn := by
  have hcash := ComputeFirmBudgetPath.horizon_accounting
    (b := budgetOfPath L) T
  have hreserve := ComputeFirmBudgetPath.reserve_accounting
    (b := budgetOfPath L) T
  rw [budget_cash_eq_stocks L T] at hcash
  rw [budget_reserve_eq_stocks L T] at hreserve
  exact ⟨hcash, hreserve⟩

#print axioms IntertemporalBudgetAndTVC.intertemporal_budget

/-- **Summation by parts.** For any stock path stepping by
dated net flows, discounted cumulative net flow over a
horizon is opening stock negated, plus `(1 - β)` times
discounted successor stocks, plus the explicit terminal term
`β ^ T * c T`. The terminal term is carried, not assumed
away: transversality is the statement that it vanishes, and
it needs a bounded-position input. -/
theorem discounted_net_identity (c net : ℕ → ℝ) (β : ℝ)
    (hstep : ∀ t : ℕ, c (t + 1) = c t + net t) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * net t
      = -c 0 + (1 - β) * ∑ t ∈ Finset.range T, β ^ t * c (t + 1)
        + β ^ T * c T := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih,
      hstep n]
    ring

#print axioms IntertemporalBudgetAndTVC.discounted_net_identity

omit [DecidableEq J] [Nonempty I] in
/-- **Discounted intertemporal budget on the linked path.**
Summation by parts at the state's cash stocks and the linked
budget's net flows, every horizon, terminal term explicit. -/
theorem discounted_budget_identity
    (L : LinkedBudgetPath (I := I) (κ := κ) (J := J) (P := P))
    (β : ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, β ^ t * (budgetOfPath L).net t
      = -(L.eq.state 0).stocks.cash
        + (1 - β) * ∑ t ∈ Finset.range T,
            β ^ t * (L.eq.state (t + 1)).stocks.cash
        + β ^ T * (L.eq.state T).stocks.cash :=
  discounted_net_identity
    (fun t : ℕ => (L.eq.state t).stocks.cash)
    (budgetOfPath L).net β
    (fun t : ℕ => (budget_net_eq L t).2) T

#print axioms IntertemporalBudgetAndTVC.discounted_budget_identity

omit [DecidableEq J] [Nonempty I] in
/-- **Bounded cash justifies firm-cash transversality and
the present-value budget.** If dated cash stocks are bounded
in absolute value by `B` — a supplied hypothesis, since the
Stage 1254 domain does not bound cash above — and
`0 < β < 1`, then discounted terminal cash vanishes and
discounted cumulative net flow converges to opening cash
negated plus `(1 - β)` times the discounted successor-cash
series, which is summable by geometric comparison. Bounded
positions justify TVC here exactly as bounded simplex shares
justify Stage 1272 household TVC. -/
theorem discounted_budget_limit
    (L : LinkedBudgetPath (I := I) (κ := κ) (J := J) (P := P))
    (β B : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hB : ∀ t : ℕ, |(L.eq.state t).stocks.cash| ≤ B) :
    Tendsto (fun T : ℕ =>
        β ^ T * (L.eq.state T).stocks.cash) atTop (𝓝 0)
      ∧ Tendsto (fun T : ℕ =>
          ∑ t ∈ Finset.range T, β ^ t * (budgetOfPath L).net t)
        atTop (𝓝 (-(L.eq.state 0).stocks.cash
          + (1 - β) * ∑' t : ℕ,
              β ^ t * (L.eq.state (t + 1)).stocks.cash)) := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hterm : Tendsto (fun T : ℕ =>
      β ^ T * (L.eq.state T).stocks.cash) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun T : ℕ => β ^ T * B) atTop
        (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le
          hβ1).mul_const B
    refine squeeze_zero_norm (fun T : ℕ => ?_) hgeom
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hβ0.le T)]
    exact mul_le_mul_of_nonneg_left (hB T)
      (pow_nonneg hβ0.le T)
  have hsumm : Summable (fun t : ℕ =>
      β ^ t * (L.eq.state (t + 1)).stocks.cash) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hβ0.le hβ1).mul_right B)
      (fun t : ℕ => ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hβ0.le t)]
    exact mul_le_mul_of_nonneg_left (hB (t + 1))
      (pow_nonneg hβ0.le t)
  refine ⟨hterm, ?_⟩
  have hlim : Tendsto (fun T : ℕ =>
      -(L.eq.state 0).stocks.cash
        + (1 - β) * ∑ t ∈ Finset.range T,
            β ^ t * (L.eq.state (t + 1)).stocks.cash
        + β ^ T * (L.eq.state T).stocks.cash) atTop
      (𝓝 (-(L.eq.state 0).stocks.cash
        + (1 - β) * ∑' t : ℕ,
            β ^ t * (L.eq.state (t + 1)).stocks.cash)) := by
    have h : Tendsto (fun T : ℕ =>
        -(L.eq.state 0).stocks.cash
          + ((1 - β) * ∑ t ∈ Finset.range T,
              β ^ t * (L.eq.state (t + 1)).stocks.cash
            + β ^ T * (L.eq.state T).stocks.cash)) atTop
        (𝓝 (-(L.eq.state 0).stocks.cash
          + ((1 - β) * ∑' t : ℕ,
              β ^ t * (L.eq.state (t + 1)).stocks.cash + 0))) :=
      tendsto_const_nhds.add
        ((tendsto_const_nhds.mul
          hsumm.hasSum.tendsto_sum_nat).add hterm)
    simpa [add_assoc] using h
  exact Tendsto.congr
    (fun T : ℕ => (discounted_budget_identity L β T).symm) hlim

#print axioms IntertemporalBudgetAndTVC.discounted_budget_limit

omit [DecidableEq J] [Nonempty I] in
/-- **Headline: intertemporal budget and justified TVC on one
linked path.** Jointly: budget cash and reserve equal the
state's dated stocks at every date; the intertemporal budget
and reserve identities hold at every horizon; every type
satisfies Stage 1272 household TVC and the claim-price TVC
holds, unconditionally in regime because simplex shares bound
holdings; the discounted budget identity holds at every
horizon with explicit terminal term; and under the named
bounded-cash hypothesis discounted terminal cash vanishes and
the present-value budget limit holds. Supplied beyond the
equilibrium and validity: only `β` and the cash bound, for
the last clause. -/
theorem intertemporal_budget_and_tvc
    (L : LinkedBudgetPath (I := I) (κ := κ) (J := J) (P := P))
    (V : ParamsValid L.par) (β B : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∀ t : ℕ, (budgetOfPath L).cash t
        = (L.eq.state t).stocks.cash
      ∧ (budgetOfPath L).reserve t
        = (L.eq.state t).stocks.reserve)
    ∧ (∀ T : ℕ,
        (L.eq.state T).stocks.cash
            + ∑ t ∈ Finset.range T,
                ((ESCBookBudgetDynamics.budgetLinesOf
                    (L.ψ t) (L.q t)).inputCost
                  + (ESCBookBudgetDynamics.budgetLinesOf
                      (L.ψ t) (L.q t)).wages
                  + (ESCBookBudgetDynamics.budgetLinesOf
                      (L.ψ t) (L.q t)).maintenance
                  + (ESCBookBudgetDynamics.budgetLinesOf
                      (L.ψ t) (L.q t)).capex
                  + (ESCBookBudgetDynamics.budgetLinesOf
                      (L.ψ t) (L.q t)).distributions)
          = (L.eq.state 0).stocks.cash
            + ∑ t ∈ Finset.range T,
                ((ESCBookBudgetDynamics.budgetLinesOf
                    (L.ψ t) (L.q t)).receipts
                  + (ESCBookBudgetDynamics.budgetLinesOf
                      (L.ψ t) (L.q t)).resaleProceeds
                  + (ESCBookBudgetDynamics.budgetLinesOf
                      (L.ψ t) (L.q t)).financeIn))
    ∧ (∀ i : I, TransversalityNoBubble.HouseholdTVC
        L.par L.menu L.b L.eq i)
    ∧ (∀ i : I, FiatNoBubble.TVC
        (TransversalityNoBubble.sdfOf L.par i)
        (TransversalityNoBubble.claimPrice L.par L.menu L.b L.eq))
    ∧ (∀ T : ℕ,
        ∑ t ∈ Finset.range T, β ^ t * (budgetOfPath L).net t
          = -(L.eq.state 0).stocks.cash
            + (1 - β) * ∑ t ∈ Finset.range T,
                β ^ t * (L.eq.state (t + 1)).stocks.cash
            + β ^ T * (L.eq.state T).stocks.cash)
    ∧ ((∀ t : ℕ, |(L.eq.state t).stocks.cash| ≤ B) →
        Tendsto (fun T : ℕ =>
            β ^ T * (L.eq.state T).stocks.cash) atTop (𝓝 0)
          ∧ Tendsto (fun T : ℕ =>
              ∑ t ∈ Finset.range T,
                β ^ t * (budgetOfPath L).net t)
            atTop (𝓝 (-(L.eq.state 0).stocks.cash
              + (1 - β) * ∑' t : ℕ,
                  β ^ t * (L.eq.state (t + 1)).stocks.cash))) := by
  have htvc := TransversalityNoBubble.tvc_derived
    L.par V L.menu L.b L.eq
  refine ⟨fun t : ℕ => ⟨budget_cash_eq_stocks L t,
      budget_reserve_eq_stocks L t⟩,
    fun T : ℕ => (intertemporal_budget L T).1,
    htvc.1, htvc.2,
    fun T : ℕ => discounted_budget_identity L β T,
    fun hB => discounted_budget_limit L β B hβ0 hβ1 hB⟩

#print axioms
  IntertemporalBudgetAndTVC.intertemporal_budget_and_tvc

/-- **NEGATIVE: the budget identity alone is not TVC.**
At any `0 < β < 1` there is a Stage 1149 budget with
non-negative receipts at every date, satisfying the dated
identity by construction, whose cash stock is `β⁻¹ ^ t`:
discounted terminal cash is identically `1` and does not
vanish. The bounded-cash hypothesis in
`discounted_budget_limit` therefore cannot be dropped, and
the Stage 1254 domain, which does not bound cash above, does
not supply it. Bounded positions are the justification, as
in Stage 1272 `bubble_without_tvc`. -/
theorem budget_identity_not_tvc {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) :
    ∃ bud : ComputeFirmBudgetPath.Budget,
      (∀ t : ℕ, 0 ≤ bud.receipts t)
      ∧ (∀ t : ℕ, bud.cash t = β⁻¹ ^ t)
      ∧ (∀ t : ℕ, β ^ t * bud.cash t = 1)
      ∧ ¬ Tendsto (fun t : ℕ => β ^ t * bud.cash t) atTop
          (𝓝 0) := by
  let bud : ComputeFirmBudgetPath.Budget :=
    { receipts := fun t : ℕ => β⁻¹ ^ (t + 1) - β⁻¹ ^ t
      resaleProceeds := fun _ : ℕ => 0
      financeIn := fun _ : ℕ => 0
      inputCost := fun _ : ℕ => 0
      wages := fun _ : ℕ => 0
      maintenance := fun _ : ℕ => 0
      capex := fun _ : ℕ => 0
      distributions := fun _ : ℕ => 0
      reserveIn := fun _ : ℕ => 0
      reserveDraw := fun _ : ℕ => 0
      cash0 := 1
      reserve0 := 0 }
  have hcash : ∀ t : ℕ, bud.cash t = β⁻¹ ^ t := by
    intro t
    induction t with
    | zero => simp [bud, ComputeFirmBudgetPath.Budget.cash]
    | succ n ih =>
      have hstep := ComputeFirmBudgetPath.budget_identity
        (b := bud) n
      rw [hstep, ih]
      show β⁻¹ ^ n + (β⁻¹ ^ (n + 1) - β⁻¹ ^ n) + 0 + 0
          - 0 - 0 - 0 - 0 - 0
        = β⁻¹ ^ (n + 1)
      ring
  have hdisc : ∀ t : ℕ, β ^ t * bud.cash t = 1 := by
    intro t
    rw [hcash t, ← mul_pow, mul_inv_cancel₀ hβ0.ne', one_pow]
  refine ⟨bud, ?_, hcash, hdisc, ?_⟩
  · intro t
    show 0 ≤ β⁻¹ ^ (t + 1) - β⁻¹ ^ t
    have hinv : (1 : ℝ) ≤ β⁻¹ := by
      rw [one_le_inv₀ hβ0]
      exact hβ1.le
    have hpow : β⁻¹ ^ t ≤ β⁻¹ ^ (t + 1) := by
      rw [pow_succ]
      have hpos : 0 ≤ β⁻¹ ^ t :=
        pow_nonneg (inv_nonneg.mpr hβ0.le) t
      nlinarith [mul_le_mul_of_nonneg_left hinv hpos]
    linarith
  · intro hlim
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) :=
      Tendsto.congr (fun t : ℕ => hdisc t) hlim
    exact one_ne_zero
      (tendsto_nhds_unique tendsto_const_nhds hone)

#print axioms IntertemporalBudgetAndTVC.budget_identity_not_tvc

/-- **NEGATIVE: the cash path does not identify the lines.**
Two Stage 1149 budgets, receipts and distributions both
shifted up by one at every date in the second, have identical
cash paths and different receipts and distributions at every
date. The linkage therefore identifies the budget's stocks
with the state's stocks; it does not claim a unique line
decomposition or unique extracted witnesses. -/
theorem cash_path_not_lines :
    ∃ bud₁ bud₂ : ComputeFirmBudgetPath.Budget,
      (∀ t : ℕ, bud₁.cash t = bud₂.cash t)
      ∧ (∀ t : ℕ, bud₁.receipts t ≠ bud₂.receipts t)
      ∧ (∀ t : ℕ, bud₁.distributions t
          ≠ bud₂.distributions t) := by
  let bud₁ : ComputeFirmBudgetPath.Budget :=
    { receipts := fun _ : ℕ => 1
      resaleProceeds := fun _ : ℕ => 0
      financeIn := fun _ : ℕ => 0
      inputCost := fun _ : ℕ => 0
      wages := fun _ : ℕ => 0
      maintenance := fun _ : ℕ => 0
      capex := fun _ : ℕ => 0
      distributions := fun _ : ℕ => 1
      reserveIn := fun _ : ℕ => 0
      reserveDraw := fun _ : ℕ => 0
      cash0 := 0
      reserve0 := 0 }
  let bud₂ : ComputeFirmBudgetPath.Budget :=
    { receipts := fun _ : ℕ => 2
      resaleProceeds := fun _ : ℕ => 0
      financeIn := fun _ : ℕ => 0
      inputCost := fun _ : ℕ => 0
      wages := fun _ : ℕ => 0
      maintenance := fun _ : ℕ => 0
      capex := fun _ : ℕ => 0
      distributions := fun _ : ℕ => 2
      reserveIn := fun _ : ℕ => 0
      reserveDraw := fun _ : ℕ => 0
      cash0 := 0
      reserve0 := 0 }
  have hcash : ∀ (bud : ComputeFirmBudgetPath.Budget) (_a : ℝ),
      bud.cash0 = 0 →
      (∀ t : ℕ, bud.net t = 0) →
      ∀ t : ℕ, bud.cash t = 0 := by
    intro bud a h0 hnet t
    unfold ComputeFirmBudgetPath.Budget.cash
    rw [h0, Finset.sum_eq_zero (fun s _ => hnet s)]
    ring
  refine ⟨bud₁, bud₂, fun t : ℕ => ?_, fun t : ℕ => ?_,
    fun t : ℕ => ?_⟩
  · rw [hcash bud₁ 1 rfl (fun t : ℕ => by
        show (1 : ℝ) + 0 + 0 - 0 - 0 - 0 - 0 - 1 = 0
        ring) t,
      hcash bud₂ 2 rfl (fun t : ℕ => by
        show (2 : ℝ) + 0 + 0 - 0 - 0 - 0 - 0 - 2 = 0
        ring) t]
  · show (1 : ℝ) ≠ 2
    norm_num
  · show (1 : ℝ) ≠ 2
    norm_num

#print axioms IntertemporalBudgetAndTVC.cash_path_not_lines

/-- **Non-vacuity witness.** The Stage 1271 witness infinite
equilibrium is linked by `linked_of_infinite`: its budget
cash and reserve equal its dated stocks at every date, the
intertemporal budget identity holds at every horizon, and
Stage 1272 household and claim TVC hold there. The headline
hypotheses are therefore satisfiable, not vacuous. -/
theorem intertemporal_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (L : LinkedBudgetPath (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit)),
      L.par = par ∧ L.menu = menu ∧ L.b = b ∧
      (∀ t : ℕ, (budgetOfPath L).cash t
          = (L.eq.state t).stocks.cash
        ∧ (budgetOfPath L).reserve t
          = (L.eq.state t).stocks.reserve)
      ∧ (∀ T : ℕ,
          (L.eq.state T).stocks.cash
              + ∑ t ∈ Finset.range T,
                  ((ESCBookBudgetDynamics.budgetLinesOf
                      (L.ψ t) (L.q t)).inputCost
                    + (ESCBookBudgetDynamics.budgetLinesOf
                        (L.ψ t) (L.q t)).wages
                    + (ESCBookBudgetDynamics.budgetLinesOf
                        (L.ψ t) (L.q t)).maintenance
                    + (ESCBookBudgetDynamics.budgetLinesOf
                        (L.ψ t) (L.q t)).capex
                    + (ESCBookBudgetDynamics.budgetLinesOf
                        (L.ψ t) (L.q t)).distributions)
            = (L.eq.state 0).stocks.cash
              + ∑ t ∈ Finset.range T,
                  ((ESCBookBudgetDynamics.budgetLinesOf
                      (L.ψ t) (L.q t)).receipts
                    + (ESCBookBudgetDynamics.budgetLinesOf
                        (L.ψ t) (L.q t)).resaleProceeds
                    + (ESCBookBudgetDynamics.budgetLinesOf
                        (L.ψ t) (L.q t)).financeIn))
      ∧ (∀ i : Fin 1, TransversalityNoBubble.HouseholdTVC
          L.par L.menu L.b L.eq i)
      ∧ (∀ i : Fin 1, FiatNoBubble.TVC
          (TransversalityNoBubble.sdfOf L.par i)
          (TransversalityNoBubble.claimPrice
            L.par L.menu L.b L.eq)) := by
  obtain ⟨par, V, menu, b, -, -, -, -, -, -, -, ⟨inf, -, -⟩,
    -, -⟩ :=
    FiniteToInfinite.finite_to_infinite_witness
  obtain ⟨L, hpar, hmenu, hb, -⟩ :=
    linked_of_infinite (I := Fin 1) (κ := Fin 1) (J := Fin 1)
      (P := Unit) par menu b inf
  have hV : ParamsValid L.par := by
    rw [hpar]
    exact V
  have hhead := intertemporal_budget_and_tvc
    (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Unit)
    L hV (1 / 2) 1 (by norm_num) (by norm_num)
  exact ⟨par, V, menu, b, L, hpar, hmenu, hb, hhead.1,
    hhead.2.1, hhead.2.2.1, hhead.2.2.2.1⟩

#print axioms IntertemporalBudgetAndTVC.intertemporal_witness

end IntertemporalBudgetAndTVC

end
