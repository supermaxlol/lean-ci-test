/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EconomicallyAdmissibleDomain
import ViabilityAndDomainBounds

/-!
# Joint domain compact convex (Stage 1624)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1624: `JointDomainCompactConvex`. This is a separate draft in
`drafts-1617-1666/`; it is not integrated into the formal library and
not published. Stage 1625 is dropped as a duplicate of the landed
correspondence regularity stage and is not created here.

**Question.** Earned compactness and convexity of the joint
state-action-price domain, with no truncation cap disguised as
economics.

**Results.** The headline theorem `joint_domain_compact_convex_PARTIAL`
composes four landed results in one statement, at one parameter
object, one governance menu, one set of domain bounds, one canonical
state and one endogenous state:

* `ViabilityAndDomainBounds.stock_path_bounds` (Stage 1323), through
  `stock_mem_earnedCap`: a depreciating stock with non-negative dated
  investment whose cumulative investment to every date is at most a
  stated budget `B` lies at every date in `Set.Icc 0 (x 0 + B)`. The
  cap `earnedCap (x 0) B` is therefore earned from the opening stock
  and the cumulative investment budget; it is not an assumed
  truncation number. The headline requires the two domain caps to be
  exactly these earned caps for the goods and compute stock paths.
* `ComputeFeasibleStateInvariant.feasible_nonempty_compact_convex`
  (Stage 1238): at the truncation read off the domain bounds, the
  stock/share/price projection `jointDomain` is nonempty, compact
  and convex.
* `EconomicallyAdmissibleDomain.inDomain_iff_admissible_and_caps`
  (Stage 1322): admissibility at the floors read off the bounds,
  plus the two cap clauses, is exactly invariant-domain membership
  together with cumulative solvency and hours in the endowment. The
  caps are thereby isolated as the only truncation artefacts; every
  other clause is an economic or institutional constraint.
* `InvariantDomainAndTruncation.truncation_derived` (Stage 1254):
  a domain state is feasible at the derived truncation and the price
  box is the singleton at unit cost, so the price coordinate of the
  joint domain is pinned, not boxed by a supplied interval.

The NEGATIVE `unbounded_investment_no_cap_NEGATIVE` shows the
cumulative investment budget hypothesis cannot be removed: with zero
depreciation and unit investment at every date the stock path is the
date itself and leaves every stated cap, although it satisfies the
stock recursion and non-negativity that `stock_path_bounds` assumes.
Compactness is therefore earned only relative to a cumulative
investment budget; admissibility alone, which carries floors and no
caps, does not bound either stock above. The concrete witness
`witness_concrete` checks the earned-cap lemma at stated numbers.

**Supplied-vs-derived table.**

| Quantity | Status in this stage |
|---|---|
| Parameters `par`, validity, governance menu | Supplied; composed, not derived |
| Domain bounds `b` (floors and caps) | Supplied as an object; caps must equal the earned caps below |
| Opening stocks `x 0`, `y 0` | Supplied initial state |
| Cumulative investment budgets `budgetX`, `budgetY` | Supplied hypotheses; this is the remaining supplied bound |
| Earned caps `earnedCap (x 0) budgetX`, `earnedCap (y 0) budgetY` | Derived from opening stock plus budget by `stock_path_bounds` |
| Compactness, convexity, nonemptiness of `jointDomain` | Derived by composition with Stage 1238 |
| Admissibility versus caps separation | Derived by composition with Stage 1322 |
| Price coordinate | Derived singleton at unit cost by Stage 1254; positivity of unit cost supplied |
| Saving share `s`, fractions, non-labour incomes | Not present; nothing here derives them |

**Status: PARTIAL.** The joint domain is compact and convex at caps
earned from opening stocks and cumulative investment budgets, and the
price coordinate is the derived unit-cost singleton. What is not
earned is the budget itself: no result here derives a cumulative
investment bound from reproduction, viability or household saving in
the Stage 1024 economy, and the NEGATIVE shows some such bound is
necessary. Until a later stage derives the budget from the joint
system, calling these caps fully endogenous would overclaim.

**Not claimed.** No fixed point, no equilibrium existence, no
upper hemicontinuity (Stage 1325, folded into Stage 1647), no
compactness or convexity of budget, book, governance or claims
components, no derivation of the cumulative investment budgets, and
no claim that the caps are non-binding at a solution.
-/

namespace JointDomainCompactConvex

variable {I C J P : Type*} [Fintype I] [DecidableEq I] [Fintype C]
  [Fintype J] [Nonempty I]

/-- The earned cap on a stock: opening stock plus the cumulative
investment budget. This is the bound `stock_path_bounds` delivers,
named so the headline can require the domain caps to equal it. -/
def earnedCap (opening budget : ℝ) : ℝ := opening + budget

/-- The joint stock/share/price domain at a truncation: goods stock,
compute stock, ownership shares on the landed share set, and price
in the landed price box. No new state, share or price object is
defined; this is the Stage 1238 projection, named. -/
def jointDomain (I : Type*) [Fintype I]
    (tr : ComputeFeasibleStateInvariant.Truncation) :
    Set (ℝ × ℝ × (I → ℝ) × ℝ) :=
  Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
    ×ˢ ComputeFeasibleStateInvariant.shareSet I
    ×ˢ ComputeFeasibleStateInvariant.PriceBox tr

/-- **Earned stock bound.** A depreciating stock with non-negative
dated investment and cumulative investment to every date at most
`budget` lies at every date in the earned interval
`Set.Icc 0 (earnedCap (x 0) budget)`. The upper bound is the
cumulative-investment bound of
`ViabilityAndDomainBounds.stock_path_bounds`; the budget hypothesis
is exactly what turns that dated bound into one cap for all dates. -/
theorem stock_mem_earnedCap {x inv : ℕ → ℝ} {r budget : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hstep : ∀ t : ℕ, x (t + 1) = (1 - r) * x t + inv t)
    (hx0 : 0 ≤ x 0) (hinv : ∀ t : ℕ, 0 ≤ inv t)
    (hbudget : ∀ t : ℕ, ∑ s ∈ Finset.range t, inv s ≤ budget)
    (t : ℕ) :
    x t ∈ Set.Icc 0 (earnedCap (x 0) budget) := by
  obtain ⟨hpos, -, hup⟩ :=
    ViabilityAndDomainBounds.stock_path_bounds x inv r hr0 hr1
      hstep hx0 hinv t
  refine ⟨hpos, ?_⟩
  unfold earnedCap
  linarith [hup, hbudget t]

/-- The stock path with zero depreciation and unit investment at
every date: the stock at date `t` is `t` itself. -/
def unboundedStock (t : ℕ) : ℝ := t

/-- Unit investment at every date. -/
def unitInvestment (_t : ℕ) : ℝ := 1

/-- NEGATIVE: without a cumulative investment budget there is no
earned cap. The unbounded stock path satisfies the recursion and
non-negativity hypotheses of `stock_path_bounds` at depreciation
rate zero, yet it leaves the stated cap `5` (and, by the same
argument at a later date, every finite cap). Admissibility, which
imposes floors and no caps, cannot repair this; a budget hypothesis
of the kind the headline carries is necessary, which is why the
stage is PARTIAL rather than a derivation of compactness from
admissibility alone. -/
theorem unbounded_investment_no_cap_NEGATIVE :
    (∀ t : ℕ, unboundedStock (t + 1)
        = (1 - 0) * unboundedStock t + unitInvestment t) ∧
    (∀ t : ℕ, 0 ≤ unitInvestment t) ∧
    ¬ (∀ t : ℕ, unboundedStock t ∈ Set.Icc 0 5) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold unboundedStock unitInvestment
    push_cast
    ring
  · intro t
    unfold unitInvestment
    norm_num
  · intro hcap
    have h6 := (hcap 6).2
    unfold unboundedStock at h6
    norm_num at h6

/-- **Headline (PARTIAL): compact convex joint domain at earned
caps.** At one parameter object, menu, bounds object, canonical
state and endogenous state: the joint stock/share/price domain at
the truncation read off the bounds is nonempty, compact and convex
(Stage 1238); admissibility plus the two cap clauses gives
invariant-domain membership with cumulative solvency and hours in
the endowment (Stage 1322); the endogenous state is feasible at the
derived truncation and the price box is the singleton at unit cost
(Stage 1254); and both stock paths lie at every date under the caps,
where the caps are required to equal the earned caps of the two
paths, opening stock plus cumulative investment budget (Stage 1323
through `stock_mem_earnedCap`). The cumulative budgets and the
positivity of unit cost remain supplied, as the header table
records. -/
theorem joint_domain_compact_convex_PARTIAL
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I C J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s : CanonicalEconomicState.State I P J)
    (e : ESCBookBudgetDynamics.EndogenousState I P J)
    (hadm : EconomicallyAdmissibleDomain.Admissible par menu
      (EconomicallyAdmissibleDomain.floorsOf b) s)
    (hcapK : s.K ≤ b.Kmax) (hcapKc : s.Kc ≤ b.Kcmax)
    (he : e ∈ InvariantDomainAndTruncation.InvariantStates
      par menu b)
    (hKmin0 : 0 ≤ b.Kmin) (hKcmin0 : 0 ≤ b.Kcmin)
    (hsolvpath : ∀ t : ℕ, 0 ≤ e.budget.cash0
      + ∑ u ∈ Finset.range t, e.budget.net u)
    (hunit : 0 < JointComputeFactorChoice.unitCost par.q par.a)
    {x invX y invY : ℕ → ℝ} {rX rY budgetX budgetY : ℝ}
    (hrX0 : 0 ≤ rX) (hrX1 : rX ≤ 1)
    (hstepX : ∀ t : ℕ, x (t + 1) = (1 - rX) * x t + invX t)
    (hx0 : 0 ≤ x 0) (hinvX : ∀ t : ℕ, 0 ≤ invX t)
    (hbudgetX : ∀ t : ℕ,
      ∑ u ∈ Finset.range t, invX u ≤ budgetX)
    (hrY0 : 0 ≤ rY) (hrY1 : rY ≤ 1)
    (hstepY : ∀ t : ℕ, y (t + 1) = (1 - rY) * y t + invY t)
    (hy0 : 0 ≤ y 0) (hinvY : ∀ t : ℕ, 0 ≤ invY t)
    (hbudgetY : ∀ t : ℕ,
      ∑ u ∈ Finset.range t, invY u ≤ budgetY)
    (hcapX : earnedCap (x 0) budgetX = b.Kmax)
    (hcapY : earnedCap (y 0) budgetY = b.Kcmax) :
    (jointDomain I
      (InvariantDomainAndTruncation.truncationOf par b)).Nonempty ∧
    IsCompact (jointDomain I
      (InvariantDomainAndTruncation.truncationOf par b)) ∧
    Convex ℝ (jointDomain I
      (InvariantDomainAndTruncation.truncationOf par b)) ∧
    (CanonicalEconomicState.InDomain par menu b s ∧
      (∀ t : ℕ, 0 ≤ s.budget.cash0
        + ∑ u ∈ Finset.range t, s.budget.net u) ∧
      ∀ i : I, 0 ≤ s.ℓ i ∧ s.ℓ i ≤ 1) ∧
    e.toDynamicState
      ∈ ComputeFeasibleStateInvariant.FeasibleStates par
          (InvariantDomainAndTruncation.truncationOf par b) ∧
    ComputeFeasibleStateInvariant.PriceBox
        (InvariantDomainAndTruncation.truncationOf par b)
      = {JointComputeFactorChoice.unitCost par.q par.a} ∧
    ∀ t : ℕ, x t ∈ Set.Icc 0 b.Kmax ∧ y t ∈ Set.Icc 0 b.Kcmax := by
  have hadm' := hadm
  obtain ⟨-, -, hgoods, hcapacity, -, -, -, -, -, -, -, -⟩ := hadm'
  have hKmax0 : 0 ≤ b.Kmax :=
    le_trans hKmin0 (le_trans hgoods hcapK)
  have hKcmax0 : 0 ≤ b.Kcmax :=
    le_trans hKcmin0 (le_trans hcapacity hcapKc)
  have hfeas :=
    ComputeFeasibleStateInvariant.feasible_nonempty_compact_convex
      (P := P) par V
      (InvariantDomainAndTruncation.truncationOf par b)
      hKmax0 hKcmax0 hunit (le_refl _)
  have hdom :=
    (EconomicallyAdmissibleDomain.inDomain_iff_admissible_and_caps
      par menu b s).2 ⟨hadm, hcapK, hcapKc⟩
  have htrunc :=
    InvariantDomainAndTruncation.truncation_derived par menu b e he
      hKmin0 hKcmin0 hsolvpath
  refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hdom, htrunc.1,
    htrunc.2.1, ?_⟩
  intro t
  constructor
  · have hx := stock_mem_earnedCap hrX0 hrX1 hstepX hx0 hinvX
      hbudgetX t
    rwa [hcapX] at hx
  · have hy := stock_mem_earnedCap hrY0 hrY1 hstepY hy0 hinvY
      hbudgetY t
    rwa [hcapY] at hy

/-- A constant stock path at level `2`, for the concrete witness. -/
def constantStock (_t : ℕ) : ℝ := 2

/-- Zero investment at every date, for the concrete witness. -/
def zeroInvestment (_t : ℕ) : ℝ := 0

/-- Non-vacuity witness at stated numbers: the constant stock `2`
with depreciation rate `0` and zero investment satisfies the
recursion, its cumulative investment `0` is within budget `1`, the
earned cap is `2 + 1 = 3`, and the stock lies in `Set.Icc 0 3` at
every date by `stock_mem_earnedCap`. The earned-cap hypothesis of
the headline is therefore satisfiable, not vacuous. -/
theorem witness_concrete :
    earnedCap 2 1 = 3 ∧
    ∀ t : ℕ, constantStock t ∈ Set.Icc 0 (earnedCap
      (constantStock 0) 1) := by
  constructor
  · unfold earnedCap
    norm_num
  · intro t
    exact stock_mem_earnedCap (x := constantStock)
      (inv := zeroInvestment) (r := 0)
      (budget := 1) (by norm_num) (by norm_num)
      (by
        intro u
        unfold constantStock zeroInvestment
        norm_num)
      (by
        unfold constantStock
        norm_num)
      (by
        intro u
        unfold zeroInvestment
        norm_num)
      (by
        intro u
        simp [zeroInvestment])
      t

end JointDomainCompactConvex

#print axioms JointDomainCompactConvex.earnedCap
#print axioms JointDomainCompactConvex.jointDomain
#print axioms JointDomainCompactConvex.stock_mem_earnedCap
#print axioms JointDomainCompactConvex.unboundedStock
#print axioms JointDomainCompactConvex.unitInvestment
#print axioms JointDomainCompactConvex.unbounded_investment_no_cap_NEGATIVE
#print axioms JointDomainCompactConvex.joint_domain_compact_convex_PARTIAL
#print axioms JointDomainCompactConvex.constantStock
#print axioms JointDomainCompactConvex.zeroInvestment
#print axioms JointDomainCompactConvex.witness_concrete
