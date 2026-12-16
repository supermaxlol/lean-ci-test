/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import JointFailure
import LabourConverge

/-!
# Subsystem solutions need not compose (Stage 1626)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 41,
Stage 1626: `SubsystemSolutionsNeedNotCompose`. This is a separate
draft in `drafts-1617-1666/`; it is not integrated into the formal
library and not published. It is the NEGATIVE capstone of Gate A:
household, firm and issuance solutions can each exist, uniquely, for
every supplied input, and pairwise, with no common fixed point.
Stage 1625 is dropped as a duplicate and is not created here.

**The concrete economy.** Three two-regime coordinates, each `Bool`
(`false` is the low regime, `true` the high regime):

* `a`, the household ownership action: uptake of newly issued
  ownership units;
* `p`, the price regime at which units are offered;
* `q`, the issuance regime: the regime in which new units are in
  fact issued to finance investment.

The three subsystem consistency conditions are

* household: `a = householdAction p`, where
  `householdAction p = !p` -- the household takes up units exactly
  in the opposite regime from the offer price, buying only when the
  price regime is low;
* firm: `p = firmPrice q`, where `firmPrice q = q` -- the firm
  offers units at the price regime set by the issuance terms under
  which its investment is financed;
* issuance: `q = issuanceUnits a`, where `issuanceUnits a = a` --
  issuance in fact occurs in the regime of household uptake, since
  issued units finance investment only when households take them up.

A common fixed point is a triple `(a, p, q)` satisfying all three
conditions at once: the same action, price and issuance regime
clearing the household, firm and issuance subsystems simultaneously.
This is the finite form of the joint consistency the later
milestones must prove; it is not a scalar feasibility gap, since
each condition is a subsystem solution condition and the failure is
exactly that the three solution conditions have no common point.

**Results.**

* `household_solvable`, `firm_solvable`, `issuance_solvable`: each
  subsystem has a unique solution for every supplied input. Solved
  separately, at supplied prices, supplied issuance terms or
  supplied uptake, every subsystem is perfectly well behaved.
* `pairwise_compatible`: any two of the three conditions are jointly
  satisfiable, at explicit triples. The obstruction is genuinely
  three-way, not a pairwise inconsistency that a subsystem audit
  would catch.
* `no_common_fixed_point_NEGATIVE`: no triple satisfies all three
  conditions, since together they force `a = !a`.
* `subsystem_solutions_need_not_compose_NEGATIVE`, the headline:
  subsystem existence and uniqueness for every supplied input,
  pairwise compatibility, and no common fixed point, composed in
  one statement with the landed ancestor
  `JointFailure.no_eq_joint` (Stage 698): in the concrete
  joint-failure economy below, where the single project's payoff is
  zero in the single state, there is no period equilibrium at any
  prices and holdings. The ancestor is the same phenomenon in the
  landed base -- a joint condition failing although the subsystem
  objects are all defined -- and the headline derives that leg from
  it rather than restating it.
* `stationary_share_obstruction_concrete`: the numeric instance of
  the same boundary in the Stage 1024 economy's parameters. At
  `α = β = δ = 1 / 2` the stationary saving share pinned by
  household choice is `LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2)
  = 1 / 6`, while stationary capital replacement at capital-output
  ratio `1` requires saving share `δ * 1 = 1 / 2`. No stationary
  joint equilibrium at that ratio satisfies both, although each
  subsystem trajectory exists on its own. This is stated as a
  numeric obstruction only; the stationary pinning theorem itself
  is Stage 1106 and is not re-derived here.

**Supplied-vs-derived table.**

| Quantity | Status in this stage |
|---|---|
| Household, firm, issuance subsystem maps | Supplied as the concrete economy's rules |
| Subsystem solution at each supplied input | Derived: existence and uniqueness proved |
| Pairwise joint solutions | Derived: explicit triples |
| Common fixed point `(a, p, q)` | Derived NEGATIVE: none exists |
| Joint-failure payoff table (zero payoff) | Supplied concrete instance |
| No period equilibrium in that instance | Derived from `JointFailure.no_eq_joint` |
| Parameters `α = β = δ = 1 / 2`, ratio `K / Y = 1` | Supplied stated numbers |
| Stationary share `1 / 6` versus replacement share `1 / 2` | Derived arithmetic from `LabourConverge.sstar` |
| Saving share, fractions, incomes in a joint equilibrium | Not derived; the point is that no joint object exists here to derive them at |

**Status: NEGATIVE, proved as stated.** The claim proved is the
negative one: subsystem solvability, even with uniqueness and
pairwise compatibility, does not imply a common fixed point, so
composition is a fixed-point theorem and not a conjunction of
subsystem theorems. Nothing here shows the joint equilibrium of
the later milestones fails under their stated hypotheses; the
example has no continuity, convexity or contraction structure for
a fixed-point theorem to use, and naming that missing structure
is the content of Gate A.

**Not claimed.** No failure of equilibrium in the Stage 1024
economy under the hypotheses of Stages 1627--1656, no re-derivation
of Stage 1106 stationary pinning, no claim about measured economies,
and no uniqueness or existence statement for any subsystem beyond
the concrete rules above.
-/

namespace SubsystemSolutionsNeedNotCompose

/-- Household ownership action at a supplied price regime: uptake
exactly in the opposite regime from the offer price. -/
def householdAction (p : Bool) : Bool := !p

/-- Firm offer-price regime at supplied issuance terms: the price
regime is the issuance regime under which investment is financed. -/
def firmPrice (q : Bool) : Bool := q

/-- Issuance regime at supplied household uptake: units are issued
in the regime in which households take them up. -/
def issuanceUnits (a : Bool) : Bool := a

/-- A common fixed point of the three subsystems: one action, price
and issuance regime satisfying the household, firm and issuance
consistency conditions simultaneously. -/
def CommonFixedPoint (a p q : Bool) : Prop :=
  a = householdAction p ∧ p = firmPrice q ∧ q = issuanceUnits a

/-- The household subsystem is uniquely solvable at every supplied
price regime. -/
theorem household_solvable (p : Bool) :
    ∃! a : Bool, a = householdAction p := by
  refine ⟨householdAction p, rfl, ?_⟩
  intro y hy
  exact hy

/-- The firm subsystem is uniquely solvable at every supplied
issuance regime. -/
theorem firm_solvable (q : Bool) :
    ∃! p : Bool, p = firmPrice q := by
  refine ⟨firmPrice q, rfl, ?_⟩
  intro y hy
  exact hy

/-- The issuance subsystem is uniquely solvable at every supplied
household uptake regime. -/
theorem issuance_solvable (a : Bool) :
    ∃! q : Bool, q = issuanceUnits a := by
  refine ⟨issuanceUnits a, rfl, ?_⟩
  intro y hy
  exact hy

/-- Any two of the three subsystem conditions are jointly
satisfiable, at explicit triples: household with firm at
`(a, p, q) = (true, false, false)`, household with issuance at
`(true, false, true)`, and firm with issuance at
`(true, true, true)`. The obstruction to a common fixed point is
three-way; no pairwise audit of the subsystems detects it. -/
theorem pairwise_compatible :
    (true = householdAction false ∧ false = firmPrice false) ∧
    (true = householdAction false ∧ true = issuanceUnits true) ∧
    (true = firmPrice true ∧ true = issuanceUnits true) := by
  unfold householdAction firmPrice issuanceUnits
  decide

/-- NEGATIVE: the three subsystem conditions have no common fixed
point. Together they force the household action to equal its own
negation: uptake is opposite the price regime, the price regime is
the issuance regime, and the issuance regime is the uptake regime. -/
theorem no_common_fixed_point_NEGATIVE :
    ¬ ∃ a p q : Bool, CommonFixedPoint a p q := by
  rintro ⟨a, p, q, hhousehold, hfirm, hissuance⟩
  have hself : a = !a := by
    calc a = householdAction p := hhousehold
      _ = !p := rfl
      _ = !q := by
        unfold firmPrice at hfirm
        rw [hfirm]
      _ = !a := by
        unfold issuanceUnits at hissuance
        rw [hissuance]
  cases a <;> simp at hself

/-- The single project's payoff in the concrete joint-failure
economy: zero in the single state. -/
def zeroPayoff (_s : Unit) (_j : Fin 1) : ℝ := 0

/-- A zero vector on the single project, for the joint-failure
instance's project quantities and prices. -/
def zeroProject (_j : Fin 1) : ℝ := 0

/-- Zero beliefs of the single household over the single state, for
the joint-failure instance. -/
def zeroBelief (_h : Unit) (_s : Unit) : ℝ := 0

/-- Zero saving of the single household, for the joint-failure
instance. -/
def zeroSaving (_h : Unit) : ℝ := 0

/-- **Headline NEGATIVE capstone.** Each of the household, firm and
issuance subsystems is uniquely solvable for every supplied input
and any two subsystem conditions are jointly satisfiable, yet the
three conditions have no common fixed point; and in the concrete
joint-failure economy -- one household, one state, one project
paying zero in that state -- there is no period equilibrium at any
prices and holdings, by the landed ancestor
`JointFailure.no_eq_joint`. Subsystem existence, subsystem
uniqueness and pairwise compatibility therefore do not compose
into a joint equilibrium: composition needs the fixed-point
structure the later milestones must supply. -/
theorem subsystem_solutions_need_not_compose_NEGATIVE :
    (∀ p : Bool, ∃! a : Bool, a = householdAction p) ∧
    (∀ q : Bool, ∃! p : Bool, p = firmPrice q) ∧
    (∀ a : Bool, ∃! q : Bool, q = issuanceUnits a) ∧
    ((true = householdAction false ∧ false = firmPrice false) ∧
      (true = householdAction false
        ∧ true = issuanceUnits true) ∧
      (true = firmPrice true ∧ true = issuanceUnits true)) ∧
    (¬ ∃ a p q : Bool, CommonFixedPoint a p q) ∧
    ∀ (prices : Fin 1 → ℝ) (holdings : Unit → Fin 1 → ℝ),
      ¬ OverlapHeteroExistence.SelEq zeroProject zeroProject
          zeroProject zeroBelief zeroPayoff zeroSaving prices
          holdings := by
  refine ⟨household_solvable, firm_solvable, issuance_solvable,
    pairwise_compatible, no_common_fixed_point_NEGATIVE, ?_⟩
  intro prices holdings
  exact JointFailure.no_eq_joint (s := ()) (fun _j => rfl)
    prices holdings

/-- The numeric stationary obstruction at stated parameters: at
`α = β = δ = 1 / 2` the stationary saving share is
`LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2) = 1 / 6`, while
stationary capital replacement at capital-output ratio `1`
requires saving share `(1 / 2) * 1 = 1 / 2`, and `1 / 6 ≠ 1 / 2`.
Household-consistent stationarity and replacement-consistent
stationarity are each satisfiable on their own; at this ratio they
have no common stationary state. -/
theorem stationary_share_obstruction_concrete :
    LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2) = 1 / 6 ∧
    (1 / 2 : ℝ) * 1 = 1 / 2 ∧
    LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2)
      ≠ (1 / 2 : ℝ) * 1 := by
  unfold LabourConverge.sstar
  norm_num

/-- Non-vacuity witness at stated regimes: the household takes up
units at the low price regime and not at the high one, the firm
offers at the issuance regime, issuance follows uptake, and each
subsystem solution at these inputs is the stated regime. The
subsystem conditions in the headline are therefore concrete and
satisfiable individually, not vacuous. -/
theorem witness_concrete :
    householdAction false = true ∧ householdAction true = false ∧
    firmPrice true = true ∧ issuanceUnits true = true ∧
    (∃! a : Bool, a = householdAction false) ∧
    (∃! p : Bool, p = firmPrice true) ∧
    (∃! q : Bool, q = issuanceUnits true) := by
  refine ⟨rfl, rfl, rfl, rfl, household_solvable false,
    firm_solvable true, issuance_solvable true⟩

end SubsystemSolutionsNeedNotCompose

#print axioms SubsystemSolutionsNeedNotCompose.householdAction
#print axioms SubsystemSolutionsNeedNotCompose.firmPrice
#print axioms SubsystemSolutionsNeedNotCompose.issuanceUnits
#print axioms SubsystemSolutionsNeedNotCompose.CommonFixedPoint
#print axioms SubsystemSolutionsNeedNotCompose.household_solvable
#print axioms SubsystemSolutionsNeedNotCompose.firm_solvable
#print axioms SubsystemSolutionsNeedNotCompose.issuance_solvable
#print axioms SubsystemSolutionsNeedNotCompose.pairwise_compatible
#print axioms SubsystemSolutionsNeedNotCompose.no_common_fixed_point_NEGATIVE
#print axioms SubsystemSolutionsNeedNotCompose.zeroPayoff
#print axioms SubsystemSolutionsNeedNotCompose.zeroProject
#print axioms SubsystemSolutionsNeedNotCompose.zeroBelief
#print axioms SubsystemSolutionsNeedNotCompose.zeroSaving
#print axioms SubsystemSolutionsNeedNotCompose.subsystem_solutions_need_not_compose_NEGATIVE
#print axioms SubsystemSolutionsNeedNotCompose.stationary_share_obstruction_concrete
#print axioms SubsystemSolutionsNeedNotCompose.witness_concrete
