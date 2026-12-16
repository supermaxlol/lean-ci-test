/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import FiniteHorizonEndogenousExistence

/-!
# Post-wage finite equilibrium (Stage 1431)

Roadmap 1417--1466, Milestone 23 (1427--1431), Stage 1431: assemble
autonomous production (supplied profit), ownership-based income,
household demand and market clearing in one finite economy. This is
the Milestone 23 stopping point, stated honestly: clearing is proved
at supplied prices with supply defined as aggregate demand; existence
of clearing prices is not proved here.

**Results.**

* `aggregate_expenditure_eq_profit`: total household expenditure at
  zero labour income equals profit exactly when shares sum to one.
* `clearing_at_supplied_prices`: with supply set to aggregate demand,
  every goods market clears at the supplied prices.
* `household_budget`: each household's expenditure equals its
  ownership share of profit.
* `zero_profit_zero_demand_NEGATIVE` (NEGATIVE): zero profit gives
  zero aggregate demand for every good however ownership is spread;
  claims on nothing are nothing.
* `assetless_household_excluded_NEGATIVE` (NEGATIVE): an assetless
  household demands nothing even in a clearing economy with positive
  profit; clearing does not imply inclusion.
* `witness_concrete`: shares `1/4`, `3/4`, profit `100`, one good at
  price `1`: demands `25` and `75`, total expenditure `100`.

**Supplied:** shares, profit, taste weights, prices, supply (defined
as aggregate demand for the clearing statement).
**Derived:** aggregate expenditure identity, clearing, household
budgets, both NEGATIVEs and the witness arithmetic.

**Built on.** `OwnershipDistribution.cd_budget`, `total_wealth`,
`assetless_no_labour_zero` (Stage 250) and `AutomationOwnership`
(Stage 251), cited as proved there. Stages 1427--1430 are the prose
predecessors in this milestone, not imported.

**Status: PARTIAL.** A finite post-wage economy at supplied prices is
assembled and proved as stated. Not yet joined: price existence,
production deriving profit (Milestones 21--22), dynamics and capital
reproduction, money and settlement.

**Not claimed.** No claim that clearing prices exist, that profit is
produced autonomously, or that clearing includes every household.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`FiniteHorizonEndogenousExistence.kernelAt_iff_exists_equilibrium`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
-/

namespace PostWageFiniteEquilibrium

noncomputable section

open Finset

variable {H S : Type*}

/-- Demand of household `h` for good `s` at zero labour income. -/
def demand (weight price : S → ℝ) (share : H → ℝ) (profit : ℝ)
    (h : H) (s : S) : ℝ :=
  OwnershipDistribution.cdDemand weight price (share h * profit) s

theorem household_budget [Fintype S] (weight price : S → ℝ) (share : H → ℝ)
    (profit : ℝ) (hp : ∀ s, price s ≠ 0) (hw : ∑ s, weight s = 1)
    (h : H) :
    ∑ s, price s * demand weight price share profit h s =
      share h * profit :=
  OwnershipDistribution.cd_budget weight price (share h * profit) hp hw

theorem aggregate_expenditure_eq_profit [Fintype H] [Fintype S] (weight price : S → ℝ)
    (share : H → ℝ) (profit : ℝ) (hp : ∀ s, price s ≠ 0)
    (hw : ∑ s, weight s = 1) (hsum : ∑ h, share h = 1) :
    ∑ h, ∑ s, price s * demand weight price share profit h s = profit := by
  simp only [household_budget weight price share profit hp hw,
    ← Finset.sum_mul, hsum, one_mul]

/-- Supply that clears at supplied prices: aggregate demand itself.
Existence of prices clearing an independently supplied quantity is
not claimed. -/
def clearingSupply [Fintype H] (weight price : S → ℝ) (share : H → ℝ)
    (profit : ℝ) (s : S) : ℝ :=
  ∑ h, demand weight price share profit h s

theorem clearing_at_supplied_prices [Fintype H] (weight price : S → ℝ)
    (share : H → ℝ) (profit : ℝ) (s : S) :
    ∑ h, demand weight price share profit h s =
      clearingSupply weight price share profit s :=
  rfl

theorem clearing_supply_value [Fintype H] [Fintype S] (weight price : S → ℝ) (share : H → ℝ)
    (profit : ℝ) (hp : ∀ s, price s ≠ 0) (hw : ∑ s, weight s = 1)
    (hsum : ∑ h, share h = 1) :
    ∑ s, price s * clearingSupply weight price share profit s = profit := by
  unfold clearingSupply
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact aggregate_expenditure_eq_profit weight price share profit hp hw hsum

/-- NEGATIVE: zero profit, zero aggregate demand, any distribution. -/
theorem zero_profit_zero_demand_NEGATIVE [Fintype H] (weight price : S → ℝ)
    (share : H → ℝ) (s : S) :
    ∑ h, demand weight price share 0 h s = 0 := by
  simp [demand, OwnershipDistribution.cdDemand]

/-- NEGATIVE: clearing with positive profit still excludes the
assetless household. -/
theorem assetless_household_excluded_NEGATIVE (weight price : S → ℝ)
    (share : H → ℝ) (profit : ℝ) (h : H) (hp : 0 < profit)
    (h0 : share h = 0) (s : S) :
    demand weight price share profit h s = 0 ∧ 0 < profit := by
  refine ⟨?_, hp⟩
  simp [demand, OwnershipDistribution.cdDemand, h0]

theorem witness_concrete :
    demand ![1] ![1] ![1 / 4, 3 / 4] 100 0 0 = 25 ∧
    demand ![1] ![1] ![1 / 4, 3 / 4] 100 1 0 = 75 ∧
    ∑ h, demand ![1] ![1] ![1 / 4, 3 / 4] 100 h 0 = 100 := by
  refine ⟨by norm_num [demand, OwnershipDistribution.cdDemand],
    by norm_num [demand, OwnershipDistribution.cdDemand], ?_⟩
  rw [Fin.sum_univ_two]
  norm_num [demand, OwnershipDistribution.cdDemand]

end


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `FiniteHorizonEndogenousExistence.kernelAt_iff_exists_equilibrium`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {I : Type*} {κ : Type*} {J : Type*}
  {P : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J),
  DynamicComputeEquilibriumState.ParamsValid par →
    ∀ (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds),
      0 < b.Kmin →
        0 ≤ b.Kcmin →
          ∀ (T : ℕ) (s : ESCBookBudgetDynamics.EndogenousState I P J),
            s ∈ FiniteHorizonEndogenousExistence.KernelAt (P := P) par menu b T ↔ ∃ eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium (P := P) par menu b T, eq.state 0 = s :=
  @FiniteHorizonEndogenousExistence.kernelAt_iff_exists_equilibrium
#print axioms PostWageFiniteEquilibrium.headline_bridge

end PostWageFiniteEquilibrium

#print axioms PostWageFiniteEquilibrium.household_budget
#print axioms PostWageFiniteEquilibrium.aggregate_expenditure_eq_profit
#print axioms PostWageFiniteEquilibrium.clearing_at_supplied_prices
#print axioms PostWageFiniteEquilibrium.clearing_supply_value
#print axioms PostWageFiniteEquilibrium.zero_profit_zero_demand_NEGATIVE
#print axioms PostWageFiniteEquilibrium.assetless_household_excluded_NEGATIVE
#print axioms PostWageFiniteEquilibrium.witness_concrete
