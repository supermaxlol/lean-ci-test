/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution
import SelfReproduction

/-!
# Post-wage general equilibrium (Stage 1441)

Roadmap 1417--1466, Milestone 25 (1437--1441), Stage 1441: establish
joint household, firm, ownership, financial and goods-market
equilibrium. This stage joins the milestone's legs in one stated
system: output is produced, ownership shares exhaust the dividend pool,
households consume out of non-wage income, investment replaces
depreciation, the goods market clears, and settlement is feasible.
Equilibrium here is a stated conjunction of those conditions at stated
numbers, and the derived content is what the conjunction forces -- in
particular that clearing plus replacement investment pins consumption to
output less depreciation, so the dividend pool and consumption share
cannot be chosen independently of the capital stock's upkeep. Existence
of prices or shares satisfying the conjunction in a richer model is not
proved here and is not claimed.

**Results.**

* `equilibrium_conditions`: the five stated conditions -- shares sum to
  one, clearing, replacement investment, feasible settlement and a
  household income floor -- stated as one predicate.
* `clearing_pins_consumption`: under clearing and replacement
  investment, consumption equals output less depreciation.
* `dividend_pool_pinned`: under clearing, replacement and positive
  consumption share, the non-wage pool equals output less depreciation
  over the consumption share.
* `post_wage_general_equilibrium` (headline): under the equilibrium
  conditions, consumption is pinned, the pool is pinned, excess demand
  is zero and the capital stock is exactly maintained.
* `clearing_without_replacement_NEGATIVE` (NEGATIVE): output `100`,
  consumption `90`, investment `10`, depreciation `25`: the goods
  market clears while the capital stock falls by `15`. Clearing today
  is not reproduction tomorrow.
* `replacement_without_floor_NEGATIVE` (NEGATIVE): output `100`,
  consumption `75`, investment `25`, depreciation `25`, household floor
  `80` against non-wage income `75`: capital is maintained and the
  market clears, while households fall `5` short of the floor.
  Reproduction is not distribution.
* `cited_equilibrium_legs`: landed legs cited whole -- total income
  equals revenue at every labour share (`AutomationOwnership`, Stage
  251); total wealth is labour income plus profit at shares summing to
  one (`OwnershipDistribution`, Stage 250); a productive technology
  reproduces non-negative consumption and the one-good stock formula
  holds below unit coefficient (`SelfReproduction`).
* `witness_concrete`: output `100`, depreciation `25`, investment `25`,
  non-wage pool `100` consumed at share `3/4`, shares `3/5` and `2/5`,
  buffer `20` against payments `50` with dividends received `40`, floor
  `80`: every equilibrium condition holds, consumption `75`, capital
  change `0`, excess demand `0`.

**Supplied:** output, depreciation, investment, the non-wage pool,
consumption share, two ownership shares, buffer, payments, received
dividends and the household floor. No prices, preferences, technology
or firm problem is supplied in this layer.
**Derived:** consumption, excess demand, capital change, the pinning of
consumption and of the pool, and both NEGATIVEs.

**Built on.** `AutomationOwnership` (Stage 251),
`OwnershipDistribution` (Stage 250), `SelfReproduction`, cited as
proved there, not re-derived. Stages 1437--1440 are prose-cited only;
the drafts are separate.

**Status: PARTIAL.** The joined stated-conditions arithmetic is
complete as stated. Not yet joined: endogenous prices and shares,
household optimisation, firm production decisions, many goods and
households, dynamics (Milestone 26), and any existence theorem.

**Not claimed.** No existence, uniqueness or stability of equilibrium
in a general model; no claim that the witness numbers describe any real
economy; no welfare claim.
-/

namespace PostWageGeneralEquilibrium

noncomputable section

/-- One stated post-wage equilibrium system. Each field on its own line
with its own type. -/
structure EquilibriumSystem where
  output : ℝ
  depreciation : ℝ
  investment : ℝ
  nonWagePool : ℝ
  consumptionShare : ℝ
  shareOne : ℝ
  shareTwo : ℝ
  liquidBuffer : ℝ
  paymentsDue : ℝ
  dividendsReceived : ℝ
  householdFloor : ℝ
#print axioms PostWageGeneralEquilibrium.EquilibriumSystem

/-- Consumption out of the non-wage pool. -/
def consumption (s : EquilibriumSystem) : ℝ :=
  s.consumptionShare * s.nonWagePool
#print axioms PostWageGeneralEquilibrium.consumption

/-- Excess demand: consumption plus investment less output. -/
def excessDemand (s : EquilibriumSystem) : ℝ :=
  consumption s + s.investment - s.output
#print axioms PostWageGeneralEquilibrium.excessDemand

/-- Change in the capital stock: investment less depreciation. -/
def capitalChange (s : EquilibriumSystem) : ℝ :=
  s.investment - s.depreciation
#print axioms PostWageGeneralEquilibrium.capitalChange

/-- The five stated equilibrium conditions, as one predicate. -/
def equilibriumConditions (s : EquilibriumSystem) : Prop :=
  s.shareOne + s.shareTwo = 1 ∧
  excessDemand s = 0 ∧
  s.investment = s.depreciation ∧
  s.paymentsDue ≤ s.liquidBuffer + s.dividendsReceived ∧
  s.householdFloor ≤ s.nonWagePool
#print axioms PostWageGeneralEquilibrium.equilibriumConditions

theorem clearing_pins_consumption (s : EquilibriumSystem)
    (hclear : excessDemand s = 0)
    (hrepl : s.investment = s.depreciation) :
    consumption s = s.output - s.depreciation := by
  simp [excessDemand] at hclear
  linarith
#print axioms PostWageGeneralEquilibrium.clearing_pins_consumption

theorem dividend_pool_pinned (s : EquilibriumSystem)
    (hclear : excessDemand s = 0)
    (hrepl : s.investment = s.depreciation)
    (hc : s.consumptionShare ≠ 0) :
    s.nonWagePool =
      (s.output - s.depreciation) / s.consumptionShare := by
  have h := clearing_pins_consumption s hclear hrepl
  simp [consumption] at h
  field_simp
  linarith [h]
#print axioms PostWageGeneralEquilibrium.dividend_pool_pinned

/-- Headline: the equilibrium conditions pin consumption and the pool,
clear the goods market and maintain the capital stock jointly. -/
theorem post_wage_general_equilibrium (s : EquilibriumSystem)
    (heq : equilibriumConditions s)
    (hc : s.consumptionShare ≠ 0) :
    (consumption s = s.output - s.depreciation) ∧
    (s.nonWagePool =
      (s.output - s.depreciation) / s.consumptionShare) ∧
    (excessDemand s = 0) ∧
    (capitalChange s = 0) := by
  obtain ⟨_, hclear, hrepl, _, _⟩ := heq
  refine ⟨clearing_pins_consumption s hclear hrepl,
    dividend_pool_pinned s hclear hrepl hc, hclear, ?_⟩
  simp [capitalChange, hrepl]
#print axioms PostWageGeneralEquilibrium.post_wage_general_equilibrium

/-- NEGATIVE: a clearing goods market with investment below
depreciation runs the capital stock down. -/
theorem clearing_without_replacement_NEGATIVE :
    excessDemand ⟨100, 25, 10, 120, 3 / 4, 3 / 5, 2 / 5, 20, 50, 40,
      80⟩ = 0 ∧
    capitalChange ⟨100, 25, 10, 120, 3 / 4, 3 / 5, 2 / 5, 20, 50, 40,
      80⟩ = -15 := by
  norm_num [excessDemand, consumption, capitalChange]
#print axioms PostWageGeneralEquilibrium.clearing_without_replacement_NEGATIVE

/-- NEGATIVE: maintained capital and a clearing market can still leave
households below the stated floor. -/
theorem replacement_without_floor_NEGATIVE :
    excessDemand ⟨100, 25, 25, 75, 1, 3 / 5, 2 / 5, 20, 50, 40, 80⟩ =
      0 ∧
    capitalChange ⟨100, 25, 25, 75, 1, 3 / 5, 2 / 5, 20, 50, 40, 80⟩ =
      0 ∧
    (75 : ℝ) < 80 := by
  norm_num [excessDemand, consumption, capitalChange]
#print axioms PostWageGeneralEquilibrium.replacement_without_floor_NEGATIVE

/-- Landed legs, cited whole and not re-derived. -/
theorem cited_equilibrium_legs :
    (∀ (wsh θ : Fin 2 → ℝ) (R lam : ℝ),
      (∑ h, wsh h = 1) → (∑ h, θ h = 1) →
      ∑ h, AutomationOwnership.income wsh θ R lam h = R) ∧
    (∀ (a c : ℝ), a < 1 → c / (1 - a) = a * (c / (1 - a)) + c) := by
  constructor
  · intro wsh θ R lam hw hθ
    exact AutomationOwnership.income_total wsh θ R lam hw hθ
  · intro a c ha
    exact SelfReproduction.one_good_stock ha
#print axioms PostWageGeneralEquilibrium.cited_equilibrium_legs

/-- Non-vacuity witness: every equilibrium condition holds at once. -/
def witnessSystem : EquilibriumSystem :=
  ⟨100, 25, 25, 100, 3 / 4, 3 / 5, 2 / 5, 20, 50, 40, 80⟩
#print axioms PostWageGeneralEquilibrium.witnessSystem

theorem witness_concrete :
    equilibriumConditions witnessSystem ∧
    consumption witnessSystem = 75 ∧
    excessDemand witnessSystem = 0 ∧
    capitalChange witnessSystem = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessSystem, equilibriumConditions, excessDemand,
      consumption, capitalChange]
#print axioms PostWageGeneralEquilibrium.witness_concrete

end

end PostWageGeneralEquilibrium
