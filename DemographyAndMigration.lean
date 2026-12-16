/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CohortBox
import HouseholdState
import LabourAggregate
import SelfReproduction

/-!
# Demography and migration (Stage 1375)

Roadmap 1367--1416, Milestone 12, Stage 1375: births, mortality, household formation, migration and
population transitions. The landed base carries population only as a fixed mass: household types have
a positive `mass` (`HouseholdState.Household.Valid.mass_pos`), aggregate labour supply is bounded by
total mass (`LabourAggregate.Lsup_bounds`, strictly below it in `LabourAggregate.Lsup_lt_total`),
cohort tail values are positive and shrink along the cohort (`CohortBox.T_pos`, `CohortBox.T_anti`),
and reproduction of a stock is a threshold property (`SelfReproduction.no_reproduction_one_good`,
`SelfReproduction.one_good_stock`). No landed stage lets the mass itself move: nobody is born, nobody
dies, no household forms or dissolves, and nobody migrates. This stage makes the population a state
variable with its own transition, so every later claim about reproduction of the economy has to
reproduce the people too.

The population has three age stocks: children, adults and the old. One period is one age step. Adults
give birth at `fertilityRate` births per adult; a fraction `childSurvival` of children reach
adulthood; a fraction `adultSurvival` of adults reach old age; a fraction `oldSurvival` of the old
survive another period: the three-stock Leslie transition `children' = fertilityRate * adults`,
`adults' = childSurvival * children`, `old' = adultSurvival * adults + oldSurvival * old`, chosen so
replacement, the stationary age structure, dependency and every comparative static are exact algebra.
Households form at `householdFormationRate` per adult and dissolve at `householdDissolutionRate`; net
migration is `netMigrationRate` per adult and can be negative; moving costs `migrationCost` against
the wage gain; each child costs `childRearingCost` to rear and each household carries
`fixedHouseholdCost`. No claim is made that three age stocks or constant rates describe any real
population; the point is which conclusions follow from accounting and thresholds alone.

**Results.**

* `births_and_mortality_basics`: births positive, rising with fertility and adults; survivors bounded
  by their stocks; deaths nonnegative.
* `population_accounting`: next population = current + births - deaths (closed), + net migrants
  (open), exactly; growth exactly when inflows exceed deaths.
* `replacement_threshold`: `R = fertilityRate * childSurvival` decides the next generation: below one
  strictly smaller, at one exact replacement, above one strictly larger; replacement fertility is
  `1 / childSurvival`; `R` rises with fertility and child survival.
* `generation_dynamics`: adults after `n` generations are `R ^ n` times the initial stock, shrinking
  below replacement, constant at it, growing above it.
* `stationary_age_structure`: at replacement, children `fertilityRate` per adult and old
  `adultSurvival / (1 - oldSurvival)` per adult are fixed exactly; total per adult, adult share and
  dependency there are closed forms.
* `dependency_and_support`: dependency and support ratios are exact reciprocals; dependency rises
  with child/old stocks, falls with adults; child-rearing burden per adult is
  `childRearingCost * fertilityRate`.
* `mortality_improvement`: higher child survival raises `R` and survivors, lowers deaths; higher
  adult/old survival raises the old stock. Growth first, ageing second, one parameter change.
* `fertility_decline`: lower fertility lowers births, `R`, the next generation, stationary dependency
  and the burden; crossing replacement reverses generational direction.
* `household_formation_dynamics`: steady households are formation over dissolution, a fixed point
  with gap contracting by `1 - householdDissolutionRate`; splitting fixed population into more
  households lowers average size and raises total fixed costs.
* `migration_flows`: gain is wage gap less cost, with an inaction band; two-region migration conserves
  population exactly and dilutes/concentrates capital per person at fixed stocks.
* `demographic_transition`: mortality falls first (`R` strictly above one), fertility then falls far
  enough (`R` strictly below one): two threshold crossings in a definite order.
* `capital_and_ownership_dilution`: population growth at fixed capital/shares strictly lowers both
  per person; constancy requires exact proportional stock growth.
* `population_momentum_NEGATIVE` (NEGATIVE): at `R` exactly one with a child cohort larger than the
  adult stock, next adults and births strictly exceed today's. Momentum lives in the age structure.
* `one_off_migration_NEGATIVE` (NEGATIVE): below replacement a one-off inflow raises the stock once;
  decline continues and the effect contracts by `R` per generation. Only perpetual inflow, holding
  the stock at `inflow / (1 - R)`, offsets it.
* `longevity_dependency_NEGATIVE` (NEGATIVE): higher old-age survival raises stationary old per adult
  and dependency and lowers support at fixed fertility and adults.
* `cited_demography_legs`: landed cohort tails, household mass/wealth, labour supply bounded by mass,
  and the produced-stock reproduction threshold, cited whole.
* `witness_concrete`: exact replacement at fertility `2`, child survival `1 / 2`, adult survival
  `4 / 5`, old survival `1 / 2`, stocks `200 / 100 / 160`: births = deaths = `200`, next stocks fixed
  closed, total `465` open, dependency `18 / 5`, steady households `200`, momentum, longevity and
  halving-fertility numbers all exhibited.

**Supplied:** the three-stock age structure and one-period age steps, the vital rates, household
formation and dissolution rates, the net migration rate and cost, child-rearing and fixed household
costs, and initial stocks wherever they appear.
**Derived:** births, deaths and exact population accounting, the net reproduction rate and
replacement threshold, geometric generation dynamics, the stationary age structure and dependency,
dependency/support reciprocity and the child-rearing burden, mortality and fertility comparative
statics, steady households with geometric convergence, the migration inaction band and two-region
conservation with dilution, the demographic transition as ordered threshold crossings, capital and
ownership dilution, and all three NEGATIVEs.

**Built on.** `CohortBox` (`T_pos`, `T_anti`), `HouseholdState` (`Household.Valid.mass_pos`,
`wealth_sum`, `savingMass_pos`), `LabourAggregate` (`Lsup_bounds`, `Lsup_lt_total`),
`SelfReproduction` (`no_reproduction_one_good`, `one_good_stock`: the reproduction threshold for a
produced stock, of which the net reproduction rate here is the demographic counterpart). Every cited
statement is used as proved there, not re-derived. Neighbouring Milestone 12 stages are being drafted
in parallel and are prose-cited only; nothing is imported from them.

**Status: PARTIAL.** The scalar demographic transition is complete as stated: three age stocks,
constant vital rates, household formation as a stock-flow identity, migration as a threshold decision
plus conservation. Not yet joined: endogenous fertility chosen against income, child costs and
ownership; mortality responding to income, health spending or environment; finer age structure or a
stable-age eigenvalue analysis away from replacement; two-sex matching in household formation;
migration in equilibrium against wages, housing and congestion; joining the moving population mass
to the landed general equilibrium, where masses are currently fixed; empirical calibration.

**Not claimed.** No claim that constant vital rates or three age stocks describe any real population;
no optimal fertility, migration or population policy (the NEGATIVEs are sign and threshold statements
inside the model, not policy rankings); no welfare ranking of larger against smaller populations; no
claim that migration cannot raise welfare, only that it redistributes people and dilutes fixed stocks
where they arrive; and no number about any real economy's population.
-/

namespace DemographyAndMigration

open scoped BigOperators

/-- A scalar demographic economy: `fertilityRate` births per adult, survival fractions
`childSurvival`, `adultSurvival` and `oldSurvival`, `householdFormationRate` new households per
adult, `householdDissolutionRate`, `netMigrationRate` net migrants per adult (negative for net
emigration), `migrationCost`, `childRearingCost` per child and `fixedHouseholdCost` per household.
Each field on its own line with its own type. -/
structure DemographicEconomy where
  fertilityRate : ℝ
  childSurvival : ℝ
  adultSurvival : ℝ
  oldSurvival : ℝ
  householdFormationRate : ℝ
  householdDissolutionRate : ℝ
  netMigrationRate : ℝ
  migrationCost : ℝ
  childRearingCost : ℝ
  fixedHouseholdCost : ℝ
#print axioms DemographyAndMigration.DemographicEconomy

/-- Births in one period: fertility rate times the adult stock. -/
def births (e : DemographicEconomy) (adults : ℝ) : ℝ :=
  e.fertilityRate * adults
#print axioms DemographyAndMigration.births

/-- Deaths in one period: the non-surviving part of each age stock. -/
def deaths (e : DemographicEconomy) (children : ℝ) (adults : ℝ) (old : ℝ) : ℝ :=
  (1 - e.childSurvival) * children + (1 - e.adultSurvival) * adults
    + (1 - e.oldSurvival) * old
#print axioms DemographyAndMigration.deaths

/-- Net migrants in one period: net migration rate times the adult stock. -/
def netMigrants (e : DemographicEconomy) (adults : ℝ) : ℝ :=
  e.netMigrationRate * adults
#print axioms DemographyAndMigration.netMigrants

/-- Children next period: this period's births. -/
def nextChildren (e : DemographicEconomy) (adults : ℝ) : ℝ :=
  births e adults
#print axioms DemographyAndMigration.nextChildren

/-- Adults next period in the closed economy: surviving children. -/
def nextAdults (e : DemographicEconomy) (children : ℝ) : ℝ :=
  e.childSurvival * children
#print axioms DemographyAndMigration.nextAdults

/-- Adults next period in the open economy: surviving children plus net migrants. -/
def nextAdultsOpen (e : DemographicEconomy) (children : ℝ) (adults : ℝ) : ℝ :=
  nextAdults e children + netMigrants e adults
#print axioms DemographyAndMigration.nextAdultsOpen

/-- The old next period: surviving adults plus surviving old. -/
def nextOld (e : DemographicEconomy) (adults : ℝ) (old : ℝ) : ℝ :=
  e.adultSurvival * adults + e.oldSurvival * old
#print axioms DemographyAndMigration.nextOld

/-- Total population of the three age stocks. -/
def totalPopulation (children : ℝ) (adults : ℝ) (old : ℝ) : ℝ :=
  children + adults + old
#print axioms DemographyAndMigration.totalPopulation

/-- Total population next period in the closed economy. -/
def nextPopulation (e : DemographicEconomy) (children : ℝ) (adults : ℝ) (old : ℝ) : ℝ :=
  nextChildren e adults + nextAdults e children + nextOld e adults old
#print axioms DemographyAndMigration.nextPopulation

/-- Total population next period in the open economy. -/
def nextPopulationOpen (e : DemographicEconomy) (children : ℝ) (adults : ℝ) (old : ℝ) : ℝ :=
  nextChildren e adults + nextAdultsOpen e children adults + nextOld e adults old
#print axioms DemographyAndMigration.nextPopulationOpen

/-- The net reproduction rate: adult children per adult over a generation. -/
def netReproductionRate (e : DemographicEconomy) : ℝ :=
  e.fertilityRate * e.childSurvival
#print axioms DemographyAndMigration.netReproductionRate

/-- Adults one generation on: the net reproduction rate times the stock. -/
def generationAdults (e : DemographicEconomy) (adults : ℝ) : ℝ :=
  netReproductionRate e * adults
#print axioms DemographyAndMigration.generationAdults

/-- Adults after `n` generations from `adults` adults. -/
def generationPopulation (e : DemographicEconomy) (adults : ℝ) (n : ℕ) : ℝ :=
  netReproductionRate e ^ n * adults
#print axioms DemographyAndMigration.generationPopulation

/-- Stationary old per adult: `adultSurvival / (1 - oldSurvival)`. -/
noncomputable def stationaryOldPerAdult (e : DemographicEconomy) : ℝ :=
  e.adultSurvival / (1 - e.oldSurvival)
#print axioms DemographyAndMigration.stationaryOldPerAdult

/-- Dependency ratio: children plus old per adult. -/
noncomputable def dependencyRatio (children : ℝ) (adults : ℝ) (old : ℝ) : ℝ :=
  (children + old) / adults
#print axioms DemographyAndMigration.dependencyRatio

/-- Support ratio: adults per dependent. -/
noncomputable def supportRatio (children : ℝ) (adults : ℝ) (old : ℝ) : ℝ :=
  adults / (children + old)
#print axioms DemographyAndMigration.supportRatio

/-- Stationary dependency at replacement: children per adult plus old per adult. -/
noncomputable def stationaryDependency (e : DemographicEconomy) : ℝ :=
  e.fertilityRate + stationaryOldPerAdult e
#print axioms DemographyAndMigration.stationaryDependency

/-- Households next period: undissolved plus newly formed households. -/
def nextHouseholds (e : DemographicEconomy) (households : ℝ) (adults : ℝ) : ℝ :=
  (1 - e.householdDissolutionRate) * households + e.householdFormationRate * adults
#print axioms DemographyAndMigration.nextHouseholds

/-- Steady households: formation inflow divided by the dissolution rate. -/
noncomputable def steadyHouseholds (e : DemographicEconomy) (adults : ℝ) : ℝ :=
  e.householdFormationRate * adults / e.householdDissolutionRate
#print axioms DemographyAndMigration.steadyHouseholds

/-- Average household size: population per household. -/
noncomputable def averageHouseholdSize (population : ℝ) (households : ℝ) : ℝ :=
  population / households
#print axioms DemographyAndMigration.averageHouseholdSize

/-- Total fixed household costs at a given household stock. -/
def householdFixedCosts (e : DemographicEconomy) (households : ℝ) : ℝ :=
  e.fixedHouseholdCost * households
#print axioms DemographyAndMigration.householdFixedCosts

/-- Net gain from migrating from wage `homeWage` to wage `awayWage`. -/
def migrationGain (e : DemographicEconomy) (homeWage : ℝ) (awayWage : ℝ) : ℝ :=
  awayWage - homeWage - e.migrationCost
#print axioms DemographyAndMigration.migrationGain

/-- Capital per person at a given capital stock and population. -/
noncomputable def capitalPerCapita (capital : ℝ) (population : ℝ) : ℝ :=
  capital / population
#print axioms DemographyAndMigration.capitalPerCapita

/-- Ownership shares per person at a given total of shares and population. -/
noncomputable def ownershipPerCapita (totalShares : ℝ) (population : ℝ) : ℝ :=
  totalShares / population
#print axioms DemographyAndMigration.ownershipPerCapita

/-- Child-rearing burden per adult: cost per child times births per adult. -/
def childRearingBurden (e : DemographicEconomy) : ℝ :=
  e.childRearingCost * e.fertilityRate
#print axioms DemographyAndMigration.childRearingBurden

/-- **Births and mortality basics.** Births are positive and strictly rise with the adult stock and
with fertility; survivors into adulthood and old age never exceed the stocks they come from when
survival fractions are at most one; deaths are nonnegative. People enter only through births in the
closed economy, and every outflow is bounded by the stock it leaves. -/
theorem births_and_mortality_basics {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsc : 0 < e.childSurvival) (hsc1 : e.childSurvival ≤ 1)
    (hsa1 : e.adultSurvival ≤ 1) (hso1 : e.oldSurvival ≤ 1) (hsa : 0 ≤ e.adultSurvival)
    (hso : 0 ≤ e.oldSurvival) :
    (∀ adults : ℝ, 0 < adults → 0 < births e adults) ∧
    (∀ a₁ : ℝ, ∀ a₂ : ℝ, a₁ < a₂ → births e a₁ < births e a₂) ∧
    (∀ f₂ : ℝ, e.fertilityRate < f₂ → ∀ adults : ℝ, 0 < adults →
      births e adults < births { e with fertilityRate := f₂ } adults) ∧
    (∀ children : ℝ, 0 ≤ children →
      0 ≤ nextAdults e children ∧ nextAdults e children ≤ children) ∧
    (∀ adults : ℝ, ∀ old : ℝ, 0 ≤ adults → 0 ≤ old →
      0 ≤ nextOld e adults old ∧ nextOld e adults old ≤ adults + old) ∧
    (∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ, 0 ≤ children → 0 ≤ adults → 0 ≤ old →
      0 ≤ deaths e children adults old) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro adults ha
    unfold births
    exact mul_pos hf ha
  · intro a₁ a₂ hlt
    unfold births
    exact mul_lt_mul_of_pos_left hlt hf
  · intro f₂ hlt adults ha
    show e.fertilityRate * adults < f₂ * adults
    exact mul_lt_mul_of_pos_right hlt ha
  · intro children hc
    unfold nextAdults
    constructor
    · exact mul_nonneg hsc.le hc
    · nlinarith [mul_nonneg (sub_nonneg.mpr hsc1) hc]
  · intro adults old ha ho
    unfold nextOld
    constructor
    · exact add_nonneg (mul_nonneg hsa ha) (mul_nonneg hso ho)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hsa1) ha, mul_nonneg (sub_nonneg.mpr hso1) ho]
  · intro children adults old hc ha ho
    unfold deaths
    have h1 : 0 ≤ (1 - e.childSurvival) * children := mul_nonneg (by linarith) hc
    have h2 : 0 ≤ (1 - e.adultSurvival) * adults := mul_nonneg (by linarith) ha
    have h3 : 0 ≤ (1 - e.oldSurvival) * old := mul_nonneg (by linarith) ho
    linarith
#print axioms DemographyAndMigration.births_and_mortality_basics

/-- **Population accounting.** Next population is current population plus births minus deaths in the
closed economy, and plus net migrants in the open economy, exactly. Growth holds exactly when the
inflows exceed deaths, and stationarity exactly when the flows balance. No other source or sink. -/
theorem population_accounting {e : DemographicEconomy} :
    (∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ,
      nextPopulation e children adults old
        = totalPopulation children adults old + births e adults
          - deaths e children adults old) ∧
    (∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ,
      nextPopulationOpen e children adults old
        = totalPopulation children adults old + births e adults
          - deaths e children adults old + netMigrants e adults) ∧
    (∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ,
      (totalPopulation children adults old < nextPopulation e children adults old
        ↔ deaths e children adults old < births e adults) ∧
      (nextPopulation e children adults old = totalPopulation children adults old
        ↔ births e adults = deaths e children adults old)) ∧
    (∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ,
      totalPopulation children adults old < nextPopulationOpen e children adults old
        ↔ deaths e children adults old < births e adults + netMigrants e adults) := by
  have hclosed : ∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ,
      nextPopulation e children adults old
        = totalPopulation children adults old + births e adults
          - deaths e children adults old := by
    intro children adults old
    unfold nextPopulation totalPopulation nextChildren nextAdults nextOld births deaths
    ring
  have hopen : ∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ,
      nextPopulationOpen e children adults old
        = totalPopulation children adults old + births e adults
          - deaths e children adults old + netMigrants e adults := by
    intro children adults old
    unfold nextPopulationOpen totalPopulation nextChildren nextAdultsOpen nextAdults nextOld
      births deaths netMigrants
    ring
  refine ⟨hclosed, hopen, ?_, ?_⟩
  · intro children adults old
    rw [hclosed children adults old]
    constructor
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  · intro children adults old
    rw [hopen children adults old]
    constructor <;> intro h <;> linarith
#print axioms DemographyAndMigration.population_accounting

/-- **The replacement threshold.** The net reproduction rate is the adult children each adult
produces over a generation: the two-step transition from adults through births to the next adults is
exactly `R` times the stock. Below one the next generation is strictly smaller, at one it exactly
replaces itself, above one strictly larger. Below-replacement fertility is exactly fertility below
`1 / childSurvival`, and `R` strictly rises with fertility and with child survival. -/
theorem replacement_threshold {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsc : 0 < e.childSurvival) :
    0 < netReproductionRate e ∧
    (∀ adults : ℝ, nextAdults e (nextChildren e adults) = generationAdults e adults) ∧
    (∀ adults : ℝ, 0 < adults →
      (netReproductionRate e < 1 → generationAdults e adults < adults) ∧
      (netReproductionRate e = 1 → generationAdults e adults = adults) ∧
      (1 < netReproductionRate e → adults < generationAdults e adults)) ∧
    (netReproductionRate e < 1 ↔ e.fertilityRate < 1 / e.childSurvival) ∧
    (∀ f₂ : ℝ, e.fertilityRate < f₂ →
      netReproductionRate e < netReproductionRate { e with fertilityRate := f₂ }) ∧
    (∀ s₂ : ℝ, e.childSurvival < s₂ →
      netReproductionRate e < netReproductionRate { e with childSurvival := s₂ }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold netReproductionRate
    exact mul_pos hf hsc
  · intro adults
    unfold nextAdults nextChildren births generationAdults netReproductionRate
    ring
  · intro adults ha
    unfold generationAdults
    refine ⟨?_, ?_, ?_⟩
    · intro hR
      nlinarith [mul_lt_mul_of_pos_right hR ha]
    · intro hR
      rw [hR, one_mul]
    · intro hR
      nlinarith [mul_lt_mul_of_pos_right hR ha]
  · unfold netReproductionRate
    rw [lt_div_iff₀ hsc]
  · intro f₂ hlt
    show e.fertilityRate * e.childSurvival < f₂ * e.childSurvival
    exact mul_lt_mul_of_pos_right hlt hsc
  · intro s₂ hlt
    show e.fertilityRate * e.childSurvival < e.fertilityRate * s₂
    exact mul_lt_mul_of_pos_left hlt hf
#print axioms DemographyAndMigration.replacement_threshold

/-- **Generation dynamics.** Adults after `n` generations are `R ^ n` times the initial adults, each
generation multiplies the stock by exactly `R`, the stock stays positive, below replacement every
generation is strictly smaller, above replacement strictly larger, at replacement constant. -/
theorem generation_dynamics {e : DemographicEconomy} (hR : 0 < netReproductionRate e) :
    (∀ adults : ℝ, generationPopulation e adults 0 = adults) ∧
    (∀ adults : ℝ, ∀ n : ℕ,
      generationPopulation e adults (n + 1)
        = netReproductionRate e * generationPopulation e adults n) ∧
    (∀ adults : ℝ, 0 < adults → ∀ n : ℕ, 0 < generationPopulation e adults n) ∧
    (netReproductionRate e < 1 → ∀ adults : ℝ, 0 < adults → ∀ n : ℕ,
      generationPopulation e adults (n + 1) < generationPopulation e adults n) ∧
    (1 < netReproductionRate e → ∀ adults : ℝ, 0 < adults → ∀ n : ℕ,
      generationPopulation e adults n < generationPopulation e adults (n + 1)) ∧
    (netReproductionRate e = 1 → ∀ adults : ℝ, ∀ n : ℕ,
      generationPopulation e adults n = adults) := by
  have hstep : ∀ adults : ℝ, ∀ n : ℕ,
      generationPopulation e adults (n + 1)
        = netReproductionRate e * generationPopulation e adults n := by
    intro adults n
    unfold generationPopulation
    rw [pow_succ]
    ring
  refine ⟨?_, hstep, ?_, ?_, ?_, ?_⟩
  · intro adults
    unfold generationPopulation
    simp
  · intro adults ha n
    unfold generationPopulation
    exact mul_pos (pow_pos hR n) ha
  · intro hR1 adults ha n
    rw [hstep adults n]
    have hpos : 0 < generationPopulation e adults n := by
      unfold generationPopulation
      exact mul_pos (pow_pos hR n) ha
    nlinarith [mul_lt_mul_of_pos_right hR1 hpos]
  · intro hR1 adults ha n
    rw [hstep adults n]
    have hpos : 0 < generationPopulation e adults n := by
      unfold generationPopulation
      exact mul_pos (pow_pos hR n) ha
    nlinarith [mul_lt_mul_of_pos_right hR1 hpos]
  · intro hR1 adults n
    unfold generationPopulation
    rw [hR1, one_pow, one_mul]
#print axioms DemographyAndMigration.generation_dynamics

/-- **The stationary age structure.** At exact replacement, children `fertilityRate` per adult and
old `stationaryOldPerAdult` per adult are fixed exactly by the transition; total population is
`fertilityRate + 1 + stationaryOldPerAdult` per adult, adults are the reciprocal share of the total,
and the dependency ratio at these stocks is the stationary dependency ratio. -/
theorem stationary_age_structure {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsa : 0 ≤ e.adultSurvival) (hso : e.oldSurvival < 1)
    (hR : netReproductionRate e = 1) :
    ∀ adults : ℝ, 0 < adults →
      nextChildren e adults = e.fertilityRate * adults ∧
      nextAdults e (e.fertilityRate * adults) = adults ∧
      nextOld e adults (stationaryOldPerAdult e * adults)
        = stationaryOldPerAdult e * adults ∧
      totalPopulation (e.fertilityRate * adults) adults (stationaryOldPerAdult e * adults)
        = (e.fertilityRate + 1 + stationaryOldPerAdult e) * adults ∧
      adults / totalPopulation (e.fertilityRate * adults) adults
          (stationaryOldPerAdult e * adults)
        = 1 / (e.fertilityRate + 1 + stationaryOldPerAdult e) ∧
      dependencyRatio (e.fertilityRate * adults) adults (stationaryOldPerAdult e * adults)
        = stationaryDependency e := by
  intro adults ha
  have hold_nonneg : 0 ≤ stationaryOldPerAdult e := by
    unfold stationaryOldPerAdult
    exact div_nonneg hsa (by linarith)
  have hfactor : 0 < e.fertilityRate + 1 + stationaryOldPerAdult e := by linarith
  have hscf : e.childSurvival * e.fertilityRate = 1 := by
    have h := hR
    unfold netReproductionRate at h
    linarith [h]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nextAdults
    have h : e.childSurvival * (e.fertilityRate * adults)
        = (e.childSurvival * e.fertilityRate) * adults := by ring
    rw [h, hscf, one_mul]
  · unfold nextOld stationaryOldPerAdult
    have hne : (1 : ℝ) - e.oldSurvival ≠ 0 := by linarith
    field_simp
    ring
  · unfold totalPopulation
    ring
  · have htotal : totalPopulation (e.fertilityRate * adults) adults
        (stationaryOldPerAdult e * adults)
        = (e.fertilityRate + 1 + stationaryOldPerAdult e) * adults := by
      unfold totalPopulation
      ring
    rw [htotal]
    have hne1 : adults ≠ 0 := ne_of_gt ha
    have hne2 : e.fertilityRate + 1 + stationaryOldPerAdult e ≠ 0 := ne_of_gt hfactor
    field_simp
  · unfold dependencyRatio stationaryDependency
    rw [div_eq_iff (ne_of_gt ha)]
    ring
#print axioms DemographyAndMigration.stationary_age_structure

/-- **Dependency and support.** The dependency and support ratios are exact reciprocals with product
one; dependency strictly rises with the child and old stocks and strictly falls with the adult
stock. Total child-rearing cost is the burden per adult times adults, and also cost per child times
births; the burden strictly rises with fertility when rearing a child costs anything. -/
theorem dependency_and_support {e : DemographicEconomy} (hcost : 0 < e.childRearingCost) :
    (∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ, 0 < adults → 0 < children + old →
      dependencyRatio children adults old * supportRatio children adults old = 1 ∧
      supportRatio children adults old = 1 / dependencyRatio children adults old) ∧
    (∀ c₁ : ℝ, ∀ c₂ : ℝ, ∀ adults : ℝ, ∀ old : ℝ, 0 < adults → c₁ < c₂ →
      dependencyRatio c₁ adults old < dependencyRatio c₂ adults old) ∧
    (∀ children : ℝ, ∀ adults : ℝ, ∀ o₁ : ℝ, ∀ o₂ : ℝ, 0 < adults → o₁ < o₂ →
      dependencyRatio children adults o₁ < dependencyRatio children adults o₂) ∧
    (∀ children : ℝ, ∀ old : ℝ, ∀ a₁ : ℝ, ∀ a₂ : ℝ,
      0 < children + old → 0 < a₁ → a₁ < a₂ →
      dependencyRatio children a₂ old < dependencyRatio children a₁ old) ∧
    (∀ adults : ℝ, childRearingBurden e * adults = e.childRearingCost * births e adults) ∧
    (∀ f₂ : ℝ, e.fertilityRate < f₂ →
      childRearingBurden e < childRearingBurden { e with fertilityRate := f₂ }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro children adults old ha hdep
    unfold dependencyRatio supportRatio
    have hne1 : adults ≠ 0 := ne_of_gt ha
    have hne2 : children + old ≠ 0 := ne_of_gt hdep
    constructor
    · field_simp
    · field_simp
  · intro c₁ c₂ adults old ha hlt
    unfold dependencyRatio
    rw [div_lt_div_iff₀ ha ha]
    exact mul_lt_mul_of_pos_right (by linarith) ha
  · intro children adults o₁ o₂ ha hlt
    unfold dependencyRatio
    rw [div_lt_div_iff₀ ha ha]
    exact mul_lt_mul_of_pos_right (by linarith) ha
  · intro children old a₁ a₂ hdep ha₁ hlt
    unfold dependencyRatio
    rw [div_lt_div_iff₀ (by linarith) ha₁]
    exact mul_lt_mul_of_pos_left hlt hdep
  · intro adults
    unfold childRearingBurden births
    ring
  · intro f₂ hlt
    show e.childRearingCost * e.fertilityRate < e.childRearingCost * f₂
    exact mul_lt_mul_of_pos_left hlt hcost
#print axioms DemographyAndMigration.dependency_and_support

/-- **Mortality improvement.** Higher child survival strictly raises the net reproduction rate and
survivors into adulthood and strictly lowers deaths; higher adult survival strictly raises the old
stock; higher old survival below one strictly raises stationary old per adult. Falling mortality
arrives in two waves: more reaching adulthood first, more accumulating in old age after. -/
theorem mortality_improvement {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsa : 0 < e.adultSurvival) :
    (∀ s₂ : ℝ, e.childSurvival < s₂ →
      netReproductionRate e < netReproductionRate { e with childSurvival := s₂ }) ∧
    (∀ s₂ : ℝ, e.childSurvival < s₂ → ∀ children : ℝ, 0 < children →
      nextAdults e children < nextAdults { e with childSurvival := s₂ } children) ∧
    (∀ s₂ : ℝ, e.childSurvival < s₂ → ∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ,
      0 < children →
      deaths { e with childSurvival := s₂ } children adults old
        < deaths e children adults old) ∧
    (∀ s₂ : ℝ, e.adultSurvival < s₂ → ∀ adults : ℝ, ∀ old : ℝ, 0 < adults →
      nextOld e adults old < nextOld { e with adultSurvival := s₂ } adults old) ∧
    (∀ s₂ : ℝ, e.oldSurvival < s₂ → s₂ < 1 →
      stationaryOldPerAdult e < stationaryOldPerAdult { e with oldSurvival := s₂ }) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s₂ hlt
    show e.fertilityRate * e.childSurvival < e.fertilityRate * s₂
    exact mul_lt_mul_of_pos_left hlt hf
  · intro s₂ hlt children hc
    show e.childSurvival * children < s₂ * children
    exact mul_lt_mul_of_pos_right hlt hc
  · intro s₂ hlt children adults old hc
    show (1 - s₂) * children + (1 - e.adultSurvival) * adults + (1 - e.oldSurvival) * old
      < (1 - e.childSurvival) * children + (1 - e.adultSurvival) * adults
        + (1 - e.oldSurvival) * old
    nlinarith [mul_lt_mul_of_pos_right hlt hc]
  · intro s₂ hlt adults old ha
    show e.adultSurvival * adults + e.oldSurvival * old
      < s₂ * adults + e.oldSurvival * old
    nlinarith [mul_lt_mul_of_pos_right hlt ha]
  · intro s₂ hlt hs₂
    show e.adultSurvival / (1 - e.oldSurvival) < e.adultSurvival / (1 - s₂)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    exact mul_lt_mul_of_pos_left (by linarith) hsa
#print axioms DemographyAndMigration.mortality_improvement

/-- **Fertility decline.** Lower fertility strictly lowers births, the net reproduction rate, the
next generation of adults, stationary dependency and the child-rearing burden; a decline crossing
the replacement threshold reverses the generational direction. Relief now, shrinkage later. -/
theorem fertility_decline {e : DemographicEconomy}
    (hsc : 0 < e.childSurvival) (hcost : 0 < e.childRearingCost) :
    (∀ f₂ : ℝ, f₂ < e.fertilityRate → ∀ adults : ℝ, 0 < adults →
      births { e with fertilityRate := f₂ } adults < births e adults) ∧
    (∀ f₂ : ℝ, f₂ < e.fertilityRate →
      netReproductionRate { e with fertilityRate := f₂ } < netReproductionRate e) ∧
    (∀ f₂ : ℝ, f₂ < e.fertilityRate → ∀ adults : ℝ, 0 < adults →
      generationAdults { e with fertilityRate := f₂ } adults < generationAdults e adults) ∧
    (∀ f₂ : ℝ, f₂ < e.fertilityRate →
      stationaryDependency { e with fertilityRate := f₂ } < stationaryDependency e) ∧
    (∀ f₂ : ℝ, f₂ < e.fertilityRate →
      childRearingBurden { e with fertilityRate := f₂ } < childRearingBurden e) ∧
    (∀ f₂ : ℝ, f₂ * e.childSurvival < 1 → 1 < e.fertilityRate * e.childSurvival →
      ∀ adults : ℝ, 0 < adults →
      generationAdults { e with fertilityRate := f₂ } adults < adults ∧
      adults < generationAdults e adults) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f₂ hlt adults ha
    show f₂ * adults < e.fertilityRate * adults
    exact mul_lt_mul_of_pos_right hlt ha
  · intro f₂ hlt
    show f₂ * e.childSurvival < e.fertilityRate * e.childSurvival
    exact mul_lt_mul_of_pos_right hlt hsc
  · intro f₂ hlt adults ha
    show f₂ * e.childSurvival * adults < e.fertilityRate * e.childSurvival * adults
    have h1 : f₂ * e.childSurvival < e.fertilityRate * e.childSurvival :=
      mul_lt_mul_of_pos_right hlt hsc
    exact mul_lt_mul_of_pos_right h1 ha
  · intro f₂ hlt
    show f₂ + stationaryOldPerAdult e < e.fertilityRate + stationaryOldPerAdult e
    linarith
  · intro f₂ hlt
    show e.childRearingCost * f₂ < e.childRearingCost * e.fertilityRate
    exact mul_lt_mul_of_pos_left hlt hcost
  · intro f₂ hnew hold adults ha
    constructor
    · show f₂ * e.childSurvival * adults < adults
      nlinarith [mul_lt_mul_of_pos_right hnew ha]
    · show adults < e.fertilityRate * e.childSurvival * adults
      nlinarith [mul_lt_mul_of_pos_right hold ha]
#print axioms DemographyAndMigration.fertility_decline

/-- **Household formation and dissolution.** Steady households are formation inflow over the
dissolution rate, a fixed point of the transition, with the gap contracting by exactly
`1 - householdDissolutionRate` per period; faster formation strictly raises steady households,
faster dissolution strictly lowers them; average size at the steady state is population times
dissolution over formation times adults. Splitting a fixed population into more households strictly
lowers average size and raises total fixed costs: formation repackages people, it does not create
them. -/
theorem household_formation_dynamics {e : DemographicEconomy}
    (hform : 0 < e.householdFormationRate) (hdiss : 0 < e.householdDissolutionRate)
    (hfixed : 0 < e.fixedHouseholdCost) :
    (∀ adults : ℝ, nextHouseholds e (steadyHouseholds e adults) adults
      = steadyHouseholds e adults) ∧
    (∀ households : ℝ, ∀ adults : ℝ,
      nextHouseholds e households adults - steadyHouseholds e adults
        = (1 - e.householdDissolutionRate) * (households - steadyHouseholds e adults)) ∧
    (∀ h₂ : ℝ, e.householdFormationRate < h₂ → ∀ adults : ℝ, 0 < adults →
      steadyHouseholds e adults
        < steadyHouseholds { e with householdFormationRate := h₂ } adults) ∧
    (∀ d₂ : ℝ, e.householdDissolutionRate < d₂ → ∀ adults : ℝ, 0 < adults →
      steadyHouseholds { e with householdDissolutionRate := d₂ } adults
        < steadyHouseholds e adults) ∧
    (∀ population : ℝ, ∀ adults : ℝ, 0 < adults →
      averageHouseholdSize population (steadyHouseholds e adults)
        = population * e.householdDissolutionRate / (e.householdFormationRate * adults)) ∧
    (∀ population : ℝ, ∀ h₁ : ℝ, ∀ h₂ : ℝ, 0 < population → 0 < h₁ → h₁ < h₂ →
      averageHouseholdSize population h₂ < averageHouseholdSize population h₁ ∧
      householdFixedCosts e h₁ < householdFixedCosts e h₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro adults
    unfold nextHouseholds steadyHouseholds
    have hne : e.householdDissolutionRate ≠ 0 := ne_of_gt hdiss
    field_simp
    ring
  · intro households adults
    unfold nextHouseholds steadyHouseholds
    have hne : e.householdDissolutionRate ≠ 0 := ne_of_gt hdiss
    field_simp
    ring
  · intro h₂ hlt adults ha
    show e.householdFormationRate * adults / e.householdDissolutionRate
      < h₂ * adults / e.householdDissolutionRate
    rw [div_lt_div_iff₀ hdiss hdiss]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt ha) hdiss
  · intro d₂ hlt adults ha
    show e.householdFormationRate * adults / d₂
      < e.householdFormationRate * adults / e.householdDissolutionRate
    rw [div_lt_div_iff₀ (by linarith) hdiss]
    exact mul_lt_mul_of_pos_left hlt (mul_pos hform ha)
  · intro population adults ha
    unfold averageHouseholdSize steadyHouseholds
    have hne1 : e.householdDissolutionRate ≠ 0 := ne_of_gt hdiss
    have hne2 : e.householdFormationRate * adults ≠ 0 := ne_of_gt (mul_pos hform ha)
    field_simp
  · intro population h₁ h₂ hpop hh₁ hlt
    constructor
    · unfold averageHouseholdSize
      rw [div_lt_div_iff₀ (by linarith) hh₁]
      exact mul_lt_mul_of_pos_left hlt hpop
    · unfold householdFixedCosts
      exact mul_lt_mul_of_pos_left hlt hfixed
#print axioms DemographyAndMigration.household_formation_dynamics

/-- **Migration flows.** Moving gains exactly the wage gap less the migration cost, pays exactly when
the gap exceeds the cost, and inside the inaction band neither direction pays. Between two regions a
flow conserves total population exactly, the destination's gain is the source's loss, and at fixed
capital stocks capital per person falls at the destination and rises at the source. Net migrants
carry the sign of the net migration rate. -/
theorem migration_flows {e : DemographicEconomy} :
    (∀ homeWage : ℝ, ∀ awayWage : ℝ,
      migrationGain e homeWage awayWage = awayWage - homeWage - e.migrationCost ∧
      (0 < migrationGain e homeWage awayWage ↔ homeWage + e.migrationCost < awayWage)) ∧
    (∀ homeWage : ℝ, ∀ awayWage : ℝ, |awayWage - homeWage| ≤ e.migrationCost →
      migrationGain e homeWage awayWage ≤ 0 ∧ migrationGain e awayWage homeWage ≤ 0) ∧
    (∀ source : ℝ, ∀ destination : ℝ, ∀ flow : ℝ,
      (source - flow) + (destination + flow) = source + destination ∧
      (destination + flow) - destination = flow ∧ source - (source - flow) = flow) ∧
    (∀ capital : ℝ, ∀ source : ℝ, ∀ destination : ℝ, ∀ flow : ℝ,
      0 < capital → 0 < flow → flow < source → 0 < destination →
      capitalPerCapita capital (destination + flow) < capitalPerCapita capital destination ∧
      capitalPerCapita capital source < capitalPerCapita capital (source - flow)) ∧
    (∀ adults : ℝ, 0 < adults →
      (0 < e.netMigrationRate → 0 < netMigrants e adults) ∧
      (e.netMigrationRate < 0 → netMigrants e adults < 0) ∧
      nextAdultsOpen e 0 adults = netMigrants e adults) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro homeWage awayWage
    unfold migrationGain
    constructor
    · ring
    · constructor <;> intro h <;> linarith
  · intro homeWage awayWage hband
    have h := abs_le.mp hband
    unfold migrationGain
    constructor <;> linarith [h.1, h.2]
  · intro source destination flow
    refine ⟨by ring, by ring, by ring⟩
  · intro capital source destination flow hcap hflow hsource hdest
    unfold capitalPerCapita
    constructor
    · rw [div_lt_div_iff₀ (by linarith) hdest]
      exact mul_lt_mul_of_pos_left (by linarith) hcap
    · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      exact mul_lt_mul_of_pos_left (by linarith) hcap
  · intro adults ha
    unfold netMigrants nextAdultsOpen nextAdults
    refine ⟨?_, ?_, ?_⟩
    · intro hrate
      exact mul_pos hrate ha
    · intro hrate
      exact mul_neg_of_neg_of_pos hrate ha
    · simp [netMigrants]
#print axioms DemographyAndMigration.migration_flows

/-- **The demographic transition.** Start at exact replacement with high fertility `fHigh` and low
child survival `scLow`. Mortality falls first, to `scHigh`: the net reproduction rate rises strictly
above one and each generation grows. Fertility then falls to `fLow`, far enough that
`fLow * scHigh < 1`: the rate ends strictly below one and each generation shrinks. The growth of the
transition is exactly the interval between the two threshold crossings, in that order. -/
theorem demographic_transition {fHigh : ℝ} {fLow : ℝ} {scLow : ℝ} {scHigh : ℝ}
    (hfHigh : 0 < fHigh) (_hfLow : 0 < fLow) (hscLow : 0 < scLow) (hscHigh : 0 < scHigh)
    (hfert : fLow < fHigh) (hsurv : scLow < scHigh) (hstart : fHigh * scLow = 1)
    (hend : fLow * scHigh < 1) :
    1 < fHigh * scHigh ∧ fLow * scLow < 1 ∧ fLow * scHigh < fHigh * scHigh ∧
    (∀ adults : ℝ, 0 < adults →
      adults < fHigh * scHigh * adults ∧ fLow * scHigh * adults < adults) := by
  have hmid : 1 < fHigh * scHigh := by
    have h := mul_lt_mul_of_pos_left hsurv hfHigh
    linarith [h, hstart]
  have hlow : fLow * scLow < 1 := by
    have h := mul_lt_mul_of_pos_right hfert hscLow
    linarith [h, hstart]
  have horder : fLow * scHigh < fHigh * scHigh := mul_lt_mul_of_pos_right hfert hscHigh
  refine ⟨hmid, hlow, horder, ?_⟩
  intro adults ha
  constructor
  · nlinarith [mul_lt_mul_of_pos_right hmid ha]
  · nlinarith [mul_lt_mul_of_pos_right hend ha]
#print axioms DemographyAndMigration.demographic_transition

/-- **Capital and ownership dilution.** At a fixed capital stock or fixed total shares, population
growth strictly lowers capital and ownership per person; newborns and arriving migrants dilute
incumbents unless new shares are issued. Holding capital per person constant requires the stock to
grow in exact proportion to population, and any constant per-person level forces that
proportionality. Growth by a factor at fixed capital cuts capital per person by exactly that
factor. -/
theorem capital_and_ownership_dilution :
    (∀ capital : ℝ, ∀ p₁ : ℝ, ∀ p₂ : ℝ, 0 < capital → 0 < p₁ → p₁ < p₂ →
      capitalPerCapita capital p₂ < capitalPerCapita capital p₁) ∧
    (∀ totalShares : ℝ, ∀ p₁ : ℝ, ∀ p₂ : ℝ, 0 < totalShares → 0 < p₁ → p₁ < p₂ →
      ownershipPerCapita totalShares p₂ < ownershipPerCapita totalShares p₁) ∧
    (∀ capital : ℝ, ∀ p₁ : ℝ, ∀ p₂ : ℝ, 0 < p₁ → 0 < p₂ →
      capitalPerCapita (capital * (p₂ / p₁)) p₂ = capitalPerCapita capital p₁) ∧
    (∀ capital₁ : ℝ, ∀ capital₂ : ℝ, ∀ p₁ : ℝ, ∀ p₂ : ℝ, 0 < p₁ → 0 < p₂ →
      capitalPerCapita capital₂ p₂ = capitalPerCapita capital₁ p₁ →
      capital₂ * p₁ = capital₁ * p₂) ∧
    (∀ capital : ℝ, ∀ population : ℝ, ∀ factor : ℝ, 0 < population → factor ≠ 0 →
      capitalPerCapita capital (factor * population)
        = capitalPerCapita capital population / factor) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro capital p₁ p₂ hcap hp₁ hlt
    unfold capitalPerCapita
    rw [div_lt_div_iff₀ (by linarith) hp₁]
    exact mul_lt_mul_of_pos_left hlt hcap
  · intro totalShares p₁ p₂ hshares hp₁ hlt
    unfold ownershipPerCapita
    rw [div_lt_div_iff₀ (by linarith) hp₁]
    exact mul_lt_mul_of_pos_left hlt hshares
  · intro capital p₁ p₂ hp₁ hp₂
    unfold capitalPerCapita
    have hne1 : p₁ ≠ 0 := ne_of_gt hp₁
    have hne2 : p₂ ≠ 0 := ne_of_gt hp₂
    field_simp
  · intro capital₁ capital₂ p₁ p₂ hp₁ hp₂ h
    unfold capitalPerCapita at h
    have hne1 : p₁ ≠ 0 := ne_of_gt hp₁
    have hne2 : p₂ ≠ 0 := ne_of_gt hp₂
    field_simp at h
    linarith [h]
  · intro capital population factor hpop hfactor
    unfold capitalPerCapita
    have hne : population ≠ 0 := ne_of_gt hpop
    field_simp
#print axioms DemographyAndMigration.capital_and_ownership_dilution

/-- **NEGATIVE: replacement fertility does not stop growth at once.** With the net reproduction rate
exactly one each generation exactly replaces itself; but if the child cohort is larger than the adult
stock it will replace, next period's adults and births strictly exceed today's. Fertility has
already fallen to replacement and births are still rising: momentum is carried by the age structure
inherited from past fertility, and no fertility policy that stops at replacement stops the growth
already embodied in the child cohort. -/
theorem population_momentum_NEGATIVE {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hR : netReproductionRate e = 1)
    {children : ℝ} {adults : ℝ} (_hadults : 0 < adults)
    (hcohort : adults < nextAdults e children) :
    generationAdults e adults = adults ∧ adults < nextAdults e children ∧
    births e adults < births e (nextAdults e children) ∧
    nextChildren e adults < nextChildren e (nextAdults e children) := by
  refine ⟨?_, hcohort, ?_, ?_⟩
  · unfold generationAdults
    rw [hR, one_mul]
  · unfold births
    exact mul_lt_mul_of_pos_left hcohort hf
  · unfold nextChildren births
    exact mul_lt_mul_of_pos_left hcohort hf
#print axioms DemographyAndMigration.population_momentum_NEGATIVE

/-- **NEGATIVE: a one-off inflow does not offset below-replacement fertility.** Below replacement, an
inflow raises the adult stock once; the next generation is still strictly smaller than the enlarged
stock, the inflow's level effect contracts by exactly the net reproduction rate each generation, and
the stock after any number of generations is the no-inflow stock plus the contracted inflow. Only a
perpetual inflow holds the stock constant, at `inflow / (1 - R)`, where generational decline exactly
equals the inflow. Migration offsets below-replacement fertility only while it keeps arriving. -/
theorem one_off_migration_NEGATIVE {e : DemographicEconomy}
    (_hRpos : 0 < netReproductionRate e) (hR : netReproductionRate e < 1)
    {adults : ℝ} {inflow : ℝ} (hadults : 0 < adults) (hinflow : 0 < inflow) :
    adults < adults + inflow ∧
    generationAdults e (adults + inflow) < adults + inflow ∧
    (∀ n : ℕ, generationPopulation e (adults + inflow) (n + 1)
        - generationPopulation e adults (n + 1)
      = netReproductionRate e
        * (generationPopulation e (adults + inflow) n
          - generationPopulation e adults n)) ∧
    (∀ n : ℕ, generationPopulation e (adults + inflow) n
      = generationPopulation e adults n + netReproductionRate e ^ n * inflow) ∧
    generationAdults e (inflow / (1 - netReproductionRate e)) + inflow
      = inflow / (1 - netReproductionRate e) := by
  refine ⟨by linarith, ?_, ?_, ?_, ?_⟩
  · unfold generationAdults
    nlinarith [mul_lt_mul_of_pos_right hR (show 0 < adults + inflow by linarith)]
  · intro n
    unfold generationPopulation
    rw [pow_succ]
    ring
  · intro n
    unfold generationPopulation
    ring
  · unfold generationAdults
    have hne : (1 : ℝ) - netReproductionRate e ≠ 0 := by linarith
    field_simp
    ring
#print axioms DemographyAndMigration.one_off_migration_NEGATIVE

/-- **NEGATIVE: longer old age raises the support burden.** At fixed fertility and adult stock,
higher old-age survival strictly raises stationary old per adult, stationary dependency and total
stationary population per adult, and strictly lowers the support ratio at the stationary stocks. The
survival gain that keeps the old alive increases the survivors each adult carries: longevity is a
demographic success that arrives as a dependency cost. -/
theorem longevity_dependency_NEGATIVE {e : DemographicEconomy}
    (hf : 0 ≤ e.fertilityRate) (hsa : 0 < e.adultSurvival)
    {s₂ : ℝ} (hlt : e.oldSurvival < s₂) (hs₂ : s₂ < 1) :
    stationaryOldPerAdult e < stationaryOldPerAdult { e with oldSurvival := s₂ } ∧
    stationaryDependency e < stationaryDependency { e with oldSurvival := s₂ } ∧
    e.fertilityRate + 1 + stationaryOldPerAdult e
      < e.fertilityRate + 1 + stationaryOldPerAdult { e with oldSurvival := s₂ } ∧
    (∀ adults : ℝ, 0 < adults →
      supportRatio (e.fertilityRate * adults) adults
          (stationaryOldPerAdult { e with oldSurvival := s₂ } * adults)
        < supportRatio (e.fertilityRate * adults) adults
            (stationaryOldPerAdult e * adults)) := by
  have hold : stationaryOldPerAdult e
      < stationaryOldPerAdult { e with oldSurvival := s₂ } := by
    show e.adultSurvival / (1 - e.oldSurvival) < e.adultSurvival / (1 - s₂)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    exact mul_lt_mul_of_pos_left (by linarith) hsa
  have hold_pos : 0 < stationaryOldPerAdult e := by
    unfold stationaryOldPerAdult
    exact div_pos hsa (by linarith)
  refine ⟨hold, ?_, by linarith [hold], ?_⟩
  · show e.fertilityRate + stationaryOldPerAdult e
      < e.fertilityRate + stationaryOldPerAdult { e with oldSurvival := s₂ }
    linarith [hold]
  · intro adults ha
    unfold supportRatio
    have hden1 : 0 < e.fertilityRate * adults + stationaryOldPerAdult e * adults := by
      nlinarith [mul_pos hold_pos ha, mul_nonneg hf ha.le]
    have hden2 : 0 < e.fertilityRate * adults
        + stationaryOldPerAdult { e with oldSurvival := s₂ } * adults := by
      nlinarith [hden1, mul_lt_mul_of_pos_right hold ha]
    rw [div_lt_div_iff₀ hden2 hden1]
    exact mul_lt_mul_of_pos_left
      (by nlinarith [mul_lt_mul_of_pos_right hold ha]) ha
#print axioms DemographyAndMigration.longevity_dependency_NEGATIVE

/-- **The cited legs, whole.** Landed cohort tails are positive and shrink along the cohort. Landed
household types carry positive mass, household wealth exhausts the capital stock, and the saving
mass is positive when a type saves and holds a share. Landed aggregate labour supply is bounded by
total population mass and, with a positive-mass type, strictly below it: the mass this stage sets in
motion is the same mass that bounds labour supply there. Landed reproduction of a produced stock is
a threshold property, of which the net reproduction rate is the demographic counterpart. Cited as
proved in their stages. -/
theorem cited_demography_legs :
    (∀ {N : ℕ} {b : ℝ} {ρ : ℕ → ℝ}, 0 < b → (∀ k ≤ N, 0 < ρ k) →
      (∀ t : ℕ, t ≤ N → 0 < CohortBox.T N b ρ t) ∧
      (∀ j : ℕ, ∀ t : ℕ, j ≤ t → CohortBox.T N b ρ t ≤ CohortBox.T N b ρ j)) ∧
    (∀ {I : Type*} [Fintype I] (E : HouseholdState.Economy I), E.Valid →
      (∀ i : I, 0 < (E.hh i).mass) ∧ (∑ i, (E.hh i).wealth) = E.K ∧
      (∀ i0 : I, 0 < (E.hh i0).kappa → 0 < (E.hh i0).share →
        0 < HouseholdState.savingMass E)) ∧
    (∀ {I : Type*} [Fintype I] (μ : I → ℝ) (m : I → ℝ) (φ : I → ℝ),
      (∀ i : I, 0 ≤ μ i) → (∀ i : I, 0 ≤ m i) → (∀ i : I, 0 < φ i) →
      ∀ w : ℝ, 0 < w →
      (0 ≤ LabourAggregate.Lsup μ m φ w ∧ LabourAggregate.Lsup μ m φ w ≤ ∑ i, μ i) ∧
      (∀ i0 : I, 0 < μ i0 → LabourAggregate.Lsup μ m φ w < ∑ i, μ i)) ∧
    (∀ {c : ℝ}, 0 < c →
      ¬ ∃ x : Unit → ℝ, (∀ g, 0 ≤ x g) ∧
        ∀ g, x g = SelfReproduction.mulVec (fun _ _ => (1 : ℝ)) x g + c) ∧
    (∀ {a : ℝ} {c : ℝ}, a < 1 → c / (1 - a) = a * (c / (1 - a)) + c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N b ρ hb hρ
    exact ⟨fun t : ℕ => fun ht : t ≤ N =>
        CohortBox.T_pos (N := N) (b := b) (ρ := ρ) hb hρ ht,
      fun j : ℕ => fun t : ℕ => fun hjt : j ≤ t =>
        CohortBox.T_anti (N := N) (b := b) (ρ := ρ) hb hρ hjt⟩
  · intro I _ E hE
    refine ⟨fun i : I => (hE.hh_valid i).mass_pos, HouseholdState.wealth_sum E hE, ?_⟩
    intro i0 hk hs
    exact HouseholdState.savingMass_pos E hE i0 hk hs
  · intro I _ μ m φ hμ hm hφ w hw
    exact ⟨LabourAggregate.Lsup_bounds μ m φ hμ hm hφ hw,
      fun i0 : I => fun hμ0 : 0 < μ i0 =>
        LabourAggregate.Lsup_lt_total μ m φ hμ hm hφ hw i0 hμ0⟩
  · intro c hc
    exact SelfReproduction.no_reproduction_one_good (c := c) hc
  · intro a c ha
    exact SelfReproduction.one_good_stock (a := a) (c := c) ha
#print axioms DemographyAndMigration.cited_demography_legs

/-- The witness economy, at exact replacement: fertility `2`, child survival `1 / 2`, adult survival
`4 / 5`, old survival `1 / 2`, household formation `1 / 10`, dissolution `1 / 20`, net migration
`1 / 20`, migration cost `1`, child-rearing cost `3`, fixed household cost `2`. -/
noncomputable def witnessEconomy : DemographicEconomy where
  fertilityRate := 2
  childSurvival := 1 / 2
  adultSurvival := 4 / 5
  oldSurvival := 1 / 2
  householdFormationRate := 1 / 10
  householdDissolutionRate := 1 / 20
  netMigrationRate := 1 / 20
  migrationCost := 1
  childRearingCost := 3
  fixedHouseholdCost := 2
#print axioms DemographyAndMigration.witnessEconomy

/-- **Non-vacuity witness.** At the witness numbers and stocks children `200`, adults `100`, old
`160`: net reproduction rate exactly `1`, births and deaths both `200`, net migrants `5`, next stocks
fixed exactly closed, total `460` closed and `465` open, dependency `18 / 5`, support `5 / 18`,
stationary old per adult `8 / 5`, next households from `100` equal to `105`, steady households `200`
at average size `23 / 10`, fixed costs `400`, burden `6` per adult, migration gain `2` to wage `13`
and `0` to `11`, capital per person `2`, momentum from a child cohort of `300` (next adults `150`,
next births `300` against `200`, at exact replacement), old survival `3 / 4` raising stationary old
per adult to `16 / 5` and dependency to `26 / 5`, fertility `1` halving each generation, and doubled
formation giving steady households `400`. Headline hypotheses are discharged in the statement. -/
theorem witness_concrete :
    0 < witnessEconomy.fertilityRate ∧ 0 < witnessEconomy.childSurvival ∧
    witnessEconomy.childSurvival ≤ 1 ∧ witnessEconomy.adultSurvival ≤ 1 ∧
    witnessEconomy.oldSurvival < 1 ∧ 0 < witnessEconomy.householdFormationRate ∧
    0 < witnessEconomy.householdDissolutionRate ∧ 0 < witnessEconomy.childRearingCost ∧
    0 < witnessEconomy.fixedHouseholdCost ∧ netReproductionRate witnessEconomy = 1 ∧
    births witnessEconomy 100 = 200 ∧ deaths witnessEconomy 200 100 160 = 200 ∧
    netMigrants witnessEconomy 100 = 5 ∧ nextChildren witnessEconomy 100 = 200 ∧
    nextAdults witnessEconomy 200 = 100 ∧ nextAdultsOpen witnessEconomy 200 100 = 105 ∧
    nextOld witnessEconomy 100 160 = 160 ∧ totalPopulation 200 100 160 = 460 ∧
    nextPopulation witnessEconomy 200 100 160 = 460 ∧
    nextPopulationOpen witnessEconomy 200 100 160 = 465 ∧
    dependencyRatio 200 100 160 = 18 / 5 ∧ supportRatio 200 100 160 = 5 / 18 ∧
    stationaryOldPerAdult witnessEconomy = 8 / 5 ∧
    stationaryDependency witnessEconomy = 18 / 5 ∧
    nextHouseholds witnessEconomy 100 100 = 105 ∧ steadyHouseholds witnessEconomy 100 = 200 ∧
    averageHouseholdSize 460 200 = 23 / 10 ∧ householdFixedCosts witnessEconomy 200 = 400 ∧
    childRearingBurden witnessEconomy = 6 ∧ migrationGain witnessEconomy 10 13 = 2 ∧
    migrationGain witnessEconomy 10 11 = 0 ∧ capitalPerCapita 920 460 = 2 ∧
    ownershipPerCapita 460 460 = 1 ∧ generationAdults witnessEconomy 100 = 100 ∧
    generationPopulation witnessEconomy 100 3 = 100 ∧
    (100 : ℝ) < nextAdults witnessEconomy 300 ∧ nextAdults witnessEconomy 300 = 150 ∧
    births witnessEconomy (nextAdults witnessEconomy 300) = 300 ∧
    stationaryOldPerAdult { witnessEconomy with oldSurvival := 3 / 4 } = 16 / 5 ∧
    stationaryDependency { witnessEconomy with oldSurvival := 3 / 4 } = 26 / 5 ∧
    netReproductionRate { witnessEconomy with fertilityRate := 1 } = 1 / 2 ∧
    generationAdults { witnessEconomy with fertilityRate := 1 } 100 = 50 ∧
    generationAdults { witnessEconomy with fertilityRate := 1 } 120 = 60 ∧
    steadyHouseholds { witnessEconomy with householdFormationRate := 1 / 5 } 100 = 400 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, netReproductionRate, births, deaths, netMigrants, nextChildren,
      nextAdults, nextAdultsOpen, nextOld, totalPopulation, nextPopulation, nextPopulationOpen,
      dependencyRatio, supportRatio, stationaryOldPerAdult, stationaryDependency, nextHouseholds,
      steadyHouseholds, averageHouseholdSize, householdFixedCosts, childRearingBurden, migrationGain,
      capitalPerCapita, ownershipPerCapita, generationAdults, generationPopulation]
#print axioms DemographyAndMigration.witness_concrete

/-- **Headline.** This joins the main demography legs.
Population accounting, replacement and dependency hold
together.
PARTIAL. OPEN derivation: fertility and migration chosen
from household preferences and wages. -/
theorem demography_headline {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsc : 0 < e.childSurvival)
    (hcost : 0 < e.childRearingCost) :
    (∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ,
      nextPopulation e children adults old
        = totalPopulation children adults old
          + births e adults
          - deaths e children adults old) ∧
    0 < netReproductionRate e ∧
    (∀ adults : ℝ, nextAdults e (nextChildren e adults)
      = generationAdults e adults) ∧
    (∀ children : ℝ, ∀ adults : ℝ, ∀ old : ℝ,
      0 < adults → 0 < children + old →
      dependencyRatio children adults old
        * supportRatio children adults old = 1) :=
  ⟨(population_accounting (e := e)).1,
    (replacement_threshold (e := e) hf hsc).1,
    (replacement_threshold (e := e) hf hsc).2.1,
    fun children adults old ha hc =>
      ((dependency_and_support (e := e) hcost).1 children
        adults old ha hc).1⟩

#print axioms DemographyAndMigration.demography_headline

/-- **Headline witness.** The witness economy satisfies every
headline hypothesis. -/
theorem headline_witness :
    0 < netReproductionRate witnessEconomy ∧
    dependencyRatio 10 20 5 * supportRatio 10 20 5 = 1 :=
  let h := demography_headline (e := witnessEconomy)
    (by norm_num [witnessEconomy])
    (by norm_num [witnessEconomy])
    (by norm_num [witnessEconomy])
  ⟨h.2.1, h.2.2.2 10 20 5 (by norm_num) (by norm_num)⟩

#print axioms DemographyAndMigration.headline_witness

/-- **NEGATIVE.** Drop `0 < fertilityRate`. With negative
fertility the reproduction rate is not positive. -/
theorem headline_NEGATIVE :
    ¬ 0 < netReproductionRate
        { witnessEconomy with fertilityRate := -2 } := by
  norm_num [netReproductionRate, witnessEconomy]

#print axioms DemographyAndMigration.headline_NEGATIVE

end DemographyAndMigration
