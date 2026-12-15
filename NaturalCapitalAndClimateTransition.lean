/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SelfReproduction
import EnergyAllocation
import TaxRedistribution

/-!
# Natural capital and climate transition (Stage 1400)

Roadmap 1367--1416, Milestone 17 (1397--1401), Stage 1400:
natural-resource stocks, environmental degradation and investment in
transition. The landed base already has the pieces separately: a
productive technology serves any non-negative final demand and
reproduces itself at that stock, with the one-good steady stock as its
scalar shadow (`SelfReproduction.leontief_solution`, `one_good_stock`,
Stages 872--877); a bottleneck quantity is at most each of its inputs,
with more of a non-binding input leaving it unchanged
(`EnergyAllocation.q_le`, `more_energy_useless`, Stage 815); and a
share of a levy funds common infrastructure with transfers plus
infrastructure spending exactly the levy
(`TaxRedistribution.infrastructure_budget`, Stage 1087). What no
landed stage joins is the natural-capital question in one economy:
when does a resource stock reproduce itself against extraction and
degradation, how far is it from a critical threshold, when does a
carbon stock stay within a supplied budget and what sequestration
does that require, how do clean and dirty capital stocks move under
transition investment, depreciation and retirement, when is
transition spending covered by avoided damage in the stated sense,
what does adaptation buy against a shock, and where are the
boundaries -- extraction beyond regeneration, a carbon budget
exceeded, a critical stock breached, transition investment below
replacement -- at which the transition fails? This stage builds that
join.

The restricted layer is one economy with one natural stock, one
carbon stock and two produced capital stocks. The natural stock next
period is the stock plus regeneration and restoration, less
extraction and degradation, with no interest term anywhere. The
carbon stock next period is the stock plus emissions less
sequestration, compared with a supplied carbon budget. Clean capital
next period is undepreciated clean capital plus transition
investment; dirty capital next period is undepreciated dirty capital
less retirement. Transition cost is compared with avoided damage;
adaptation spending is compared with a shock against a minimum stock;
a critical stock and a minimum stock give two thresholds for the
natural stock.

**Results.**

* `natural_stock_dynamics`: the next stock is stock plus regeneration
  and restoration less extraction and degradation; it is
  non-negative exactly when extraction plus degradation is within
  stock plus regeneration plus restoration; the net change splits
  exactly into inflows less outflows.
* `regeneration_and_extraction_balance`: the stock does not fall
  exactly when extraction plus degradation is within regeneration
  plus restoration, and is unchanged exactly at equality; extra
  extraction lowers the next stock by exactly the extra amount.
* `critical_stock_threshold`: the margin above the critical stock is
  stock less critical stock; the next stock stays at or above the
  critical stock exactly when the net change covers the shortfall;
  a stock at or above critical with non-negative net change stays
  there.
* `carbon_stock_and_budget`: the next carbon stock is stock plus
  emissions less sequestration; it stays within the carbon budget
  exactly when net emissions are within the budget headroom; headroom
  after the period is budget less next stock.
* `sequestration_requirement`: sequestration at least emissions less
  headroom is exactly the condition for staying within budget;
  sequestration equal to emissions leaves the carbon stock unchanged;
  extra sequestration lowers the next carbon stock by exactly the
  extra amount.
* `clean_capital_transition`: clean capital next period is
  undepreciated clean capital plus transition investment; it does not
  fall exactly when transition investment covers depreciation of the
  clean stock; total produced capital is clean plus dirty.
* `dirty_capital_retirement`: dirty capital next period is
  undepreciated dirty capital less retirement; it falls exactly when
  retirement plus depreciation is positive in the stated sense; the
  clean-minus-dirty gap next period splits exactly into its parts.
* `transition_investment_cost_benefit`: net benefit in the stated
  sense is avoided damage less transition cost, non-negative exactly
  when cost is within avoided damage; transition investment plus
  adaptation within a supplied fund leaves exactly the remainder;
  higher avoided damage raises net benefit by exactly the increase.
* `degradation_and_restoration`: restoration at least degradation
  exactly offsets degradation in the net change; degradation above
  restoration lowers the next stock relative to the no-degradation
  path by exactly the excess; restoration is monotone in its effect
  on the next stock.
* `adaptation_and_shock_resilience`: after a shock the next stock
  stays at or above the minimum stock exactly when the shock is
  within next stock less minimum; adaptation spending within the
  shock bound in the stated sense raises the post-shock stock by
  exactly the spending.
* `intertemporal_natural_capital`: stock after two periods is the
  stock plus both net changes, with no interest term; two-period
  solvency against the minimum stock is exactly cumulative net change
  at least minimum less stock; equal net changes accumulate to twice
  the net change.
* `natural_capital_and_climate_transition` (headline): extraction
  plus degradation within regeneration plus restoration keeps the
  stock from falling, sequestration meeting the requirement keeps
  carbon within budget, transition investment covering depreciation
  keeps clean capital from falling, cost within avoided damage gives
  non-negative net benefit, and both stock identities hold.
* `extraction_beyond_regeneration_NEGATIVE` (NEGATIVE): stock `1000`,
  regeneration `100`, restoration `0`, extraction `160`, degradation
  `40` give next stock `900`, a fall of `100`. Outflows beyond
  inflows run the stock down by exactly the excess.
* `carbon_budget_exceeded_NEGATIVE` (NEGATIVE): carbon stock `500`,
  emissions `120`, sequestration `30` give next stock `590` against
  a budget of `560`, exceeded by `30`. Net emissions beyond headroom
  breach the budget.
* `critical_stock_breached_NEGATIVE` (NEGATIVE): stock `820` against
  critical stock `800`, net change `-50`, gives next stock `770`,
  below critical by `30`. A thin margin does not absorb a larger
  net loss.
* `transition_underinvestment_NEGATIVE` (NEGATIVE): clean capital
  `300`, depreciation rate `1 / 10`, transition investment `10` give
  next clean capital `280`, below `300` by `20`. Investment below
  replacement shrinks the clean stock.
* `cited_natural_capital_legs`: landed legs cited whole --
  reproduction of a productive technology and its one-good steady
  stock (Stages 872--877), bottleneck bound and non-binding input
  (Stage 815), levy-funded infrastructure budget (Stage 1087).
* `witness_concrete`: natural stock `1000`, regeneration `120`,
  extraction `90`, degradation `30`, restoration `20`, net change
  `20`, next stock `1020`; critical stock `800`, margin `200`;
  carbon stock `500`, emissions `80`, sequestration `50`, next
  carbon stock `530`, budget `600`, headroom after `70`; clean
  capital `300`, dirty capital `700`, total `1000`, depreciation rate
  `1 / 10`, transition investment `60`, next clean capital `330`,
  retirement `40`, next dirty capital `590`, next total `920`,
  clean-minus-dirty gap `-260`; transition cost `45`, avoided damage
  `70`, net benefit `25`; adaptation `35`, shock `90`, minimum stock
  `850`, post-shock stock `930`.

**Supplied:** natural stock, regeneration, extraction, degradation,
restoration, critical stock, carbon stock, emissions, sequestration,
carbon budget, clean and dirty capital, transition investment,
depreciation rate, retirement, transition cost, avoided damage,
adaptation spending, shock size, minimum stock.
**Derived:** net change and next natural stock, critical margin,
next carbon stock and headrooms, required sequestration, next clean
and dirty capital and their gap, net benefit, post-shock stock,
two-period stock, and all four NEGATIVEs.

**Built on.** `SelfReproduction` (Stages 872--877),
`EnergyAllocation` (815), `TaxRedistribution` (1087), cited as proved
there, not re-derived. Neighbouring Milestone 17 stages 1397--1399
and 1401 are prose-cited only, not imported.

**Status: PARTIAL.** The natural-capital and transition arithmetic is
complete as stated for one natural stock, one carbon stock and two
produced stocks. Not yet joined: endogenous extraction, emission and
investment choice responding to prices or levies, stock-dependent
regeneration, degradation feedback and tipping dynamics, climate
damage functions and temperature paths, optimal transition paths and
discounting, stranded-asset valuation, many heterogeneous stocks and
general-equilibrium incidence, the collective-investment decisions
behind restoration (Stage 1397), the fiscal system funding transition
spending (1398), externality internalisation (1399),
intergenerational incidence (1401), join to landed GE.

**Not claimed.** Regeneration, degradation, the carbon budget, the
critical stock and avoided damage are supplied parameters, not
measured quantities; staying within a supplied budget is an
accounting comparison, not a climate-safety claim; net benefit here
is avoided damage less cost at supplied numbers, not a welfare or
optimality claim; no number about any real economy, stock, budget or
population.
-/

namespace NaturalCapitalAndClimateTransition

noncomputable section

/-- One economy with one natural stock, one carbon stock and two
produced capital stocks. Each field on its own line with its own
type. -/
structure NaturalCapitalSystem where
  naturalStock : ℝ
  regeneration : ℝ
  extraction : ℝ
  degradation : ℝ
  restoration : ℝ
  criticalStock : ℝ
  carbonStock : ℝ
  emissions : ℝ
  sequestration : ℝ
  carbonBudget : ℝ
  cleanCapital : ℝ
  dirtyCapital : ℝ
  transitionInvestment : ℝ
  depreciationRate : ℝ
  retirement : ℝ
  transitionCost : ℝ
  avoidedDamage : ℝ
  adaptationSpending : ℝ
  shockSize : ℝ
  minimumStock : ℝ

#print axioms NaturalCapitalAndClimateTransition.NaturalCapitalSystem

/-- Next natural stock: stock plus regeneration and restoration,
less extraction and degradation. -/
def naturalNextOf (stock : ℝ) (regeneration : ℝ)
    (restoration : ℝ) (extraction : ℝ) (degradation : ℝ) : ℝ :=
  stock + regeneration + restoration - extraction - degradation

#print axioms NaturalCapitalAndClimateTransition.naturalNextOf

/-- Next carbon stock: stock plus emissions less sequestration. -/
def carbonNextOf (stock : ℝ) (emissions : ℝ)
    (sequestration : ℝ) : ℝ :=
  stock + emissions - sequestration

#print axioms NaturalCapitalAndClimateTransition.carbonNextOf

/-- Next clean capital: undepreciated stock plus investment. -/
def cleanNextOf (depreciationRate : ℝ) (stock : ℝ)
    (investment : ℝ) : ℝ :=
  (1 - depreciationRate) * stock + investment

#print axioms NaturalCapitalAndClimateTransition.cleanNextOf

/-- Next dirty capital: undepreciated stock less retirement. -/
def dirtyNextOf (depreciationRate : ℝ) (stock : ℝ)
    (retirement : ℝ) : ℝ :=
  (1 - depreciationRate) * stock - retirement

#print axioms NaturalCapitalAndClimateTransition.dirtyNextOf

/-- Net benefit in the stated sense: avoided damage less cost. -/
def netBenefitOf (avoidedDamage : ℝ) (cost : ℝ) : ℝ :=
  avoidedDamage - cost

#print axioms NaturalCapitalAndClimateTransition.netBenefitOf

/-- The system's net change in natural stock. -/
def netChange (c : NaturalCapitalSystem) : ℝ :=
  c.regeneration + c.restoration - c.extraction - c.degradation

#print axioms NaturalCapitalAndClimateTransition.netChange

/-- The system's next natural stock. -/
def naturalNext (c : NaturalCapitalSystem) : ℝ :=
  naturalNextOf c.naturalStock c.regeneration c.restoration
    c.extraction c.degradation

#print axioms NaturalCapitalAndClimateTransition.naturalNext

/-- Margin of the natural stock above the critical stock. -/
def criticalMargin (c : NaturalCapitalSystem) : ℝ :=
  c.naturalStock - c.criticalStock

#print axioms NaturalCapitalAndClimateTransition.criticalMargin

/-- The system's next carbon stock. -/
def carbonNext (c : NaturalCapitalSystem) : ℝ :=
  carbonNextOf c.carbonStock c.emissions c.sequestration

#print axioms NaturalCapitalAndClimateTransition.carbonNext

/-- Carbon budget headroom before the period. -/
def carbonHeadroom (c : NaturalCapitalSystem) : ℝ :=
  c.carbonBudget - c.carbonStock

#print axioms NaturalCapitalAndClimateTransition.carbonHeadroom

/-- Total produced capital: clean plus dirty. -/
def totalCapital (c : NaturalCapitalSystem) : ℝ :=
  c.cleanCapital + c.dirtyCapital

#print axioms NaturalCapitalAndClimateTransition.totalCapital

/-- The system's next clean capital. -/
def cleanNext (c : NaturalCapitalSystem) : ℝ :=
  cleanNextOf c.depreciationRate c.cleanCapital
    c.transitionInvestment

#print axioms NaturalCapitalAndClimateTransition.cleanNext

/-- The system's next dirty capital. -/
def dirtyNext (c : NaturalCapitalSystem) : ℝ :=
  dirtyNextOf c.depreciationRate c.dirtyCapital c.retirement

#print axioms NaturalCapitalAndClimateTransition.dirtyNext

/-- The system's net benefit in the stated sense. -/
def netBenefit (c : NaturalCapitalSystem) : ℝ :=
  netBenefitOf c.avoidedDamage c.transitionCost

#print axioms NaturalCapitalAndClimateTransition.netBenefit

/-- Post-shock natural stock: next stock less shock. -/
def postShockStock (c : NaturalCapitalSystem) : ℝ :=
  naturalNext c - c.shockSize

#print axioms NaturalCapitalAndClimateTransition.postShockStock

/-- Required sequestration to stay within the carbon budget:
emissions less headroom. -/
def requiredSequestration (c : NaturalCapitalSystem) : ℝ :=
  c.emissions - carbonHeadroom c

#print axioms NaturalCapitalAndClimateTransition.requiredSequestration

/-- Replacement investment for clean capital: depreciation rate
times the clean stock. -/
def replacementInvestment (c : NaturalCapitalSystem) : ℝ :=
  c.depreciationRate * c.cleanCapital

#print axioms NaturalCapitalAndClimateTransition.replacementInvestment

/-- The concrete witness system. -/
def witnessSystem : NaturalCapitalSystem where
  naturalStock := 1000
  regeneration := 120
  extraction := 90
  degradation := 30
  restoration := 20
  criticalStock := 800
  carbonStock := 500
  emissions := 80
  sequestration := 50
  carbonBudget := 600
  cleanCapital := 300
  dirtyCapital := 700
  transitionInvestment := 60
  depreciationRate := 1 / 10
  retirement := 40
  transitionCost := 45
  avoidedDamage := 70
  adaptationSpending := 35
  shockSize := 90
  minimumStock := 850

#print axioms NaturalCapitalAndClimateTransition.witnessSystem

/-- **Natural stock dynamics.** The next stock is stock plus
regeneration and restoration less extraction and degradation; it is
non-negative exactly when outflows are within stock plus inflows; the
net change splits exactly into inflows less outflows. -/
theorem natural_stock_dynamics (c : NaturalCapitalSystem) :
    (naturalNext c = c.naturalStock + c.regeneration +
      c.restoration - c.extraction - c.degradation) ∧
    (naturalNext c = c.naturalStock + netChange c) ∧
    (0 ≤ naturalNext c ↔
      c.extraction + c.degradation ≤
        c.naturalStock + c.regeneration + c.restoration) ∧
    (netChange c = (c.regeneration + c.restoration) -
      (c.extraction + c.degradation)) ∧
    (naturalNext c - c.naturalStock = netChange c) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold naturalNext naturalNextOf netChange
    ring
  · unfold naturalNext naturalNextOf
    constructor <;> intro h <;> linarith
  · unfold netChange
    ring
  · unfold naturalNext naturalNextOf netChange
    ring

#print axioms NaturalCapitalAndClimateTransition.natural_stock_dynamics

/-- **Regeneration and extraction balance.** The stock does not fall
exactly when extraction plus degradation is within regeneration plus
restoration, and is unchanged exactly at equality; extra extraction
lowers the next stock by exactly the extra amount. -/
theorem regeneration_and_extraction_balance
    (c : NaturalCapitalSystem) :
    (c.naturalStock ≤ naturalNext c ↔
      c.extraction + c.degradation ≤
        c.regeneration + c.restoration) ∧
    (naturalNext c = c.naturalStock ↔
      c.extraction + c.degradation =
        c.regeneration + c.restoration) ∧
    (∀ extra : ℝ,
      naturalNextOf c.naturalStock c.regeneration c.restoration
          (c.extraction + extra) c.degradation =
        naturalNext c - extra) ∧
    (c.regeneration + c.restoration <
        c.extraction + c.degradation →
      naturalNext c < c.naturalStock) ∧
    (0 ≤ netChange c ↔
      c.extraction + c.degradation ≤
        c.regeneration + c.restoration) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold naturalNext naturalNextOf
    constructor <;> intro h <;> linarith
  · unfold naturalNext naturalNextOf
    constructor <;> intro h <;> linarith
  · intro extra
    unfold naturalNext naturalNextOf
    ring
  · intro habove
    unfold naturalNext naturalNextOf
    linarith
  · unfold netChange
    constructor <;> intro h <;> linarith

#print axioms NaturalCapitalAndClimateTransition.regeneration_and_extraction_balance

/-- **Critical stock threshold.** The margin is stock less critical
stock; the next stock stays at or above critical exactly when the net
change covers the shortfall; at or above critical with non-negative
net change, the stock stays there. -/
theorem critical_stock_threshold (c : NaturalCapitalSystem) :
    (criticalMargin c = c.naturalStock - c.criticalStock) ∧
    (c.criticalStock ≤ naturalNext c ↔
      c.criticalStock - c.naturalStock ≤ netChange c) ∧
    (c.criticalStock ≤ c.naturalStock → 0 ≤ netChange c →
      c.criticalStock ≤ naturalNext c) ∧
    (naturalNext c < c.criticalStock ↔
      netChange c < -criticalMargin c) ∧
    (∀ extra : ℝ, extra ≤ criticalMargin c + netChange c →
      c.criticalStock ≤ naturalNext c - extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold naturalNext naturalNextOf netChange
    constructor <;> intro h <;> linarith
  · intro habove hchange
    unfold naturalNext naturalNextOf netChange at *
    linarith
  · unfold naturalNext naturalNextOf netChange criticalMargin
    constructor <;> intro h <;> linarith
  · intro extra hextra
    unfold naturalNext naturalNextOf netChange criticalMargin at *
    linarith

#print axioms NaturalCapitalAndClimateTransition.critical_stock_threshold

/-- **Carbon stock and budget.** The next carbon stock is stock plus
emissions less sequestration; it stays within budget exactly when net
emissions are within headroom; headroom after the period is budget
less next stock. -/
theorem carbon_stock_and_budget (c : NaturalCapitalSystem) :
    (carbonNext c = c.carbonStock + c.emissions -
      c.sequestration) ∧
    (carbonNext c ≤ c.carbonBudget ↔
      c.emissions - c.sequestration ≤ carbonHeadroom c) ∧
    (c.carbonBudget - carbonNext c =
      carbonHeadroom c - (c.emissions - c.sequestration)) ∧
    (c.emissions ≤ c.sequestration →
      carbonNext c ≤ c.carbonStock) ∧
    (carbonHeadroom c = c.carbonBudget - c.carbonStock) := by
  refine ⟨rfl, ?_, ?_, ?_, rfl⟩
  · unfold carbonNext carbonNextOf carbonHeadroom
    constructor <;> intro h <;> linarith
  · unfold carbonNext carbonNextOf carbonHeadroom
    ring
  · intro hseq
    unfold carbonNext carbonNextOf
    linarith

#print axioms NaturalCapitalAndClimateTransition.carbon_stock_and_budget

/-- **Sequestration requirement.** Sequestration at least emissions
less headroom is exactly the condition for staying within budget;
sequestration equal to emissions leaves the carbon stock unchanged;
extra sequestration lowers the next stock by exactly the extra
amount. -/
theorem sequestration_requirement (c : NaturalCapitalSystem) :
    (carbonNext c ≤ c.carbonBudget ↔
      c.emissions - carbonHeadroom c ≤ c.sequestration) ∧
    (∀ emissions : ℝ,
      carbonNextOf c.carbonStock emissions emissions =
        c.carbonStock) ∧
    (∀ extra : ℝ,
      carbonNextOf c.carbonStock c.emissions
          (c.sequestration + extra) =
        carbonNext c - extra) ∧
    (∀ sequestration₁ : ℝ, ∀ sequestration₂ : ℝ,
      sequestration₁ ≤ sequestration₂ →
      carbonNextOf c.carbonStock c.emissions sequestration₂ ≤
        carbonNextOf c.carbonStock c.emissions sequestration₁) ∧
    (c.emissions - carbonHeadroom c ≤ c.sequestration →
      carbonNext c ≤ c.carbonBudget) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold carbonNext carbonNextOf carbonHeadroom
    constructor <;> intro h <;> linarith
  · intro emissions
    unfold carbonNextOf
    ring
  · intro extra
    unfold carbonNext carbonNextOf
    ring
  · intro sequestration₁ sequestration₂ hle
    unfold carbonNextOf
    linarith
  · intro hrequired
    unfold carbonNext carbonNextOf carbonHeadroom at *
    linarith

#print axioms NaturalCapitalAndClimateTransition.sequestration_requirement

/-- **Clean capital transition.** Next clean capital is
undepreciated clean capital plus transition investment; it does not
fall exactly when investment covers depreciation of the clean stock;
total produced capital is clean plus dirty. -/
theorem clean_capital_transition (c : NaturalCapitalSystem) :
    (cleanNext c = (1 - c.depreciationRate) * c.cleanCapital +
      c.transitionInvestment) ∧
    (c.cleanCapital ≤ cleanNext c ↔
      c.depreciationRate * c.cleanCapital ≤
        c.transitionInvestment) ∧
    (totalCapital c = c.cleanCapital + c.dirtyCapital) ∧
    (∀ extra : ℝ,
      cleanNextOf c.depreciationRate c.cleanCapital
          (c.transitionInvestment + extra) =
        cleanNext c + extra) ∧
    (cleanNext c - c.cleanCapital =
      c.transitionInvestment -
        c.depreciationRate * c.cleanCapital) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · unfold cleanNext cleanNextOf
    constructor <;> intro h <;> linarith
  · intro extra
    unfold cleanNext cleanNextOf
    ring
  · unfold cleanNext cleanNextOf
    ring

#print axioms NaturalCapitalAndClimateTransition.clean_capital_transition

/-- **Dirty capital retirement.** Next dirty capital is
undepreciated dirty capital less retirement; it falls when retirement
plus depreciation of the stock is positive; the clean-minus-dirty gap
next period splits exactly into its parts. -/
theorem dirty_capital_retirement (c : NaturalCapitalSystem) :
    (dirtyNext c = (1 - c.depreciationRate) * c.dirtyCapital -
      c.retirement) ∧
    (dirtyNext c < c.dirtyCapital ↔
      0 < c.retirement +
        c.depreciationRate * c.dirtyCapital) ∧
    (cleanNext c - dirtyNext c =
      (1 - c.depreciationRate) *
          (c.cleanCapital - c.dirtyCapital) +
        c.transitionInvestment + c.retirement) ∧
    (∀ extra : ℝ,
      dirtyNextOf c.depreciationRate c.dirtyCapital
          (c.retirement + extra) =
        dirtyNext c - extra) ∧
    (cleanNext c + dirtyNext c =
      (1 - c.depreciationRate) * totalCapital c +
        c.transitionInvestment - c.retirement) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold dirtyNext dirtyNextOf
    constructor <;> intro h <;> linarith
  · unfold cleanNext cleanNextOf dirtyNext dirtyNextOf
    ring
  · intro extra
    unfold dirtyNext dirtyNextOf
    ring
  · unfold cleanNext cleanNextOf dirtyNext dirtyNextOf totalCapital
    ring

#print axioms NaturalCapitalAndClimateTransition.dirty_capital_retirement

/-- **Transition investment cost and benefit.** Net benefit is
avoided damage less transition cost, non-negative exactly when cost
is within avoided damage; investment plus adaptation within a
supplied fund leaves exactly the remainder; higher avoided damage
raises net benefit by exactly the increase. -/
theorem transition_investment_cost_benefit
    (c : NaturalCapitalSystem) :
    (netBenefit c = c.avoidedDamage - c.transitionCost) ∧
    (0 ≤ netBenefit c ↔
      c.transitionCost ≤ c.avoidedDamage) ∧
    (∀ fund : ℝ,
      c.transitionInvestment + c.adaptationSpending ≤ fund →
      fund - (c.transitionInvestment + c.adaptationSpending) =
        fund - c.transitionInvestment - c.adaptationSpending) ∧
    (∀ extra : ℝ,
      netBenefitOf (c.avoidedDamage + extra) c.transitionCost =
        netBenefit c + extra) ∧
    (c.avoidedDamage < c.transitionCost → netBenefit c < 0) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold netBenefit netBenefitOf
    constructor <;> intro h <;> linarith
  · intro fund hfund
    ring
  · intro extra
    unfold netBenefit netBenefitOf
    ring
  · intro habove
    unfold netBenefit netBenefitOf
    linarith

#print axioms NaturalCapitalAndClimateTransition.transition_investment_cost_benefit

/-- **Degradation and restoration.** Restoration at least degradation
exactly offsets degradation in the net change; degradation above
restoration lowers the next stock relative to the stated comparison
path by exactly the excess; more restoration raises the next stock. -/
theorem degradation_and_restoration (c : NaturalCapitalSystem) :
    (0 ≤ c.restoration - c.degradation ↔
      c.degradation ≤ c.restoration) ∧
    (naturalNextOf c.naturalStock c.regeneration c.restoration
          c.extraction c.degradation =
        naturalNextOf c.naturalStock c.regeneration 0
          c.extraction 0 +
          (c.restoration - c.degradation)) ∧
    (∀ restoration₁ : ℝ, ∀ restoration₂ : ℝ,
      restoration₁ ≤ restoration₂ →
      naturalNextOf c.naturalStock c.regeneration restoration₁
          c.extraction c.degradation ≤
        naturalNextOf c.naturalStock c.regeneration restoration₂
          c.extraction c.degradation) ∧
    (∀ extra : ℝ,
      naturalNextOf c.naturalStock c.regeneration
          (c.restoration + extra) c.extraction c.degradation =
        naturalNext c + extra) ∧
    (c.restoration = c.degradation →
      naturalNext c = c.naturalStock + c.regeneration -
        c.extraction) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith
  · unfold naturalNextOf
    ring
  · intro restoration₁ restoration₂ hle
    unfold naturalNextOf
    linarith
  · intro extra
    unfold naturalNext naturalNextOf
    ring
  · intro hequal
    unfold naturalNext naturalNextOf
    linarith

#print axioms NaturalCapitalAndClimateTransition.degradation_and_restoration

/-- **Adaptation and shock resilience.** After a shock the next stock
stays at or above the minimum exactly when the shock is within next
stock less minimum; adaptation spending added to the post-shock stock
raises it by exactly the spending; a shock within the bound is
absorbed. -/
theorem adaptation_and_shock_resilience
    (c : NaturalCapitalSystem) :
    (postShockStock c = naturalNext c - c.shockSize) ∧
    (c.minimumStock ≤ postShockStock c ↔
      c.shockSize ≤ naturalNext c - c.minimumStock) ∧
    (postShockStock c + c.adaptationSpending =
      naturalNext c - c.shockSize + c.adaptationSpending) ∧
    (c.shockSize ≤ naturalNext c - c.minimumStock →
      c.minimumStock ≤ postShockStock c) ∧
    (∀ shock : ℝ, shock ≤ c.adaptationSpending →
      naturalNext c ≤ naturalNext c - shock +
        c.adaptationSpending) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold postShockStock
    constructor <;> intro h <;> linarith
  · unfold postShockStock
    ring
  · intro hshock
    unfold postShockStock
    linarith
  · intro shock hshock
    linarith

#print axioms NaturalCapitalAndClimateTransition.adaptation_and_shock_resilience

/-- **Intertemporal natural capital.** Stock after two periods is
the stock plus both net changes, with no interest term; solvency
against the minimum stock is exactly cumulative net change at least
minimum less stock; equal net changes accumulate to twice the net
change. -/
theorem intertemporal_natural_capital (c : NaturalCapitalSystem) :
    (∀ netChange₂ : ℝ,
      naturalNext c + netChange₂ =
        c.naturalStock + (netChange c + netChange₂)) ∧
    (∀ netChange₂ : ℝ,
      c.minimumStock ≤ naturalNext c + netChange₂ ↔
        c.minimumStock - c.naturalStock ≤
          netChange c + netChange₂) ∧
    (naturalNext c + netChange c =
      c.naturalStock + 2 * netChange c) ∧
    (∀ netChange₂ : ℝ, ∀ netChange₃ : ℝ,
      naturalNext c + netChange₂ + netChange₃ =
        c.naturalStock + netChange c + netChange₂ +
          netChange₃) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro netChange₂
    unfold naturalNext naturalNextOf netChange
    ring
  · intro netChange₂
    unfold naturalNext naturalNextOf netChange
    constructor <;> intro h <;> linarith
  · unfold naturalNext naturalNextOf netChange
    ring
  · intro netChange₂ netChange₃
    unfold naturalNext naturalNextOf netChange
    ring

#print axioms NaturalCapitalAndClimateTransition.intertemporal_natural_capital

/-- **Headline: natural capital and climate transition.** Outflows
within inflows keep the natural stock from falling; sequestration
meeting the requirement keeps carbon within budget; transition
investment covering depreciation keeps clean capital from falling;
cost within avoided damage gives non-negative net benefit; both stock
identities hold. -/
theorem natural_capital_and_climate_transition
    (c : NaturalCapitalSystem) :
    (c.extraction + c.degradation ≤
        c.regeneration + c.restoration →
      c.naturalStock ≤ naturalNext c) ∧
    (c.emissions - carbonHeadroom c ≤ c.sequestration →
      carbonNext c ≤ c.carbonBudget) ∧
    (c.depreciationRate * c.cleanCapital ≤
        c.transitionInvestment →
      c.cleanCapital ≤ cleanNext c) ∧
    (c.transitionCost ≤ c.avoidedDamage →
      0 ≤ netBenefit c) ∧
    (naturalNext c = c.naturalStock + netChange c) ∧
    (carbonNext c = c.carbonStock + c.emissions -
      c.sequestration) ∧
    (c.criticalStock ≤ c.naturalStock → 0 ≤ netChange c →
      c.criticalStock ≤ naturalNext c) ∧
    (c.shockSize ≤ naturalNext c - c.minimumStock →
      c.minimumStock ≤ postShockStock c) := by
  have hbalance := regeneration_and_extraction_balance c
  have hseq := sequestration_requirement c
  have hclean := clean_capital_transition c
  have hbenefit := transition_investment_cost_benefit c
  have hstock := natural_stock_dynamics c
  have hcarbon := carbon_stock_and_budget c
  have hcritical := critical_stock_threshold c
  have hadapt := adaptation_and_shock_resilience c
  exact ⟨fun hwithin : c.extraction + c.degradation ≤
        c.regeneration + c.restoration => hbalance.1.2 hwithin,
    hseq.2.2.2.2,
    fun hcover : c.depreciationRate * c.cleanCapital ≤
        c.transitionInvestment => hclean.2.1.2 hcover,
    fun hcost : c.transitionCost ≤ c.avoidedDamage =>
      hbenefit.2.1.2 hcost,
    hstock.2.1, hcarbon.1, hcritical.2.2.1, hadapt.2.2.2.1⟩

#print axioms NaturalCapitalAndClimateTransition.natural_capital_and_climate_transition

/-- **NEGATIVE: extraction beyond regeneration runs the stock down.**
Stock `1000`, regeneration `100`, restoration `0`, extraction `160`,
degradation `40` give next stock `900`, a fall of exactly the `100`
excess of outflows over inflows. -/
theorem extraction_beyond_regeneration_NEGATIVE :
    (naturalNextOf 1000 100 0 160 40 = 900) ∧
    (naturalNextOf 1000 100 0 160 40 < 1000) ∧
    ((160 : ℝ) + 40 - (100 + 0) = 100) ∧
    ((1000 : ℝ) - naturalNextOf 1000 100 0 160 40 = 100) ∧
    (∀ stock : ℝ, ∀ regeneration : ℝ, ∀ restoration : ℝ,
      ∀ extraction : ℝ, ∀ degradation : ℝ,
      regeneration + restoration < extraction + degradation →
      naturalNextOf stock regeneration restoration extraction
          degradation < stock) ∧
    (naturalNextOf 1000 100 0 60 40 = 1000) := by
  refine ⟨by norm_num [naturalNextOf], by norm_num [naturalNextOf],
    by norm_num, by norm_num [naturalNextOf], ?_,
    by norm_num [naturalNextOf]⟩
  intro stock regeneration restoration extraction degradation habove
  unfold naturalNextOf
  linarith

#print axioms NaturalCapitalAndClimateTransition.extraction_beyond_regeneration_NEGATIVE

/-- **NEGATIVE: net emissions beyond headroom breach the budget.**
Carbon stock `500`, emissions `120`, sequestration `30` give next
stock `590` against a budget of `560`, exceeded by `30`. -/
theorem carbon_budget_exceeded_NEGATIVE :
    (carbonNextOf 500 120 30 = 590) ∧
    ((560 : ℝ) < carbonNextOf 500 120 30) ∧
    (carbonNextOf 500 120 30 - 560 = 30) ∧
    ((120 : ℝ) - 30 = 90 ∧ (560 : ℝ) - 500 = 60) ∧
    (∀ stock : ℝ, ∀ emissions : ℝ, ∀ sequestration : ℝ,
      ∀ budget : ℝ, budget - stock < emissions - sequestration →
      budget < carbonNextOf stock emissions sequestration) ∧
    (carbonNextOf 500 90 30 = 560) := by
  refine ⟨by norm_num [carbonNextOf], by norm_num [carbonNextOf],
    by norm_num [carbonNextOf], by norm_num, ?_,
    by norm_num [carbonNextOf]⟩
  intro stock emissions sequestration budget habove
  unfold carbonNextOf
  linarith

#print axioms NaturalCapitalAndClimateTransition.carbon_budget_exceeded_NEGATIVE

/-- **NEGATIVE: a thin critical margin does not absorb a larger
loss.** Stock `820` against critical stock `800` is a margin of `20`;
a net change of `-50` gives next stock `770`, below critical by
`30`. -/
theorem critical_stock_breached_NEGATIVE :
    ((820 : ℝ) - 800 = 20) ∧
    (naturalNextOf 820 0 0 50 0 = 770) ∧
    (naturalNextOf 820 0 0 50 0 < 800) ∧
    ((800 : ℝ) - naturalNextOf 820 0 0 50 0 = 30) ∧
    (∀ stock : ℝ, ∀ critical : ℝ, ∀ netChangeAmount : ℝ,
      netChangeAmount < -(stock - critical) →
      stock + netChangeAmount < critical) ∧
    (naturalNextOf 820 0 0 20 0 = 800) := by
  refine ⟨by norm_num, by norm_num [naturalNextOf],
    by norm_num [naturalNextOf], by norm_num [naturalNextOf], ?_,
    by norm_num [naturalNextOf]⟩
  intro stock critical netChangeAmount hloss
  linarith

#print axioms NaturalCapitalAndClimateTransition.critical_stock_breached_NEGATIVE

/-- **NEGATIVE: investment below replacement shrinks clean capital.**
Clean capital `300`, depreciation rate `1 / 10`, transition
investment `10` give next clean capital `280`, below `300` by `20`;
replacement requires `30`. -/
theorem transition_underinvestment_NEGATIVE :
    (cleanNextOf (1 / 10) 300 10 = 280) ∧
    (cleanNextOf (1 / 10) 300 10 < 300) ∧
    ((1 : ℝ) / 10 * 300 = 30) ∧
    ((300 : ℝ) - cleanNextOf (1 / 10) 300 10 = 20) ∧
    (∀ rate : ℝ, ∀ stock : ℝ, ∀ investment : ℝ,
      investment < rate * stock →
      cleanNextOf rate stock investment < stock) ∧
    (cleanNextOf (1 / 10) 300 30 = 300) := by
  refine ⟨by norm_num [cleanNextOf], by norm_num [cleanNextOf],
    by norm_num, by norm_num [cleanNextOf], ?_,
    by norm_num [cleanNextOf]⟩
  intro rate stock investment hbelow
  unfold cleanNextOf
  linarith

#print axioms NaturalCapitalAndClimateTransition.transition_underinvestment_NEGATIVE

/-- **Cited landed legs.** Stages 872--877: a productive technology
serves any non-negative final demand, and the one-good steady stock
reproduces itself. Stage 815: a bottleneck quantity is at most each
input, and more of a non-binding input leaves it unchanged. Stage
1087: transfers plus infrastructure spend exactly the levy. -/
theorem cited_natural_capital_legs {G : Type} [Fintype G] :
    (∀ A : G → G → ℝ,
      (∀ g : G, ∀ j : G, 0 ≤ A g j) →
      SelfReproduction.Productive A →
      ∀ c : G → ℝ, (∀ g : G, 0 ≤ c g) →
      ∃ x : G → ℝ, (∀ g : G, 0 ≤ x g) ∧
        ∀ g : G, x g = SelfReproduction.mulVec A x g + c g) ∧
    (∀ a : ℝ, ∀ c : ℝ, a < 1 →
      c / (1 - a) = a * (c / (1 - a)) + c) ∧
    (∀ Hq : ℝ, ∀ Eg : ℝ, ∀ e : ℝ, ∀ C : ℝ, ∀ N : ℝ, ∀ Dm : ℝ,
      EnergyAllocation.Q Hq Eg e C N Dm ≤ Hq ∧
        EnergyAllocation.Q Hq Eg e C N Dm ≤ Eg / e ∧
        EnergyAllocation.Q Hq Eg e C N Dm ≤ C ∧
        EnergyAllocation.Q Hq Eg e C N Dm ≤ N ∧
        EnergyAllocation.Q Hq Eg e C N Dm ≤ Dm) ∧
    (∀ Hq : ℝ, ∀ Eg : ℝ, ∀ Eg' : ℝ, ∀ e : ℝ, ∀ C : ℝ, ∀ N : ℝ,
      ∀ Dm : ℝ, 0 < e →
      EnergyAllocation.Q Hq Eg e C N Dm < Eg / e → Eg ≤ Eg' →
      EnergyAllocation.Q Hq Eg' e C N Dm =
        EnergyAllocation.Q Hq Eg e C N Dm) ∧
    (∀ σ : ℝ, ∀ τ : ℝ, ∀ Y : ℝ,
      (1 - σ) * τ * Y + σ * τ * Y = τ * Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA hP c hc
    exact SelfReproduction.leontief_solution (A := A) hA hP
      (c := c) hc
  · intro a c ha
    exact SelfReproduction.one_good_stock (a := a) (c := c) ha
  · intro Hq Eg e C N Dm
    exact EnergyAllocation.q_le Hq Eg e C N Dm
  · intro Hq Eg Eg' e C N Dm he hb hle
    exact EnergyAllocation.more_energy_useless (H := Hq) (Eg := Eg)
      (Eg' := Eg') (e := e) (C := C) (N := N) (Dm := Dm) he hb hle
  · intro σ τ Y
    exact TaxRedistribution.infrastructure_budget σ τ Y

#print axioms NaturalCapitalAndClimateTransition.cited_natural_capital_legs

/-- **Concrete witness.** Natural stock `1000`, net change `20`, next
stock `1020`, critical margin `200`; carbon next `530`, headroom
after `70`; total capital `1000`, next clean `330`, next dirty `590`,
next total `920`, gap `-260`; net benefit `25`; post-shock stock
`930`. -/
theorem witness_concrete :
    (netChange witnessSystem = 20) ∧
    (naturalNext witnessSystem = 1020) ∧
    (criticalMargin witnessSystem = 200) ∧
    (witnessSystem.criticalStock ≤ naturalNext witnessSystem) ∧
    (carbonNext witnessSystem = 530) ∧
    (carbonHeadroom witnessSystem = 100) ∧
    (witnessSystem.carbonBudget - carbonNext witnessSystem = 70) ∧
    (carbonNext witnessSystem ≤ witnessSystem.carbonBudget) ∧
    (totalCapital witnessSystem = 1000) ∧
    (cleanNext witnessSystem = 330) ∧
    (dirtyNext witnessSystem = 590) ∧
    (cleanNext witnessSystem + dirtyNext witnessSystem = 920) ∧
    (cleanNext witnessSystem - dirtyNext witnessSystem = -260) ∧
    (witnessSystem.cleanCapital ≤ cleanNext witnessSystem) ∧
    (dirtyNext witnessSystem < witnessSystem.dirtyCapital) ∧
    (netBenefit witnessSystem = 25) ∧
    (0 < netBenefit witnessSystem) ∧
    (postShockStock witnessSystem = 930) ∧
    (witnessSystem.minimumStock ≤ postShockStock witnessSystem) ∧
    (witnessSystem.naturalStock < naturalNext witnessSystem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [netChange, naturalNext, naturalNextOf, criticalMargin,
      carbonNext, carbonNextOf, carbonHeadroom, totalCapital,
      cleanNext, cleanNextOf, dirtyNext, dirtyNextOf, netBenefit,
      netBenefitOf, postShockStock, witnessSystem]

#print axioms NaturalCapitalAndClimateTransition.witness_concrete

end

end NaturalCapitalAndClimateTransition
