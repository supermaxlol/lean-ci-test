/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SelfReproduction
import NetworkResilience

/-!
# Macroeconomic viability and resilience (Stage 1396)

Roadmap 1367--1416, Milestone 16 (1392--1396), Stage 1396, the milestone
capstone: conditions for long-run viability, crisis absorption, recovery
and sustainable reproduction. The milestone has built up to this point:
aggregate fluctuations (1392), cyclical risk sharing (1393), systemic
crisis and contagion (1394) and debt-independent stabilisation (1395) are
prose-cited neighbours. The landed base already has the physical core: a
productive technology serves any non-negative final demand with
non-negative gross output and reproduces itself forever at that stock
(`SelfReproduction.leontief_solution`, `reproduction_path`, Stages
872--877), the exact failure boundary when no output serves demand
(`SelfReproduction.no_reproduction`, `no_reproduction_one_good`), the
one-good steady stock (`SelfReproduction.one_good_stock`), and network
resilience legs: after a demand fall output stays non-negative and never
rises, and an unproductive technology serves no demand at all
(`NetworkResilience.demand_drop_bounded`, `unproductive_fails`,
Stage 1078). Viability at every horizon with the exact reserve criterion
is landed at Stage 1275 (`ViabilityForever`, prose-cited only here). What
no landed stage joins is the capstone question in one economy: when does
capital reproduce itself period after period, when is that reproduction
funded from current output after consumption and upkeep, how large a
shock do reserve and surplus absorb, how does the economy recover after
the shock it absorbs, what margin separates viability from mere survival
today, and where are the boundaries -- hysteresis, repeated shocks,
zero-margin viability -- at which resilience fails? This stage builds
that join.

The restricted layer is one economy with one capital stock. Next capital
is undepreciated capital plus investment; the replacement need is the
depreciation rate times the stock; the reproduction gap is need above
investment, floored at zero. Surplus is output above consumption and
upkeep. Crisis absorption is measured against reserve plus surplus.
Recovery closes a supplied fraction of the remaining gap each period.
Alongside sit two sector outputs for diversification, two capacities
against demand for redundancy, a minimum capital and reserve for the
viability predicate, a fixed upkeep with an output coefficient for the
hysteresis threshold, and a replenishment flow.

**Results.**

* `capital_reproduction_threshold`: next capital is at least the stock
  exactly when investment covers the replacement need, equal to the stock
  exactly at equality, below it by exactly the reproduction gap when
  investment falls short and above it by exactly the excess when it does
  not; the gap is zero exactly when need is covered and positive exactly
  when it is not.
* `sustainable_reproduction_budget`: output funds consumption, upkeep and
  replacement exactly when surplus covers the replacement need; the
  allocation identity consumption plus upkeep plus investment plus
  residual equals output; investment within surplus leaves a non-negative
  residual, so reproduction needs no outside inflow exactly there.
* `crisis_absorption`: the unabsorbed part of a shock is zero exactly
  when the shock is within the buffer and positive exactly when it is
  not; reserve after the shock is non-negative exactly when the shock is
  within the reserve; reserve plus surplus absorbs exactly the shocks up
  to their sum; absorption is monotone in the buffer.
* `recovery_dynamics`: one recovery period scales the gap by one minus
  the recovery rate and two periods by its square; at a rate in the open
  unit interval a positive gap strictly shrinks and stays positive, so
  recovery is asymptotic, not instant; capital moving a fraction of the
  way to target strictly rises toward it and the remaining distance
  scales by the same factor.
* `steady_state_convergence`: at a positive depreciation rate the steady
  capital investment over depreciation reproduces itself exactly; the
  deviation from steady capital scales by one minus depreciation each
  period; below steady capital, next capital is strictly between the
  stock and the steady level at depreciation in the open unit interval.
* `diversification`: the two-sector average lies between the smaller and
  larger sector outputs; a shock to one sector moves the average by
  exactly half the shock, strictly less than the concentrated loss at a
  positive shock; equal sector outputs give that output as the average.
* `redundancy`: if each capacity alone meets demand, either failure is
  survivable; total capacity meeting demand is exactly the sum condition;
  total capacity exactly equal to demand with both capacities positive
  means neither alone meets demand, so exact-fit redundancy is no
  redundancy at all.
* `viability_invariance`: a viable state -- capital at or above the
  minimum, reserve non-negative -- stays viable next period when
  investment covers replacement and the reserve draw is within the
  reserve; a shock keeps capital at or above the minimum exactly when it
  is within the capital margin above the minimum.
* `hysteresis_threshold`: net surplus after fixed upkeep and replacement
  is the output coefficient less depreciation, times capital, less fixed
  upkeep; at a coefficient above depreciation it is positive exactly when
  capital exceeds fixed upkeep over that difference, and monotone in
  capital. Below the threshold the same economy that reproduces at high
  capital runs a deficit at low capital.
* `reserve_rebuilding`: reserve after a shock plus two replenishment
  flows restores the stock exactly when the shock is within twice the
  flow, and three flows exactly when within three times; the required
  per-period flow over two periods is half the shock.
* `resilience_margin`: the margin, the smaller of reserve and surplus,
  bounds exactly the shocks both buffers absorb; the margin is positive
  exactly when both are positive; a shock within the margin leaves both
  reserve and surplus non-negative after absorption.
* `macroeconomic_viability_and_resilience` (headline, Milestone 16
  capstone): investment covering replacement reproduces capital, surplus
  covering replacement funds it from current output, reserve plus surplus
  absorbs shocks up to their sum, recovery shrinks the gap by the
  recovery factor, steady capital reproduces itself, diversification
  halves a one-sector shock, viability is invariant under replacement
  investment and a feasible draw, and shocks within the margin are
  absorbed by both buffers.
* `hysteresis_NEGATIVE` (NEGATIVE): at output coefficient `1 / 2`, fixed
  upkeep `30` and depreciation `1 / 10` the threshold capital is `75`;
  capital `100` runs net surplus `10` while capital `60` runs net
  surplus `-6` under identical parameters. A shock that pushes capital
  below the threshold changes the sign of reproduction itself, so
  recovery from below is not the mirror of decline from above.
* `repeated_shocks_NEGATIVE` (NEGATIVE): a reserve of `90` absorbs a
  shock of `50` and leaves `40`, so a second shock of `60` is short by
  `20` and the pair exceeds the reserve by `20`. Resilience sized for
  one crisis is not sized for the sequence, exactly as with the
  unreplenished reserve of Stage 1395.
* `zero_margin_viability_NEGATIVE` (NEGATIVE): capital exactly at the
  minimum, reserve exactly zero and investment exactly at replacement
  reproduce the economy today, yet every positive shock drives the
  reserve negative and capital below the minimum. Viability without
  margin is survival with no resilience at all.
* `cited_resilience_legs`: landed legs cited whole -- productive
  technology serving non-negative demand (Stages 872--877), the one-good
  steady stock and one-good failure boundary, demand falls keeping output
  non-negative and never rising, and unproductive technology serving no
  demand (Stage 1078).
* `witness_concrete`: capital `200`, depreciation `1 / 10`, replacement
  need `20`, investment `25`, next capital `205`, reproduction gap `0`;
  output `300`, consumption `180`, upkeep `40`, surplus `80`, budget
  `180 + 40 + 20 = 240` within output; reserve `90`, shock `50`, reserve
  after `40`, total buffer `170`, unabsorbed `0`, margin `80`;
  replenishment `25` twice restoring `90`; recovery rate `1 / 4`, target
  capital `240`, one recovery step to `210` with distance `30`; steady
  capital `250`; sector outputs `120` and `80`, average `100`; capacities
  `210` and `210` against demand `200`; minimum capital `150`, capital
  margin `50`; output coefficient `1 / 2`, fixed upkeep `30`, net surplus
  `50`.

**Supplied:** capital stock, depreciation rate, investment, output,
consumption, upkeep, reserve stock, shock and second shock, recovery
rate, target capital, two sector outputs, two capacities, demand, minimum
capital, fixed upkeep, output coefficient, replenishment.
**Derived:** next capital, replacement need, reproduction gap, surplus,
total buffer, unabsorbed shock, recovery gap scaling, steady capital and
deviation scaling, diversified output and shock halving, redundancy
conditions, viability invariance, hysteresis threshold, rebuilding
conditions, resilience margin, and all three NEGATIVEs.

**Built on.** `SelfReproduction` (Stages 872--877), `NetworkResilience`
(1078), cited as proved there, not re-derived. `ViabilityForever` (1275)
and neighbouring Milestone 16 stages 1392--1395 are prose-cited only, not
imported.

**Status: PARTIAL.** The viability and resilience arithmetic is complete
as stated for one capital stock, two sectors and the buffers above. Not
yet joined: stochastic shocks and the distribution of absorption
capacity, endogenous investment, saving and recovery rate, capital
heterogeneity and sectoral reallocation during recovery, price and wage
adjustment along the recovery path, ecological stocks beside produced
capital (Milestone 17), open-economy shocks (Milestone 18), the join of
the margin criterion to the all-horizons kernel of Stage 1275, join to
landed GE.

**Not claimed.** Thresholds are accounting boundaries at supplied
parameters, not measurements of any real economy's resilience; recovery
at a supplied rate is a path shape, not a forecast; viability here is
capital and reserve arithmetic, not welfare, legitimacy or ecological
sustainability; no number about any real economy, sector or crisis.
-/

namespace MacroeconomicViabilityAndResilience

noncomputable section

/-- One economy with one capital stock, two sectors and crisis buffers.
Each field on its own line with its own type. -/
structure ResilienceSystem where
  capitalStock : ℝ
  depreciationRate : ℝ
  investment : ℝ
  output : ℝ
  consumption : ℝ
  upkeep : ℝ
  reserveStock : ℝ
  shockSize : ℝ
  secondShockSize : ℝ
  recoveryRate : ℝ
  targetCapital : ℝ
  sectorOutput1 : ℝ
  sectorOutput2 : ℝ
  capacity1 : ℝ
  capacity2 : ℝ
  demand : ℝ
  minimumCapital : ℝ
  fixedUpkeep : ℝ
  outputCoefficient : ℝ
  replenishment : ℝ

#print axioms MacroeconomicViabilityAndResilience.ResilienceSystem

/-- Next capital: undepreciated capital plus investment. -/
def nextCapitalOf (depreciation : ℝ) (capital : ℝ) (investment : ℝ) : ℝ :=
  (1 - depreciation) * capital + investment

#print axioms MacroeconomicViabilityAndResilience.nextCapitalOf

/-- Replacement need: depreciation rate times the stock. -/
def replacementNeedOf (depreciation : ℝ) (capital : ℝ) : ℝ :=
  depreciation * capital

#print axioms MacroeconomicViabilityAndResilience.replacementNeedOf

/-- Reproduction gap: replacement need above investment, floored at
zero. -/
def reproductionGapOf (depreciation : ℝ) (capital : ℝ)
    (investment : ℝ) : ℝ :=
  max (depreciation * capital - investment) 0

#print axioms MacroeconomicViabilityAndResilience.reproductionGapOf

/-- Surplus: output above consumption and upkeep. -/
def surplusOf (output : ℝ) (consumption : ℝ) (upkeep : ℝ) : ℝ :=
  output - consumption - upkeep

#print axioms MacroeconomicViabilityAndResilience.surplusOf

/-- Unabsorbed shock: shock above buffer, floored at zero. -/
def unabsorbedOf (shock : ℝ) (buffer : ℝ) : ℝ :=
  max (shock - buffer) 0

#print axioms MacroeconomicViabilityAndResilience.unabsorbedOf

/-- Gap after one recovery period at the recovery rate. -/
def recoveryGapOf (rate : ℝ) (gap : ℝ) : ℝ :=
  (1 - rate) * gap

#print axioms MacroeconomicViabilityAndResilience.recoveryGapOf

/-- Steady capital at given investment and depreciation. -/
def steadyCapitalOf (investment : ℝ) (depreciation : ℝ) : ℝ :=
  investment / depreciation

#print axioms MacroeconomicViabilityAndResilience.steadyCapitalOf

/-- Net surplus after fixed upkeep and replacement. -/
def netSurplusOf (coefficient : ℝ) (fixed : ℝ) (depreciation : ℝ)
    (capital : ℝ) : ℝ :=
  coefficient * capital - fixed - depreciation * capital

#print axioms MacroeconomicViabilityAndResilience.netSurplusOf

/-- Viable state: capital at or above the minimum and reserve
non-negative. -/
def ViableAt (minimum : ℝ) (capital : ℝ) (reserve : ℝ) : Prop :=
  minimum ≤ capital ∧ 0 ≤ reserve

#print axioms MacroeconomicViabilityAndResilience.ViableAt

/-- The system's next capital. -/
def nextCapital (c : ResilienceSystem) : ℝ :=
  nextCapitalOf c.depreciationRate c.capitalStock c.investment

#print axioms MacroeconomicViabilityAndResilience.nextCapital

/-- The system's replacement need. -/
def replacementNeed (c : ResilienceSystem) : ℝ :=
  replacementNeedOf c.depreciationRate c.capitalStock

#print axioms MacroeconomicViabilityAndResilience.replacementNeed

/-- The system's surplus. -/
def surplus (c : ResilienceSystem) : ℝ :=
  surplusOf c.output c.consumption c.upkeep

#print axioms MacroeconomicViabilityAndResilience.surplus

/-- Total crisis buffer: reserve plus surplus. -/
def totalBuffer (c : ResilienceSystem) : ℝ :=
  c.reserveStock + surplus c

#print axioms MacroeconomicViabilityAndResilience.totalBuffer

/-- Resilience margin: the smaller of reserve and surplus. -/
def resilienceMargin (c : ResilienceSystem) : ℝ :=
  min c.reserveStock (surplus c)

#print axioms MacroeconomicViabilityAndResilience.resilienceMargin

/-- Diversified output: the two-sector average. -/
def diversifiedOutput (c : ResilienceSystem) : ℝ :=
  (c.sectorOutput1 + c.sectorOutput2) / 2

#print axioms MacroeconomicViabilityAndResilience.diversifiedOutput

/-- The concrete witness system. -/
def witnessSystem : ResilienceSystem where
  capitalStock := 200
  depreciationRate := 1 / 10
  investment := 25
  output := 300
  consumption := 180
  upkeep := 40
  reserveStock := 90
  shockSize := 50
  secondShockSize := 60
  recoveryRate := 1 / 4
  targetCapital := 240
  sectorOutput1 := 120
  sectorOutput2 := 80
  capacity1 := 210
  capacity2 := 210
  demand := 200
  minimumCapital := 150
  fixedUpkeep := 30
  outputCoefficient := 1 / 2
  replenishment := 25

#print axioms MacroeconomicViabilityAndResilience.witnessSystem


/-- **Capital reproduction threshold.** Next capital minus the stock is
investment minus replacement need; next capital is at least the stock
exactly when investment covers need, equal exactly at equality, below by
exactly the reproduction gap when short and above by exactly the excess
when not; the gap is zero exactly when covered, positive exactly when
not. -/
theorem capital_reproduction_threshold (c : ResilienceSystem) :
    (nextCapital c - c.capitalStock = c.investment - replacementNeed c) ∧
    (c.capitalStock ≤ nextCapital c ↔ replacementNeed c ≤ c.investment) ∧
    (nextCapital c = c.capitalStock ↔ c.investment = replacementNeed c) ∧
    (c.investment ≤ replacementNeed c →
      nextCapital c = c.capitalStock -
        reproductionGapOf c.depreciationRate c.capitalStock c.investment) ∧
    (replacementNeed c ≤ c.investment →
      nextCapital c = c.capitalStock + (c.investment - replacementNeed c)) ∧
    (reproductionGapOf c.depreciationRate c.capitalStock c.investment = 0 ↔
      replacementNeed c ≤ c.investment) ∧
    (0 < reproductionGapOf c.depreciationRate c.capitalStock c.investment ↔
      c.investment < replacementNeed c) := by
  have hdiff : nextCapital c - c.capitalStock =
      c.investment - replacementNeed c := by
    unfold nextCapital nextCapitalOf replacementNeed replacementNeedOf
    ring
  refine ⟨hdiff, by constructor <;> intro h <;> linarith [hdiff],
    by constructor <;> intro h <;> linarith [hdiff], ?_, ?_, ?_, ?_⟩
  · intro hshort
    unfold nextCapital nextCapitalOf reproductionGapOf replacementNeed
      replacementNeedOf at *
    rw [max_eq_left (by linarith :
      (0 : ℝ) ≤ c.depreciationRate * c.capitalStock - c.investment)]
    ring
  · intro hcover
    linarith [hdiff]
  · unfold reproductionGapOf replacementNeed replacementNeedOf
    constructor
    · intro h
      by_contra hcon
      have hlt : c.investment < c.depreciationRate * c.capitalStock :=
        lt_of_not_ge hcon
      rw [max_eq_left (by linarith :
        (0 : ℝ) ≤ c.depreciationRate * c.capitalStock - c.investment)] at h
      linarith
    · intro h
      exact max_eq_right (by linarith :
        c.depreciationRate * c.capitalStock - c.investment ≤ 0)
  · unfold reproductionGapOf replacementNeed replacementNeedOf
    constructor
    · intro h
      by_contra hcon
      have hle : c.depreciationRate * c.capitalStock ≤ c.investment :=
        le_of_not_gt hcon
      rw [max_eq_right (by linarith :
        c.depreciationRate * c.capitalStock - c.investment ≤ 0)] at h
      exact lt_irrefl 0 h
    · intro h
      rw [max_eq_left (by linarith :
        (0 : ℝ) ≤ c.depreciationRate * c.capitalStock - c.investment)]
      linarith

#print axioms MacroeconomicViabilityAndResilience.capital_reproduction_threshold

/-- **Sustainable reproduction budget.** Output funds consumption, upkeep
and replacement exactly when surplus covers the replacement need; the
allocation identity holds for every investment; investment within surplus
leaves a non-negative residual and reproduction is funded with no outside
inflow exactly there. -/
theorem sustainable_reproduction_budget (c : ResilienceSystem) :
    (c.consumption + c.upkeep + replacementNeed c ≤ c.output ↔
      replacementNeed c ≤ surplus c) ∧
    (∀ investment : ℝ, c.consumption + c.upkeep + investment +
      (surplus c - investment) = c.output) ∧
    (c.investment ≤ surplus c → 0 ≤ surplus c - c.investment) ∧
    (replacementNeed c ≤ surplus c →
      c.consumption + c.upkeep + replacementNeed c +
        (surplus c - replacementNeed c) = c.output ∧
      0 ≤ surplus c - replacementNeed c) ∧
    (surplus c = c.output - c.consumption - c.upkeep) := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · unfold surplus surplusOf
    constructor <;> intro h <;> linarith
  · intro investment
    unfold surplus surplusOf
    ring
  · intro hle
    linarith
  · intro hcover
    unfold surplus surplusOf at *
    exact ⟨by ring, by linarith⟩

#print axioms MacroeconomicViabilityAndResilience.sustainable_reproduction_budget

/-- **Crisis absorption.** The unabsorbed shock is zero exactly when the
shock is within the buffer, positive exactly when it is not, and shock
minus buffer when it exceeds it; reserve after the shock is non-negative
exactly when the shock is within the reserve; reserve plus surplus
absorbs exactly shocks up to their sum; unabsorbed is antitone in the
buffer. -/
theorem crisis_absorption (c : ResilienceSystem) :
    (∀ shock : ℝ, ∀ buffer : ℝ,
      unabsorbedOf shock buffer = 0 ↔ shock ≤ buffer) ∧
    (∀ shock : ℝ, ∀ buffer : ℝ,
      0 < unabsorbedOf shock buffer ↔ buffer < shock) ∧
    (∀ shock : ℝ, ∀ buffer : ℝ, buffer ≤ shock →
      unabsorbedOf shock buffer = shock - buffer) ∧
    (0 ≤ c.reserveStock - c.shockSize ↔ c.shockSize ≤ c.reserveStock) ∧
    (unabsorbedOf c.shockSize (totalBuffer c) = 0 ↔
      c.shockSize ≤ c.reserveStock + surplus c) ∧
    (∀ buffer₁ : ℝ, ∀ buffer₂ : ℝ, buffer₁ ≤ buffer₂ →
      unabsorbedOf c.shockSize buffer₂ ≤ unabsorbedOf c.shockSize buffer₁) := by
  have hzero : ∀ shock : ℝ, ∀ buffer : ℝ,
      unabsorbedOf shock buffer = 0 ↔ shock ≤ buffer := by
    intro shock buffer
    unfold unabsorbedOf
    constructor
    · intro h
      by_contra hcon
      have hlt : buffer < shock := lt_of_not_ge hcon
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ shock - buffer)] at h
      linarith
    · intro h
      exact max_eq_right (by linarith : shock - buffer ≤ 0)
  refine ⟨hzero, ?_, ?_, by constructor <;> intro h <;> linarith, ?_, ?_⟩
  · intro shock buffer
    unfold unabsorbedOf
    constructor
    · intro h
      by_contra hcon
      have hle : shock ≤ buffer := le_of_not_gt hcon
      rw [max_eq_right (by linarith : shock - buffer ≤ 0)] at h
      exact lt_irrefl 0 h
    · intro h
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ shock - buffer)]
      linarith
  · intro shock buffer hle
    unfold unabsorbedOf
    exact max_eq_left (by linarith : (0 : ℝ) ≤ shock - buffer)
  · unfold totalBuffer
    exact hzero c.shockSize (c.reserveStock + surplus c)
  · intro buffer₁ buffer₂ hle
    unfold unabsorbedOf
    exact max_le_max (by linarith) le_rfl

#print axioms MacroeconomicViabilityAndResilience.crisis_absorption

/-- **Recovery dynamics.** One period scales the gap by one minus the
recovery rate, two periods by its square; at a rate in the open unit
interval a positive gap strictly shrinks and stays positive; capital
moving the recovery fraction toward target leaves distance scaled by the
same factor and strictly rises when below target. -/
theorem recovery_dynamics (c : ResilienceSystem) :
    (∀ gap : ℝ, recoveryGapOf c.recoveryRate gap =
      (1 - c.recoveryRate) * gap) ∧
    (∀ gap : ℝ, recoveryGapOf c.recoveryRate
        (recoveryGapOf c.recoveryRate gap) =
      (1 - c.recoveryRate) ^ 2 * gap) ∧
    (∀ gap : ℝ, 0 < gap → 0 < c.recoveryRate → c.recoveryRate < 1 →
      recoveryGapOf c.recoveryRate gap < gap ∧
      0 < recoveryGapOf c.recoveryRate gap) ∧
    (c.targetCapital - (c.capitalStock +
        c.recoveryRate * (c.targetCapital - c.capitalStock)) =
      (1 - c.recoveryRate) * (c.targetCapital - c.capitalStock)) ∧
    (c.capitalStock < c.targetCapital → 0 < c.recoveryRate →
      c.recoveryRate < 1 →
      c.capitalStock < c.capitalStock +
          c.recoveryRate * (c.targetCapital - c.capitalStock) ∧
      c.capitalStock + c.recoveryRate * (c.targetCapital - c.capitalStock) <
        c.targetCapital) := by
  refine ⟨fun gap : ℝ => rfl, ?_, ?_, by ring, ?_⟩
  · intro gap
    unfold recoveryGapOf
    ring
  · intro gap hgap hrate0 hrate1
    unfold recoveryGapOf
    constructor
    · nlinarith [mul_pos hrate0 hgap]
    · exact mul_pos (by linarith) hgap
  · intro hbelow hrate0 hrate1
    constructor
    · nlinarith [mul_pos hrate0
        (show (0 : ℝ) < c.targetCapital - c.capitalStock by linarith)]
    · nlinarith [mul_pos (show (0 : ℝ) < 1 - c.recoveryRate by linarith)
        (show (0 : ℝ) < c.targetCapital - c.capitalStock by linarith)]

#print axioms MacroeconomicViabilityAndResilience.recovery_dynamics

/-- **Steady state convergence.** At positive depreciation the steady
capital reproduces itself exactly; deviation from steady capital scales
by one minus depreciation; below steady capital at depreciation in the
open unit interval, next capital is strictly between stock and steady
level. -/
theorem steady_state_convergence (c : ResilienceSystem) :
    (0 < c.depreciationRate →
      nextCapitalOf c.depreciationRate
          (steadyCapitalOf c.investment c.depreciationRate) c.investment =
        steadyCapitalOf c.investment c.depreciationRate) ∧
    (0 < c.depreciationRate →
      nextCapital c - steadyCapitalOf c.investment c.depreciationRate =
        (1 - c.depreciationRate) *
          (c.capitalStock -
            steadyCapitalOf c.investment c.depreciationRate)) ∧
    (0 < c.depreciationRate → c.depreciationRate < 1 →
      c.capitalStock < steadyCapitalOf c.investment c.depreciationRate →
      c.capitalStock < nextCapital c ∧
      nextCapital c < steadyCapitalOf c.investment c.depreciationRate) := by
  have hsteady : 0 < c.depreciationRate →
      c.depreciationRate *
          steadyCapitalOf c.investment c.depreciationRate = c.investment := by
    intro hdepr
    unfold steadyCapitalOf
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro hdepr
    unfold nextCapitalOf
    have h := hsteady hdepr
    linear_combination -h
  · intro hdepr
    unfold nextCapital nextCapitalOf
    have h := hsteady hdepr
    linear_combination -h
  · intro hdepr0 hdepr1 hbelow
    have hdev : nextCapital c -
        steadyCapitalOf c.investment c.depreciationRate =
        (1 - c.depreciationRate) *
          (c.capitalStock -
            steadyCapitalOf c.investment c.depreciationRate) := by
      unfold nextCapital nextCapitalOf
      have h := hsteady hdepr0
      linear_combination -h
    have hneed : replacementNeed c < c.investment := by
      have hbelow' : c.capitalStock <
          c.investment / c.depreciationRate := hbelow
      rw [lt_div_iff₀ hdepr0] at hbelow'
      unfold replacementNeed replacementNeedOf
      linarith [mul_comm c.capitalStock c.depreciationRate]
    constructor
    · have hdiff := (capital_reproduction_threshold c).1
      linarith [hdiff, hneed]
    · nlinarith [mul_pos (show (0 : ℝ) < 1 - c.depreciationRate by linarith)
        (show (0 : ℝ) < steadyCapitalOf c.investment c.depreciationRate -
          c.capitalStock by linarith), hdev]


#print axioms MacroeconomicViabilityAndResilience.steady_state_convergence

/-- **Diversification.** The two-sector average lies between the smaller
and the larger sector output; a shock to the first sector moves the
average by exactly half the shock, strictly less than the concentrated
loss at a positive shock; equal outputs average to themselves. -/
theorem diversification (c : ResilienceSystem) :
    (min c.sectorOutput1 c.sectorOutput2 ≤ diversifiedOutput c) ∧
    (diversifiedOutput c ≤ max c.sectorOutput1 c.sectorOutput2) ∧
    (∀ shock : ℝ, ((c.sectorOutput1 - shock) + c.sectorOutput2) / 2 =
      diversifiedOutput c - shock / 2) ∧
    (∀ shock : ℝ, 0 < shock → shock / 2 < shock) ∧
    (c.sectorOutput1 = c.sectorOutput2 →
      diversifiedOutput c = c.sectorOutput1) ∧
    (∀ shock : ℝ, diversifiedOutput c -
        ((c.sectorOutput1 - shock) + c.sectorOutput2) / 2 = shock / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold diversifiedOutput
    rcases le_total c.sectorOutput1 c.sectorOutput2 with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  · unfold diversifiedOutput
    rcases le_total c.sectorOutput1 c.sectorOutput2 with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  · intro shock
    unfold diversifiedOutput
    ring
  · intro shock hshock
    linarith
  · intro heq
    unfold diversifiedOutput
    rw [← heq]
    ring
  · intro shock
    unfold diversifiedOutput
    ring

#print axioms MacroeconomicViabilityAndResilience.diversification

/-- **Redundancy.** Each capacity meeting demand makes either failure
survivable at non-negative demand; total capacity is the sum; total
capacity exactly demand with
both capacities positive means neither alone meets demand. -/
theorem redundancy (c : ResilienceSystem) :
    (0 ≤ c.demand → c.demand ≤ c.capacity1 → c.demand ≤ c.capacity2 →
      c.demand ≤ c.capacity1 ∧ c.demand ≤ c.capacity2 ∧
      c.demand ≤ c.capacity1 + c.capacity2) ∧
    (c.capacity1 + c.capacity2 = c.demand → 0 < c.capacity1 →
      0 < c.capacity2 → c.capacity1 < c.demand ∧ c.capacity2 < c.demand) ∧
    (c.demand ≤ c.capacity1 + c.capacity2 ↔
      c.demand - c.capacity1 ≤ c.capacity2) ∧
    (∀ extra : ℝ, 0 ≤ extra →
      c.demand ≤ c.capacity1 + c.capacity2 →
      c.demand ≤ c.capacity1 + (c.capacity2 + extra)) := by
  refine ⟨?_, ?_, by constructor <;> intro h <;> linarith, ?_⟩
  · intro hd h1 h2
    exact ⟨h1, h2, by linarith⟩
  · intro htotal h1 h2
    constructor <;> linarith
  · intro extra hextra htotal
    linarith

#print axioms MacroeconomicViabilityAndResilience.redundancy

/-- **Viability invariance.** A viable state stays viable next period when
investment covers replacement and the reserve draw is within the reserve;
a shock keeps capital at or above the minimum exactly when it is within
the capital margin; viability is exactly its two conditions. -/
theorem viability_invariance (c : ResilienceSystem) :
    (ViableAt c.minimumCapital c.capitalStock c.reserveStock →
      replacementNeed c ≤ c.investment →
      ∀ draw : ℝ, draw ≤ c.reserveStock →
      ViableAt c.minimumCapital (nextCapital c) (c.reserveStock - draw)) ∧
    (∀ shock : ℝ, c.minimumCapital ≤ c.capitalStock - shock ↔
      shock ≤ c.capitalStock - c.minimumCapital) ∧
    (ViableAt c.minimumCapital c.capitalStock c.reserveStock ↔
      c.minimumCapital ≤ c.capitalStock ∧ 0 ≤ c.reserveStock) ∧
    (ViableAt c.minimumCapital c.capitalStock c.reserveStock →
      c.shockSize ≤ c.capitalStock - c.minimumCapital →
      c.shockSize ≤ c.reserveStock →
      ViableAt c.minimumCapital (c.capitalStock - c.shockSize)
        (c.reserveStock - c.shockSize)) := by
  refine ⟨?_, ?_, Iff.rfl, ?_⟩
  · intro hviable hcover draw hdraw
    have hviable' : c.minimumCapital ≤ c.capitalStock ∧
        0 ≤ c.reserveStock := hviable
    have hnext : c.capitalStock ≤ nextCapital c :=
      (capital_reproduction_threshold c).2.1.2 hcover
    exact ⟨le_trans hviable'.1 hnext, by linarith [hviable'.2]⟩
  · intro shock
    constructor <;> intro h <;> linarith
  · intro hviable hcapital hreserve
    exact ⟨by linarith, by linarith⟩

#print axioms MacroeconomicViabilityAndResilience.viability_invariance

/-- **Hysteresis threshold.** Net surplus is coefficient less depreciation
times capital less fixed upkeep; at a coefficient above depreciation it
is positive exactly when capital exceeds fixed upkeep over that
difference, negative exactly below it, and monotone in capital. -/
theorem hysteresis_threshold (c : ResilienceSystem) :
    (∀ capital : ℝ, netSurplusOf c.outputCoefficient c.fixedUpkeep
        c.depreciationRate capital =
      (c.outputCoefficient - c.depreciationRate) * capital -
        c.fixedUpkeep) ∧
    (∀ capital : ℝ, c.depreciationRate < c.outputCoefficient →
      (0 < netSurplusOf c.outputCoefficient c.fixedUpkeep
          c.depreciationRate capital ↔
        c.fixedUpkeep / (c.outputCoefficient - c.depreciationRate) <
          capital)) ∧
    (∀ capital : ℝ, c.depreciationRate < c.outputCoefficient →
      (netSurplusOf c.outputCoefficient c.fixedUpkeep
          c.depreciationRate capital < 0 ↔
        capital < c.fixedUpkeep /
          (c.outputCoefficient - c.depreciationRate))) ∧
    (∀ capital₁ : ℝ, ∀ capital₂ : ℝ, capital₁ ≤ capital₂ →
      c.depreciationRate ≤ c.outputCoefficient →
      netSurplusOf c.outputCoefficient c.fixedUpkeep c.depreciationRate
          capital₁ ≤
        netSurplusOf c.outputCoefficient c.fixedUpkeep c.depreciationRate
          capital₂) := by
  have hform : ∀ capital : ℝ, netSurplusOf c.outputCoefficient
        c.fixedUpkeep c.depreciationRate capital =
      (c.outputCoefficient - c.depreciationRate) * capital -
        c.fixedUpkeep := by
    intro capital
    unfold netSurplusOf
    ring
  refine ⟨hform, ?_, ?_, ?_⟩
  · intro capital hcoeff
    rw [hform capital, div_lt_iff₀ (by linarith :
      (0 : ℝ) < c.outputCoefficient - c.depreciationRate)]
    constructor <;> intro h <;>
      linarith [mul_comm capital (c.outputCoefficient - c.depreciationRate)]
  · intro capital hcoeff
    rw [hform capital, lt_div_iff₀ (by linarith :
      (0 : ℝ) < c.outputCoefficient - c.depreciationRate)]
    constructor <;> intro h <;>
      linarith [mul_comm capital (c.outputCoefficient - c.depreciationRate)]
  · intro capital₁ capital₂ hle hcoeff
    rw [hform capital₁, hform capital₂]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤
        c.outputCoefficient - c.depreciationRate by linarith)
      (show (0 : ℝ) ≤ capital₂ - capital₁ by linarith)]

#print axioms MacroeconomicViabilityAndResilience.hysteresis_threshold

/-- **Reserve rebuilding.** Reserve after a shock plus two replenishment
flows restores at least the stock exactly when the shock is within twice
the flow, three flows exactly when within three times; half the shock
per period over two periods exactly restores it. -/
theorem reserve_rebuilding (c : ResilienceSystem) :
    (c.reserveStock ≤ c.reserveStock - c.shockSize + 2 * c.replenishment ↔
      c.shockSize ≤ 2 * c.replenishment) ∧
    (c.reserveStock ≤ c.reserveStock - c.shockSize + 3 * c.replenishment ↔
      c.shockSize ≤ 3 * c.replenishment) ∧
    (c.reserveStock - c.shockSize + 2 * (c.shockSize / 2) =
      c.reserveStock) ∧
    (∀ flow : ℝ, c.shockSize ≤ 2 * flow → flow ≤ c.replenishment →
      c.shockSize ≤ 2 * c.replenishment) := by
  refine ⟨by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith, by ring, ?_⟩
  intro flow hshock hflow
  linarith

#print axioms MacroeconomicViabilityAndResilience.reserve_rebuilding

/-- **Resilience margin.** A shock is within the margin exactly when it is
within both reserve and surplus; the margin is positive exactly when both
are positive; a shock within the margin leaves both buffers non-negative
and, at non-negative surplus, is absorbed by the total buffer. -/
theorem resilience_margin (c : ResilienceSystem) :
    (∀ shock : ℝ, shock ≤ resilienceMargin c ↔
      shock ≤ c.reserveStock ∧ shock ≤ surplus c) ∧
    (0 < resilienceMargin c ↔ 0 < c.reserveStock ∧ 0 < surplus c) ∧
    (c.shockSize ≤ resilienceMargin c →
      0 ≤ c.reserveStock - c.shockSize ∧ 0 ≤ surplus c - c.shockSize) ∧
    (0 ≤ surplus c → c.shockSize ≤ resilienceMargin c →
      unabsorbedOf c.shockSize (totalBuffer c) = 0) ∧
    (resilienceMargin c ≤ c.reserveStock ∧
      resilienceMargin c ≤ surplus c) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨min_le_left c.reserveStock (surplus c),
    min_le_right c.reserveStock (surplus c)⟩⟩
  · intro shock
    unfold resilienceMargin
    exact le_min_iff
  · unfold resilienceMargin
    constructor
    · intro h
      exact ⟨lt_of_lt_of_le h (min_le_left c.reserveStock (surplus c)),
        lt_of_lt_of_le h (min_le_right c.reserveStock (surplus c))⟩
    · intro h
      exact lt_min h.1 h.2
  · intro hshock
    have hboth : c.shockSize ≤ c.reserveStock ∧ c.shockSize ≤ surplus c := by
      unfold resilienceMargin at hshock
      exact ⟨le_trans hshock (min_le_left c.reserveStock (surplus c)),
        le_trans hshock (min_le_right c.reserveStock (surplus c))⟩
    exact ⟨by linarith [hboth.1], by linarith [hboth.2]⟩
  · intro hsurplus hshock
    have hboth : c.shockSize ≤ c.reserveStock ∧ c.shockSize ≤ surplus c := by
      unfold resilienceMargin at hshock
      exact ⟨le_trans hshock (min_le_left c.reserveStock (surplus c)),
        le_trans hshock (min_le_right c.reserveStock (surplus c))⟩
    unfold totalBuffer
    have habsorb := (crisis_absorption c).1 c.shockSize
      (c.reserveStock + surplus c)
    exact habsorb.2 (by linarith [hboth.1, hsurplus])

#print axioms MacroeconomicViabilityAndResilience.resilience_margin

/-- **Headline: macroeconomic viability and resilience, Milestone 16
capstone.** Investment covering replacement reproduces capital; surplus
covering replacement funds reproduction from current output; reserve plus
surplus absorbs shocks up to their sum; recovery shrinks a positive gap;
steady capital reproduces itself; diversification halves a one-sector
shock; viability is invariant under replacement investment and a feasible
draw; shocks within the margin are absorbed by both buffers. -/
theorem macroeconomic_viability_and_resilience (c : ResilienceSystem) :
    (replacementNeed c ≤ c.investment →
      c.capitalStock ≤ nextCapital c ∧
      reproductionGapOf c.depreciationRate c.capitalStock c.investment =
        0) ∧
    (replacementNeed c ≤ surplus c →
      c.consumption + c.upkeep + replacementNeed c ≤ c.output) ∧
    (c.shockSize ≤ c.reserveStock + surplus c →
      unabsorbedOf c.shockSize (totalBuffer c) = 0) ∧
    (∀ gap : ℝ, 0 < gap → 0 < c.recoveryRate → c.recoveryRate < 1 →
      recoveryGapOf c.recoveryRate gap < gap) ∧
    (0 < c.depreciationRate →
      nextCapitalOf c.depreciationRate
          (steadyCapitalOf c.investment c.depreciationRate) c.investment =
        steadyCapitalOf c.investment c.depreciationRate) ∧
    (∀ shock : ℝ, diversifiedOutput c -
        ((c.sectorOutput1 - shock) + c.sectorOutput2) / 2 = shock / 2) ∧
    (ViableAt c.minimumCapital c.capitalStock c.reserveStock →
      replacementNeed c ≤ c.investment →
      ∀ draw : ℝ, draw ≤ c.reserveStock →
      ViableAt c.minimumCapital (nextCapital c) (c.reserveStock - draw)) ∧
    (c.shockSize ≤ resilienceMargin c →
      0 ≤ c.reserveStock - c.shockSize ∧ 0 ≤ surplus c - c.shockSize) := by
  have hcapital := capital_reproduction_threshold c
  have hbudget := sustainable_reproduction_budget c
  have habsorb := crisis_absorption c
  have hrecovery := recovery_dynamics c
  have hsteady := steady_state_convergence c
  have hdiversify := diversification c
  have hviable := viability_invariance c
  have hmargin := resilience_margin c
  refine ⟨?_, ?_, ?_, ?_, hsteady.1, hdiversify.2.2.2.2.2, hviable.1,
    hmargin.2.2.1⟩
  · intro hcover
    exact ⟨hcapital.2.1.2 hcover, hcapital.2.2.2.2.2.1.2 hcover⟩
  · intro hcover
    exact hbudget.1.2 hcover
  · intro hshock
    exact habsorb.2.2.2.2.1.2 hshock
  · intro gap hgap hrate0 hrate1
    exact (hrecovery.2.2.1 gap hgap hrate0 hrate1).1

#print axioms MacroeconomicViabilityAndResilience.macroeconomic_viability_and_resilience

/-- **NEGATIVE: hysteresis below the threshold capital.** At coefficient
`1 / 2`, fixed upkeep `30` and depreciation `1 / 10` the threshold is
`75`; capital `100` has net surplus `10`, capital `60` has net surplus
`-6`, under identical parameters; in general net surplus is negative
exactly below the threshold. -/
theorem hysteresis_NEGATIVE :
    (netSurplusOf (1 / 2) 30 (1 / 10) 100 = 10) ∧
    (0 < netSurplusOf (1 / 2) 30 (1 / 10) 100) ∧
    (netSurplusOf (1 / 2) 30 (1 / 10) 60 = -6) ∧
    (netSurplusOf (1 / 2) 30 (1 / 10) 60 < 0) ∧
    ((30 : ℝ) / ((1 / 2) - (1 / 10)) = 75) ∧
    ((60 : ℝ) < 75 ∧ (75 : ℝ) < 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [netSurplusOf]

#print axioms MacroeconomicViabilityAndResilience.hysteresis_NEGATIVE

/-- **NEGATIVE: resilience for one crisis is not resilience for the
sequence.** A reserve of `90` absorbs a shock of `50`, leaving `40`; a
second shock of `60` is then short by `20`, and the pair exceeds the
reserve by `20`; in general two shocks above the reserve leave the second
partly unabsorbed after the first is absorbed. -/
theorem repeated_shocks_NEGATIVE :
    (unabsorbedOf 50 90 = 0) ∧
    ((90 : ℝ) - 50 = 40) ∧
    (unabsorbedOf 60 (90 - 50) = 20) ∧
    (0 < unabsorbedOf 60 (90 - 50)) ∧
    ((50 : ℝ) + 60 - 90 = 20) ∧
    (∀ reserve : ℝ, ∀ shock₁ : ℝ, ∀ shock₂ : ℝ,
      shock₁ ≤ reserve → reserve < shock₁ + shock₂ →
      0 < unabsorbedOf shock₂ (reserve - shock₁)) := by
  refine ⟨by norm_num [unabsorbedOf], by norm_num,
    by norm_num [unabsorbedOf], by norm_num [unabsorbedOf], by norm_num, ?_⟩
  intro reserve shock₁ shock₂ hfirst hpair
  unfold unabsorbedOf
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ shock₂ - (reserve - shock₁))]
  linarith

#print axioms MacroeconomicViabilityAndResilience.repeated_shocks_NEGATIVE

/-- **NEGATIVE: viability without margin is survival with no resilience.**
Capital exactly at the minimum `150`, reserve exactly `0` and investment
exactly at replacement reproduce the state today, yet every positive
shock drives the reserve negative and capital below the minimum. -/
theorem zero_margin_viability_NEGATIVE :
    (ViableAt 150 150 0) ∧
    (nextCapitalOf (1 / 10) 150 15 = 150) ∧
    (reproductionGapOf (1 / 10) 150 15 = 0) ∧
    (∀ shock : ℝ, 0 < shock → (0 : ℝ) - shock < 0) ∧
    (∀ shock : ℝ, 0 < shock → 150 - shock < 150) ∧
    (∀ shock : ℝ, 0 < shock → ¬ ViableAt 150 (150 - shock) (0 - shock)) := by
  refine ⟨⟨le_rfl, le_rfl⟩, by norm_num [nextCapitalOf],
    by norm_num [reproductionGapOf], ?_, ?_, ?_⟩
  · intro shock hshock
    linarith
  · intro shock hshock
    linarith
  · intro shock hshock hviable
    have hviable' : (150 : ℝ) ≤ 150 - shock ∧ (0 : ℝ) ≤ 0 - shock :=
      hviable
    linarith [hviable'.2]

#print axioms MacroeconomicViabilityAndResilience.zero_margin_viability_NEGATIVE

/-- **Cited landed legs.** Stages 872--877: a productive technology
serves non-negative final demand with non-negative gross output; the
one-good steady stock; a one-good economy with unit input coefficient
reproduces no positive consumption. Stage 1078: after a demand fall
output stays non-negative and never rises; an unproductive technology
serves no demand. -/
theorem cited_resilience_legs {G : Type} [Fintype G] :
    (∀ A : G → G → ℝ, (∀ g : G, ∀ j : G, 0 ≤ A g j) →
        SelfReproduction.Productive A →
        ∀ c : G → ℝ, (∀ g : G, 0 ≤ c g) →
        ∃ x : G → ℝ, (∀ g : G, 0 ≤ x g) ∧
          ∀ g : G, x g = SelfReproduction.mulVec A x g + c g) ∧
    (∀ a : ℝ, ∀ c : ℝ, a < 1 → c / (1 - a) = a * (c / (1 - a)) + c) ∧
    (∀ c : ℝ, 0 < c →
      ¬ ∃ x : Unit → ℝ, (∀ g : Unit, 0 ≤ x g) ∧
        ∀ g : Unit, x g =
          SelfReproduction.mulVec (fun _ _ : Unit => (1 : ℝ)) x g + c) ∧
    (∀ A : G → G → ℝ, (∀ g : G, ∀ j : G, 0 ≤ A g j) →
        SelfReproduction.Productive A →
        ∀ c : G → ℝ, ∀ c' : G → ℝ, ∀ x : G → ℝ, ∀ x' : G → ℝ,
        (∀ g : G, 0 ≤ c' g) → (∀ g : G, c' g ≤ c g) →
        (∀ g : G, x g = SelfReproduction.mulVec A x g + c g) →
        (∀ g : G, x' g = SelfReproduction.mulVec A x' g + c' g) →
        ∀ g : G, 0 ≤ x' g ∧ x' g ≤ x g) ∧
    (∀ A : G → G → ℝ, ∀ q : G → ℝ, ∀ c : G → ℝ,
        (∀ j : G, q j ≤ SelfReproduction.vecMul q A j) →
        0 < ∑ g : G, q g * c g →
        ¬ ∃ x : G → ℝ, (∀ g : G, 0 ≤ x g) ∧
          ∀ g : G, x g = SelfReproduction.mulVec A x g + c g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA hP c hc
    exact SelfReproduction.leontief_solution (A := A) (c := c) hA hP hc
  · intro a c ha
    exact SelfReproduction.one_good_stock (a := a) (c := c) ha
  · intro c hc
    exact SelfReproduction.no_reproduction_one_good (c := c) hc
  · intro A hA hP c c' x x' hc' hcc hx hx' g
    exact NetworkResilience.demand_drop_bounded (A := A) (c := c) (c' := c')
      (x := x) (x' := x') hA hP hc' hcc hx hx' g
  · intro A q c hqA hqc
    exact NetworkResilience.unproductive_fails (A := A) (q := q) (c := c)
      hqA hqc

#print axioms MacroeconomicViabilityAndResilience.cited_resilience_legs

/-- **Concrete witness.** Capital `200`, depreciation `1 / 10`, need `20`,
investment `25`, next capital `205`, gap `0`; output `300`, consumption
`180`, upkeep `40`, surplus `80`; reserve `90`, shock `50`, after `40`,
buffer `170`, unabsorbed `0`, margin `80`; replenishment `25` twice
restoring `90`; recovery rate `1 / 4` toward target `240` reaching `210`
with distance `30`; steady capital `250`; sectors `120` and `80`
averaging `100`; capacities `210` each against demand `200`; minimum
`150`, margin of capital `50`; coefficient `1 / 2`, fixed upkeep `30`,
net surplus `50`. -/
theorem witness_concrete :
    (replacementNeed witnessSystem = 20) ∧
    (nextCapital witnessSystem = 205) ∧
    (reproductionGapOf witnessSystem.depreciationRate
      witnessSystem.capitalStock witnessSystem.investment = 0) ∧
    (surplus witnessSystem = 80) ∧
    (witnessSystem.consumption + witnessSystem.upkeep +
      replacementNeed witnessSystem = 240) ∧
    (totalBuffer witnessSystem = 170) ∧
    (unabsorbedOf witnessSystem.shockSize (totalBuffer witnessSystem) =
      0) ∧
    (witnessSystem.reserveStock - witnessSystem.shockSize = 40) ∧
    (resilienceMargin witnessSystem = 80) ∧
    (witnessSystem.reserveStock - witnessSystem.shockSize +
      2 * witnessSystem.replenishment = 90) ∧
    (witnessSystem.capitalStock + witnessSystem.recoveryRate *
      (witnessSystem.targetCapital - witnessSystem.capitalStock) = 210) ∧
    (witnessSystem.targetCapital - 210 = 30) ∧
    (steadyCapitalOf witnessSystem.investment
      witnessSystem.depreciationRate = 250) ∧
    (diversifiedOutput witnessSystem = 100) ∧
    (witnessSystem.demand ≤ witnessSystem.capacity1 ∧
      witnessSystem.demand ≤ witnessSystem.capacity2) ∧
    (witnessSystem.capitalStock - witnessSystem.minimumCapital = 50) ∧
    (netSurplusOf witnessSystem.outputCoefficient
      witnessSystem.fixedUpkeep witnessSystem.depreciationRate
      witnessSystem.capitalStock = 50) ∧
    (ViableAt witnessSystem.minimumCapital witnessSystem.capitalStock
      witnessSystem.reserveStock) ∧
    (recoveryGapOf witnessSystem.recoveryRate 40 = 30) ∧
    (0 < resilienceMargin witnessSystem) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;>
    norm_num [replacementNeed, replacementNeedOf, nextCapital, nextCapitalOf,
      reproductionGapOf, surplus, surplusOf, totalBuffer, unabsorbedOf,
      resilienceMargin, steadyCapitalOf, diversifiedOutput, netSurplusOf,
      ViableAt, recoveryGapOf, witnessSystem]

#print axioms MacroeconomicViabilityAndResilience.witness_concrete

/-- **Headline witness.** The concrete record below satisfies
every headline hypothesis. The last leg is the headline
conclusion at that record. It is obtained by applying the
headline theorem. It is not obtained by evaluating a
definition at numbers. -/
theorem headline_witness :
    (replacementNeed witnessSystem ≤ witnessSystem.investment) ∧
    (witnessSystem.capitalStock ≤ nextCapital witnessSystem ∧
      reproductionGapOf witnessSystem.depreciationRate witnessSystem.capitalStock witnessSystem.investment =
        0) := by
  refine ⟨?_, ?_⟩
  · norm_num [replacementNeed, replacementNeedOf, witnessSystem]
  · exact (macroeconomic_viability_and_resilience witnessSystem).1 (by norm_num [replacementNeed, replacementNeedOf, witnessSystem])
#print axioms MacroeconomicViabilityAndResilience.headline_witness

end

end MacroeconomicViabilityAndResilience
