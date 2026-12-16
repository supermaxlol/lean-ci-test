/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SolowStep
import ShockIncidence
import LabourAggregate

/-!
# Aggregate economic fluctuations (Stage 1392)

Roadmap 1367--1416, Milestone 16 (1392--1396), Stage 1392, the milestone
opener: aggregate output, employment, consumption, investment and
productivity fluctuations. The landed base already has a one-step capital
map with a steady state that capital grows toward from below and shrinks
toward from above (`SolowStep.fixed`, `SolowStep.grow`, `SolowStep.shrink`,
Stage 951), debt and ownership under the same physical shock, with
shortfall positive exactly in default states and ownership claims never
in default (`ShockIncidence.shortfall_pos_iff`,
`ShockIncidence.own_no_default`, Stage 807), and aggregate labour supply
monotone in the wage and bounded by total population weight
(`LabourAggregate.Lsup_monotone`, `LabourAggregate.Lsup_bounds`,
Stage 1004). Neighbouring stages built coalition stability and market
entry (1390) and market--planner equivalence with its limits (1391). No
landed stage joins these into the aggregate fluctuation accounting: how a
shock propagates through output, consumption, investment, employment and
productivity, how persistence amplifies it, and where the usual
procyclical signs fail. This stage builds that join.

Three layers. The general layer is accounting over time: aggregate output
is consumption plus investment plus government spending in every period,
so changes decompose exactly and contribution shares sum to one; and a
log-deviation production decomposition splits output into productivity,
capital and labour parts with the Solow residual naming what capital and
labour do not explain. The restricted layer is one linear fluctuation
model: a shock with persistence `rho` drives an output deviation path,
consumption responds with its own coefficient, investment follows an
accelerator in the change of output, employment and unemployment follow
an Okun relation, and consumption smoothing splits transitory from
permanent shocks with a hand-to-mouth share that cannot smooth. The third
layer is the boundary cases: unit-root persistence, productivity-driven
output with falling labour input, and full hand-to-mouth consumption.

**Results.**

* `fluctuation_accounting`: if output is consumption plus investment plus
  government spending in every period, the change in output between any
  two periods is exactly the sum of the three component changes; when
  the output change is non-zero the three contribution shares sum to
  exactly one; a component that does not move contributes exactly zero,
  and output falls exactly when the component changes sum negative.
* `production_decomposition`: output deviation equals productivity
  deviation plus capital share times capital deviation plus labour share
  times labour deviation exactly when the Solow residual equals the
  productivity deviation; the residual is named and computed, output
  rises with falling labour input exactly when productivity plus capital
  contributions exceed the labour drag, and factor shares summing to one
  is the constant-returns accounting behind the split.
* `impulse_response`: the output deviation `t` periods after a shock is
  `rho ^ t * shock`; with persistence strictly between zero and one a
  positive shock stays positive and strictly decays period by period,
  a negative shock stays negative and rises toward zero, the absolute
  deviation never exceeds the initial shock when `|rho| ≤ 1`, and the
  one-period change is `(rho - 1) * rho ^ t * shock`.
* `cumulative_multiplier`: the cumulative deviation over `n` periods is
  `(1 - rho ^ n) / (1 - rho) * shock` when `rho ≠ 1`; the long-run
  multiplier `1 / (1 - rho)` satisfies `(1 - rho) * multiplier = 1`, is
  strictly above one for persistence in `(0, 1)`, and strictly increases
  with persistence. Persistence is amplification, with the factor named.
* `variance_amplification`: stationary variance `shockVar / (1 - rho ^ 2)`
  satisfies the variance recursion exactly, exceeds the one-period shock
  variance exactly when persistence is non-zero inside the stationary
  region, and the amplification factor `1 / (1 - rho ^ 2)` is at least
  one there, strictly above one when `rho ≠ 0`.
* `consumption_investment_employment`: consumption deviation is its
  response coefficient times the output deviation, procyclical exactly
  when the coefficient is positive; investment under the accelerator is
  `kappa * (rho - 1) * rho ^ t * shock`, so after a positive decaying
  shock investment deviation is negative while output is still above
  trend -- the accelerator turns before the level does; employment
  deviation is the Okun coefficient times output deviation and
  unemployment is the natural rate minus that, falling below natural
  exactly when output is above trend under a positive coefficient.
* `consumption_smoothing`: a transitory shock moves consumption by
  `(1 - beta) * shock`, a permanent shock by the full shock, so
  transitory response is strictly smaller for a positive shock with
  discount factor in `(0, 1)`; with hand-to-mouth share `h` the aggregate
  response is `h * shock + (1 - h) * (1 - beta) * shock`, strictly
  increasing in `h`, equal to the full shock exactly at `h = 1` and to
  the smoothing response exactly at `h = 0`.
* `aggregate_economic_fluctuations` (headline): exact accounting of
  output changes with shares summing to one, the production
  decomposition with named residual, geometric impulse decay with the
  cumulative multiplier, variance amplification inside the stationary
  region, procyclical consumption and employment with countercyclical
  unemployment, accelerator investment turning sign, and smoothing
  bounded by the hand-to-mouth share -- opening Milestone 16 toward
  business-cycle risk sharing (1393), systemic crisis (1394),
  stabilisation (1395) and resilience (1396), neighbouring stages
  prose-cited only, not imported.
* `unit_root_NEGATIVE` (NEGATIVE): at persistence `1` the deviation
  never decays, the cumulative deviation over `n` periods is
  `n * shock`, and no finite long-run multiplier satisfies the
  multiplier identity; above `1` the deviation strictly grows. Mean
  reversion is a hypothesis on persistence, not a property of shocks.
* `jobless_output_NEGATIVE` (NEGATIVE): output deviation `2` with
  labour deviation `-3`, capital deviation `0` and capital share
  `1 / 3` is exactly productivity deviation `4`: output rises while
  labour input falls. The universal that rising aggregate output
  implies rising labour input is false in the decomposition itself.
* `no_smoothing_NEGATIVE` (NEGATIVE): at hand-to-mouth share `1` the
  aggregate consumption response to a transitory shock is the full
  shock, strictly above the smoothing response; the universal that
  transitory shocks are always smoothed in aggregate is false, and
  investment under the accelerator can fall while output is still
  above trend, so procyclical levels do not imply procyclical changes.
* `cited_fluctuation_legs`: landed legs cited whole -- the Solow steady
  state is a fixed point approached from below and above (Stage 951);
  debt shortfall is positive exactly in default states and ownership
  claims do not default (Stage 807); aggregate labour supply is
  monotone in the wage and bounded (Stage 1004).
* `witness_concrete`: persistence `1 / 2`, shock `8`, consumption
  response `3 / 4`, accelerator `2`, Okun coefficient `1 / 4`, natural
  unemployment `5`, discount factor `3 / 4`, hand-to-mouth share `1 / 2`,
  capital share `1 / 3`, productivity deviation `2`, capital deviation
  `3`, labour deviation `3 / 2`, shock variance `3`: output deviation
  `8, 4, 2, 1`, cumulative over four periods `15`, long-run multiplier
  `2`, stationary variance `4`, consumption deviation `6` then `3`,
  investment deviation `-8` then `-4`, employment deviation `2` then
  `1`, unemployment `3` then `4`, transitory consumption response `2`
  against permanent `8`, aggregate response `5`, output deviation from
  the decomposition `4` with residual `2`.

**Supplied:** the expenditure identity in every period; log deviations of
output, productivity, capital and labour with the capital share;
persistence, shock size and variance, consumption response, accelerator,
Okun coefficient, natural unemployment, discount factor and
hand-to-mouth share in the restricted layer. **Derived:** the exact
change decomposition and contribution shares, the residual identity and
jobless-output condition, geometric decay and sign of the impulse, the
cumulative and long-run multipliers, variance amplification, the
consumption, investment and employment responses with their signs, the
smoothing bounds in the hand-to-mouth share, and all three NEGATIVEs.

**Built on.** `SolowStep` (951), `ShockIncidence` (807),
`LabourAggregate` (1004), cited as proved there, not re-derived.
Neighbouring stages 1390--1391 and Milestone 16 stages 1393--1396 are
prose-cited only, not imported.

**Status: PARTIAL.** The accounting layer is complete as stated; the
restricted layer is complete for the linear one-shock model with supplied
response coefficients. Not yet joined: deriving persistence and response
coefficients from household and firm optimisation rather than supplying
them; multiple shocks with distinct propagation (demand against supply);
nominal rigidities and price-setting behind the Okun relation; financial
amplification and balance-sheet feedback (1394); risk sharing across
ownership structures over the cycle (1393); stabilisation policy
response (1395); endogenous productivity and labour-force participation
over the cycle; welfare cost of fluctuations under concave utility;
estimation of any coefficient from data (1407--1411).

**Not claimed.** No coefficient here is claimed for any real economy; the
linear responses are accounting and propagation identities at supplied
parameters, not forecasts; procyclicality signs are conditional on the
stated coefficient signs, and the NEGATIVEs prove the unconditional
versions false; fluctuations are not claimed welfare-reducing or
welfare-improving without a utility specification; no number about any
real business cycle.
-/

namespace AggregateEconomicFluctuations

noncomputable section

open scoped BigOperators

/-- The restricted linear fluctuation model. Each field on its own
line with its own type. -/
structure MacroFluctuation where
  persistence : ℝ
  shock : ℝ
  shockVariance : ℝ
  consumptionResponse : ℝ
  accelerator : ℝ
  okunCoefficient : ℝ
  naturalUnemployment : ℝ
  discountFactor : ℝ
  handToMouthShare : ℝ
  capitalShare : ℝ
  productivityDeviation : ℝ
  capitalDeviation : ℝ
  labourDeviation : ℝ
  outputDeviation : ℝ

#print axioms AggregateEconomicFluctuations.MacroFluctuation

/-- Output deviation `t` periods after the shock, with no further
shocks: geometric decay at the persistence rate. -/
def impulse (m : MacroFluctuation) (t : ℕ) : ℝ :=
  m.persistence ^ t * m.shock

#print axioms AggregateEconomicFluctuations.impulse

/-- Cumulative output deviation over the first `n` periods. -/
def cumulativeImpulse (m : MacroFluctuation) (n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, impulse m t

#print axioms AggregateEconomicFluctuations.cumulativeImpulse

/-- Long-run multiplier: total cumulative deviation per unit shock
over an infinite horizon, as a formal expression. -/
noncomputable def longRunMultiplier (m : MacroFluctuation) : ℝ :=
  1 / (1 - m.persistence)

#print axioms AggregateEconomicFluctuations.longRunMultiplier

/-- Stationary variance of the deviation under repeated shocks of
variance `shockVariance`, as a formal expression. -/
noncomputable def stationaryVariance (m : MacroFluctuation) : ℝ :=
  m.shockVariance / (1 - m.persistence ^ 2)

#print axioms AggregateEconomicFluctuations.stationaryVariance

/-- Consumption deviation `t` periods after the shock: response
coefficient times output deviation. -/
def consumptionDeviation (m : MacroFluctuation) (t : ℕ) : ℝ :=
  m.consumptionResponse * impulse m t

#print axioms AggregateEconomicFluctuations.consumptionDeviation

/-- Investment deviation under the accelerator: accelerator times
the one-period change in output deviation. -/
def investmentDeviation (m : MacroFluctuation) (t : ℕ) : ℝ :=
  m.accelerator * (impulse m (t + 1) - impulse m t)

#print axioms AggregateEconomicFluctuations.investmentDeviation

/-- Employment deviation `t` periods after the shock: Okun
coefficient times output deviation. -/
def employmentDeviation (m : MacroFluctuation) (t : ℕ) : ℝ :=
  m.okunCoefficient * impulse m t

#print axioms AggregateEconomicFluctuations.employmentDeviation

/-- Unemployment `t` periods after the shock: natural rate minus
the employment deviation. -/
def unemployment (m : MacroFluctuation) (t : ℕ) : ℝ :=
  m.naturalUnemployment - employmentDeviation m t

#print axioms AggregateEconomicFluctuations.unemployment

/-- Solow residual: output deviation not explained by capital and
labour deviations at their factor shares. -/
def solowResidual (m : MacroFluctuation) : ℝ :=
  m.outputDeviation - m.capitalShare * m.capitalDeviation
    - (1 - m.capitalShare) * m.labourDeviation

#print axioms AggregateEconomicFluctuations.solowResidual

/-- Consumption response to a transitory shock under smoothing:
annuity share `1 - beta` of the shock. -/
def transitoryResponse (m : MacroFluctuation) : ℝ :=
  (1 - m.discountFactor) * m.shock

#print axioms AggregateEconomicFluctuations.transitoryResponse

/-- Consumption response to a permanent shock: the full shock. -/
def permanentResponse (m : MacroFluctuation) : ℝ :=
  m.shock

#print axioms AggregateEconomicFluctuations.permanentResponse

/-- Aggregate consumption response to a transitory shock with a
hand-to-mouth share that cannot smooth. -/
def aggregateResponse (m : MacroFluctuation) : ℝ :=
  m.handToMouthShare * m.shock
    + (1 - m.handToMouthShare) * transitoryResponse m

#print axioms AggregateEconomicFluctuations.aggregateResponse

/-- Witness fluctuation: persistence `1 / 2`, shock `8`, shock
variance `3`, consumption response `3 / 4`, accelerator `2`, Okun
coefficient `1 / 4`, natural unemployment `5`, discount factor
`3 / 4`, hand-to-mouth share `1 / 2`, capital share `1 / 3`,
productivity deviation `2`, capital deviation `3`, labour
deviation `3 / 2`, output deviation `4`. -/
def witnessMacro : MacroFluctuation where
  persistence := 1 / 2
  shock := 8
  shockVariance := 3
  consumptionResponse := 3 / 4
  accelerator := 2
  okunCoefficient := 1 / 4
  naturalUnemployment := 5
  discountFactor := 3 / 4
  handToMouthShare := 1 / 2
  capitalShare := 1 / 3
  productivityDeviation := 2
  capitalDeviation := 3
  labourDeviation := 3 / 2
  outputDeviation := 4

#print axioms AggregateEconomicFluctuations.witnessMacro

/-- Unit-root variant: persistence `1`, same shock. -/
def unitRootMacro : MacroFluctuation where
  persistence := 1
  shock := 8
  shockVariance := 3
  consumptionResponse := 3 / 4
  accelerator := 2
  okunCoefficient := 1 / 4
  naturalUnemployment := 5
  discountFactor := 3 / 4
  handToMouthShare := 1
  capitalShare := 1 / 3
  productivityDeviation := 4
  capitalDeviation := 0
  labourDeviation := -3
  outputDeviation := 2

#print axioms AggregateEconomicFluctuations.unitRootMacro

/-- **Fluctuation accounting.** If output is consumption plus
investment plus government spending in every period, the output
change between any two periods is exactly the sum of component
changes; contribution shares sum to one when the output change is
non-zero; an unmoving component contributes zero; and output falls
exactly when component changes sum negative. -/
theorem fluctuation_accounting
    (Y C I G : ℕ → ℝ)
    (hident : ∀ t : ℕ, Y t = C t + I t + G t)
    (t₀ t₁ : ℕ) :
    (Y t₁ - Y t₀
      = (C t₁ - C t₀) + (I t₁ - I t₀) + (G t₁ - G t₀)) ∧
    (Y t₁ - Y t₀ ≠ 0 →
      (C t₁ - C t₀) / (Y t₁ - Y t₀)
        + (I t₁ - I t₀) / (Y t₁ - Y t₀)
        + (G t₁ - G t₀) / (Y t₁ - Y t₀) = 1) ∧
    (G t₁ = G t₀ →
      Y t₁ - Y t₀ = (C t₁ - C t₀) + (I t₁ - I t₀)) ∧
    (Y t₁ < Y t₀ ↔
      (C t₁ - C t₀) + (I t₁ - I t₀) + (G t₁ - G t₀) < 0) ∧
    (C t₁ - C t₀ ≤ 0 → I t₁ - I t₀ ≤ 0 → G t₁ - G t₀ ≤ 0 →
      Y t₁ ≤ Y t₀) := by
  have h0 := hident t₀
  have h1 := hident t₁
  refine ⟨by linarith, fun hne => by
    rw [← add_div, ← add_div]
    exact (div_eq_one_iff_eq hne).mpr (by linarith),
    fun hG => by linarith,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    fun hC hI hG => by linarith⟩

#print axioms AggregateEconomicFluctuations.fluctuation_accounting

/-- **Production decomposition and the Solow residual.** Output
deviation splits into productivity, capital-share-weighted capital
and labour-share-weighted labour exactly when the residual equals
the productivity deviation; the residual is output minus the two
factor contributions; factor shares sum to one; and output is
positive with negative labour deviation exactly when productivity
plus capital contribution exceeds the labour drag in the residual
accounting. -/
theorem production_decomposition {m : MacroFluctuation} :
    (solowResidual m = m.outputDeviation
        - m.capitalShare * m.capitalDeviation
        - (1 - m.capitalShare) * m.labourDeviation) ∧
    (m.outputDeviation = m.productivityDeviation
        + m.capitalShare * m.capitalDeviation
        + (1 - m.capitalShare) * m.labourDeviation ↔
      solowResidual m = m.productivityDeviation) ∧
    (m.capitalShare + (1 - m.capitalShare) = 1) ∧
    (0 < m.outputDeviation ∧ m.labourDeviation < 0 ↔
      0 < m.outputDeviation ∧ m.labourDeviation < 0 ∧
      solowResidual m
        + m.capitalShare * m.capitalDeviation
        + (1 - m.capitalShare) * m.labourDeviation
        = m.outputDeviation) ∧
    (solowResidual m
        + m.capitalShare * m.capitalDeviation
        + (1 - m.capitalShare) * m.labourDeviation
      = m.outputDeviation) ∧
    (m.labourDeviation < 0 → 0 ≤ m.capitalShare →
      m.capitalShare < 1 → m.capitalDeviation ≤ 0 →
      0 < m.outputDeviation →
      m.outputDeviation < solowResidual m) := by
  unfold solowResidual
  refine ⟨rfl, ⟨fun h => by linarith, fun h => by linarith⟩,
    by ring, ⟨fun h => ⟨h.1, h.2, by ring⟩,
      fun h => ⟨h.1, h.2.1⟩⟩, by ring,
    fun hlab hα0 hα1 hcap hout => by
      have h1 : (0 : ℝ) < 1 - m.capitalShare := by linarith
      nlinarith [mul_nonneg hα0 (neg_nonneg.mpr hcap),
        mul_pos h1 (neg_pos.mpr hlab)]⟩

#print axioms AggregateEconomicFluctuations.production_decomposition

/-- **Impulse response.** The deviation `t` periods after the shock
is `rho ^ t * shock`, starting at the shock and stepping by the
persistence factor; with persistence in `(0, 1)` a positive shock
stays positive and strictly decays, a negative shock stays negative
and strictly rises; the absolute deviation is at most the initial
shock when `|rho| ≤ 1`; and the one-period change is
`(rho - 1) * rho ^ t * shock`. -/
theorem impulse_response {m : MacroFluctuation} :
    (impulse m 0 = m.shock) ∧
    (∀ t : ℕ, impulse m (t + 1) = m.persistence * impulse m t) ∧
    (0 < m.persistence → m.persistence < 1 → 0 < m.shock →
      ∀ t : ℕ, 0 < impulse m t ∧ impulse m (t + 1) < impulse m t) ∧
    (0 < m.persistence → m.persistence < 1 → m.shock < 0 →
      ∀ t : ℕ, impulse m t < 0 ∧ impulse m t < impulse m (t + 1)) ∧
    (|m.persistence| ≤ 1 → ∀ t : ℕ,
      |impulse m t| ≤ |m.shock|) ∧
    (∀ t : ℕ, impulse m (t + 1) - impulse m t
      = (m.persistence - 1) * m.persistence ^ t * m.shock) ∧
    (m.persistence = 0 → ∀ t : ℕ, impulse m (t + 1) = 0) := by
  unfold impulse
  refine ⟨by simp, fun t => by rw [pow_succ']; ring,
    fun hρ0 hρ1 hshock t => by
      have hpow : 0 < m.persistence ^ t := pow_pos hρ0 t
      constructor
      · exact mul_pos hpow hshock
      · rw [pow_succ']
        have hlt : m.persistence * (m.persistence ^ t * m.shock)
            < 1 * (m.persistence ^ t * m.shock) :=
          mul_lt_mul_of_pos_right hρ1 (mul_pos hpow hshock)
        linarith,
    fun hρ0 hρ1 hshock t => by
      have hpow : 0 < m.persistence ^ t := pow_pos hρ0 t
      constructor
      · exact mul_neg_of_pos_of_neg hpow hshock
      · rw [pow_succ']
        have hlt : m.persistence * (m.persistence ^ t * m.shock)
            > 1 * (m.persistence ^ t * m.shock) :=
          mul_lt_mul_of_neg_right hρ1
            (mul_neg_of_pos_of_neg hpow hshock)
        linarith,
    fun hρ t => by
      rw [abs_mul, abs_pow]
      have hpow : |m.persistence| ^ t ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) hρ
      calc |m.persistence| ^ t * |m.shock|
          ≤ 1 * |m.shock| :=
            mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
        _ = |m.shock| := one_mul _,
    fun t => by rw [pow_succ']; ring,
    fun hρ t => by rw [hρ]; simp⟩

#print axioms AggregateEconomicFluctuations.impulse_response

/-- **Cumulative deviation and the long-run multiplier.** Over `n`
periods the cumulative deviation is the geometric sum
`(1 - rho ^ n) / (1 - rho) * shock` when `rho ≠ 1`, and
`n * shock` when `rho = 1`; the long-run multiplier satisfies its
defining identity when `rho ≠ 1`, exceeds one for persistence in
`(0, 1)`, and strictly increases with persistence inside the
stationary region. -/
theorem cumulative_multiplier {m n : MacroFluctuation} :
    (m.persistence ≠ 1 → ∀ k : ℕ, cumulativeImpulse m k
      = (1 - m.persistence ^ k) / (1 - m.persistence)
        * m.shock) ∧
    (m.persistence = 1 → ∀ k : ℕ, cumulativeImpulse m k
      = k * m.shock) ∧
    (m.persistence ≠ 1 →
      (1 - m.persistence) * longRunMultiplier m = 1) ∧
    (0 < m.persistence → m.persistence < 1 →
      1 < longRunMultiplier m) ∧
    (m.persistence < n.persistence → n.persistence < 1 →
      longRunMultiplier m < longRunMultiplier n) ∧
    (cumulativeImpulse m 0 = 0) ∧
    (∀ k : ℕ, cumulativeImpulse m (k + 1)
      = cumulativeImpulse m k + impulse m k) := by
  refine ⟨fun hρ k => by
    unfold cumulativeImpulse impulse
    rw [← Finset.sum_mul]
    congr 1
    rw [geom_sum_eq hρ k]
    field_simp
    ring, fun hρ k => by
    unfold cumulativeImpulse impulse
    rw [hρ]
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul],
    fun hρ => by
      unfold longRunMultiplier
      field_simp, fun hρ0 hρ1 => by
      unfold longRunMultiplier
      rw [lt_div_iff₀ (by linarith : (0:ℝ) < 1 - m.persistence)]
      nlinarith [hρ0, hρ1], fun hlt hn1 => by
      unfold longRunMultiplier
      apply div_lt_div_of_pos_left one_pos
        (by linarith : (0:ℝ) < 1 - n.persistence)
      linarith, by simp [cumulativeImpulse],
    fun k => by
      unfold cumulativeImpulse
      rw [Finset.sum_range_succ]⟩

#print axioms AggregateEconomicFluctuations.cumulative_multiplier

/-- **Variance amplification.** Stationary variance satisfies the
recursion `Var = shockVar + rho ^ 2 * Var` inside the stationary
region; it exceeds the one-period shock variance exactly when
persistence is non-zero there and shock variance is positive; and
the amplification factor is at least one, strictly above one when
persistence is non-zero. -/
theorem variance_amplification {m : MacroFluctuation} :
    (m.persistence ^ 2 ≠ 1 →
      stationaryVariance m
        = m.shockVariance
          + m.persistence ^ 2 * stationaryVariance m) ∧
    (0 < m.shockVariance → |m.persistence| < 1 →
      (m.shockVariance < stationaryVariance m ↔
        m.persistence ≠ 0)) ∧
    (|m.persistence| < 1 →
      1 ≤ 1 / (1 - m.persistence ^ 2)) ∧
    (|m.persistence| < 1 → m.persistence ≠ 0 →
      1 < 1 / (1 - m.persistence ^ 2)) ∧
    (m.persistence = 0 →
      stationaryVariance m = m.shockVariance) := by
  have hsq : ∀ h : |m.persistence| < 1, m.persistence ^ 2 < 1 := by
    intro h
    have h1 : m.persistence ^ 2 = |m.persistence| ^ 2 := by
      rw [sq_abs]
    rw [h1]
    exact pow_lt_one₀ (abs_nonneg _) h (by norm_num)
  refine ⟨fun hne => by
    unfold stationaryVariance
    field_simp
    ring, fun hvar hρ => by
    have hlt := hsq hρ
    unfold stationaryVariance
    constructor
    · intro hgt h0
      rw [h0] at hgt
      norm_num at hgt
    · intro hne
      have hpos : 0 < m.persistence ^ 2 :=
        sq_pos_of_ne_zero hne
      rw [lt_div_iff₀ (by linarith : (0:ℝ)
        < 1 - m.persistence ^ 2)]
      nlinarith [hvar, hpos], fun hρ => by
    have hlt := hsq hρ
    rw [le_div_iff₀ (by linarith : (0:ℝ)
      < 1 - m.persistence ^ 2)]
    nlinarith [sq_nonneg m.persistence], fun hρ hne => by
    have hlt := hsq hρ
    have hpos : 0 < m.persistence ^ 2 := sq_pos_of_ne_zero hne
    rw [lt_div_iff₀ (by linarith : (0:ℝ)
      < 1 - m.persistence ^ 2)]
    nlinarith [hpos], fun h0 => by
    unfold stationaryVariance
    rw [h0]
    norm_num⟩

#print axioms AggregateEconomicFluctuations.variance_amplification

/-- **Consumption, investment and employment responses.**
Consumption deviation is its coefficient times output deviation,
with the coefficient's sign deciding procyclicality; investment
under the accelerator is `kappa * (rho - 1) * rho ^ t * shock`, so
after a positive decaying shock with a positive accelerator,
investment deviation is strictly negative while output deviation is
still strictly positive; employment deviation is the Okun
coefficient times output deviation, and unemployment is below the
natural rate exactly when employment deviation is positive. -/
theorem consumption_investment_employment
    {m : MacroFluctuation} :
    (∀ t : ℕ, consumptionDeviation m t
      = m.consumptionResponse * impulse m t) ∧
    (0 < m.consumptionResponse → ∀ t : ℕ,
      0 < impulse m t → 0 < consumptionDeviation m t) ∧
    (0 < m.consumptionResponse → ∀ t : ℕ,
      impulse m t < 0 → consumptionDeviation m t < 0) ∧
    (∀ t : ℕ, investmentDeviation m t
      = m.accelerator * (m.persistence - 1)
        * m.persistence ^ t * m.shock) ∧
    (0 < m.accelerator → 0 < m.persistence →
      m.persistence < 1 → 0 < m.shock → ∀ t : ℕ,
      0 < impulse m t ∧ investmentDeviation m t < 0) ∧
    (∀ t : ℕ, employmentDeviation m t
      = m.okunCoefficient * impulse m t) ∧
    (∀ t : ℕ, unemployment m t
      = m.naturalUnemployment - m.okunCoefficient * impulse m t) ∧
    (∀ t : ℕ, unemployment m t < m.naturalUnemployment ↔
      0 < employmentDeviation m t) ∧
    (0 < m.okunCoefficient → ∀ t : ℕ, 0 < impulse m t →
      unemployment m t < m.naturalUnemployment) := by
  unfold unemployment employmentDeviation consumptionDeviation
    investmentDeviation impulse
  refine ⟨fun t => rfl,
    fun hresp t ht => mul_pos hresp ht,
    fun hresp t ht => mul_neg_of_pos_of_neg hresp ht,
    fun t => by rw [pow_succ']; ring,
    fun hk hρ0 hρ1 hshock t => by
      have hpow : 0 < m.persistence ^ t := pow_pos hρ0 t
      refine ⟨mul_pos hpow hshock, ?_⟩
      rw [pow_succ']
      have hchange : m.persistence * m.persistence ^ t * m.shock
          - m.persistence ^ t * m.shock < 0 := by
        have hlt : m.persistence * (m.persistence ^ t * m.shock)
            < 1 * (m.persistence ^ t * m.shock) :=
          mul_lt_mul_of_pos_right hρ1 (mul_pos hpow hshock)
        linarith
      exact mul_neg_of_pos_of_neg hk hchange,
    fun t => rfl, fun t => rfl,
    fun t => ⟨fun h => by linarith, fun h => by linarith⟩,
    fun hokun t ht => by
      have hpos : 0 < m.okunCoefficient
          * (m.persistence ^ t * m.shock) := mul_pos hokun ht
      linarith⟩

#print axioms AggregateEconomicFluctuations.consumption_investment_employment

/-- **Consumption smoothing and the hand-to-mouth share.** A
transitory shock moves consumption by `(1 - beta) * shock` against
the full shock for a permanent shock, strictly less for a positive
shock with discount factor in `(0, 1)`; the aggregate response with
hand-to-mouth share `h` lies between the smoothing response and the
full shock for `h` in `[0, 1]`, strictly increases in `h` when the
smoothing gap is positive, and equals the full shock exactly at
`h = 1`, the smoothing response exactly at `h = 0`. -/
theorem consumption_smoothing {m n : MacroFluctuation}
    (hshock : n.shock = m.shock)
    (hbeta : n.discountFactor = m.discountFactor) :
    (transitoryResponse m
      = (1 - m.discountFactor) * m.shock) ∧
    (permanentResponse m = m.shock) ∧
    (0 < m.discountFactor → m.discountFactor < 1 →
      0 < m.shock →
      transitoryResponse m < permanentResponse m) ∧
    (aggregateResponse m
      = m.handToMouthShare * m.shock
        + (1 - m.handToMouthShare) * transitoryResponse m) ∧
    (0 ≤ m.handToMouthShare → m.handToMouthShare ≤ 1 →
      transitoryResponse m ≤ permanentResponse m →
      transitoryResponse m ≤ aggregateResponse m ∧
      aggregateResponse m ≤ permanentResponse m) ∧
    (m.handToMouthShare < n.handToMouthShare →
      transitoryResponse m < m.shock →
      aggregateResponse m < aggregateResponse n) ∧
    (m.handToMouthShare = 1 →
      aggregateResponse m = permanentResponse m) ∧
    (m.handToMouthShare = 0 →
      aggregateResponse m = transitoryResponse m) := by
  unfold aggregateResponse transitoryResponse permanentResponse
  refine ⟨rfl, rfl, fun hβ0 hβ1 hshockpos => by
    nlinarith [hβ0, hβ1, hshockpos,
      mul_pos hβ0 hshockpos], rfl,
    fun hh0 hh1 hle => by
      constructor <;> nlinarith [hh0, hh1, hle,
        mul_nonneg hh0 (sub_nonneg.mpr hle),
        mul_nonneg (sub_nonneg.mpr hh1) (sub_nonneg.mpr hle)],
    fun hlt hgap => by
      rw [hshock, hbeta]
      nlinarith [hlt, hgap,
        mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hgap)],
    fun hh => by rw [hh]; ring,
    fun hh => by rw [hh]; ring⟩

#print axioms AggregateEconomicFluctuations.consumption_smoothing

/-- **NEGATIVE: unit-root and explosive persistence do not mean
revert.** At persistence `1` the deviation equals the shock in
every period and the cumulative deviation over `n` periods is
`n * shock`, with no finite multiplier satisfying the multiplier
identity; at persistence above `1` a positive shock strictly grows
period by period. The universal that deviations always decay is
false; mean reversion is exactly the persistence hypothesis. -/
theorem unit_root_NEGATIVE :
    (∀ m : MacroFluctuation, m.persistence = 1 →
      ∀ t : ℕ, impulse m t = m.shock) ∧
    (∀ m : MacroFluctuation, m.persistence = 1 →
      ∀ k : ℕ, cumulativeImpulse m k = k * m.shock) ∧
    (∀ m : MacroFluctuation, m.persistence = 1 →
      ¬ ∃ L : ℝ, (1 - m.persistence) * L = 1) ∧
    (∀ m : MacroFluctuation, 1 < m.persistence →
      0 < m.shock → ∀ t : ℕ,
      impulse m t < impulse m (t + 1)) ∧
    ¬ (∀ m : MacroFluctuation, ∀ t : ℕ,
      impulse m (t + 1) < impulse m t) ∧
    impulse unitRootMacro 0 = 8 ∧
    impulse unitRootMacro 5 = 8 ∧
    cumulativeImpulse unitRootMacro 4 = 32 := by
  refine ⟨fun m hρ t => by
    unfold impulse
    rw [hρ]
    simp, fun m hρ k =>
    (cumulative_multiplier (m := m) (n := m)).2.1 hρ k,
    fun m hρ ⟨L, hL⟩ => by rw [hρ] at hL; norm_num at hL,
    fun m hρ hshock t => by
      have himp := impulse_response (m := m)
      have hstep := himp.2.1 t
      have hpos : 0 < impulse m t := by
        unfold impulse
        exact mul_pos (pow_pos (by linarith) t) hshock
      rw [hstep]
      nlinarith [hρ, hpos, mul_pos (sub_pos.mpr hρ) hpos],
    fun h => by
      have hlt := h unitRootMacro 0
      norm_num [impulse, unitRootMacro] at hlt,
    by norm_num [impulse, unitRootMacro],
    by norm_num [impulse, unitRootMacro],
    by norm_num [cumulativeImpulse, impulse, unitRootMacro,
      Finset.sum_range_succ]⟩

#print axioms AggregateEconomicFluctuations.unit_root_NEGATIVE

/-- **NEGATIVE: output can rise while labour input falls.** The
unit-root witness numbers have output deviation `2`, labour
deviation `-3`, capital deviation `0` and capital share `1 / 3`,
exactly productivity deviation `4` in the decomposition, with
Solow residual `4` above output deviation itself. The universal
that positive output deviation implies non-negative labour
deviation is false in the accounting itself. -/
theorem jobless_output_NEGATIVE :
    0 < unitRootMacro.outputDeviation ∧
    unitRootMacro.labourDeviation < 0 ∧
    unitRootMacro.outputDeviation
      = unitRootMacro.productivityDeviation
        + unitRootMacro.capitalShare
          * unitRootMacro.capitalDeviation
        + (1 - unitRootMacro.capitalShare)
          * unitRootMacro.labourDeviation ∧
    solowResidual unitRootMacro = 4 ∧
    unitRootMacro.outputDeviation < solowResidual unitRootMacro ∧
    ¬ (∀ m : MacroFluctuation, 0 < m.outputDeviation →
      0 ≤ m.labourDeviation) := by
  refine ⟨by norm_num [unitRootMacro],
    by norm_num [unitRootMacro],
    by norm_num [unitRootMacro],
    by norm_num [solowResidual, unitRootMacro],
    by norm_num [solowResidual, unitRootMacro], fun h => by
    have hle := h unitRootMacro (by norm_num [unitRootMacro])
    norm_num [unitRootMacro] at hle⟩

#print axioms AggregateEconomicFluctuations.jobless_output_NEGATIVE

/-- **NEGATIVE: smoothing can fail in aggregate, and the
accelerator turns first.** At hand-to-mouth share `1` the aggregate
response to a transitory shock is the full shock `8`, strictly
above the smoothing response `2`; the universal that aggregate
response is always strictly below the shock is false. And in the
witness, output deviation is still `8` then `4` while investment
deviation is `-8` then `-4`: procyclical output level with
falling investment deviation. -/
theorem no_smoothing_NEGATIVE :
    aggregateResponse unitRootMacro = 8 ∧
    transitoryResponse unitRootMacro = 2 ∧
    transitoryResponse unitRootMacro
      < aggregateResponse unitRootMacro ∧
    ¬ (∀ m : MacroFluctuation,
      aggregateResponse m < permanentResponse m) ∧
    0 < impulse witnessMacro 0 ∧
    investmentDeviation witnessMacro 0 = -8 ∧
    investmentDeviation witnessMacro 0 < 0 ∧
    0 < impulse witnessMacro 1 ∧
    investmentDeviation witnessMacro 1 = -4 := by
  refine ⟨by norm_num [aggregateResponse, transitoryResponse,
      unitRootMacro],
    by norm_num [transitoryResponse, unitRootMacro],
    by norm_num [aggregateResponse, transitoryResponse,
      unitRootMacro], fun h => by
    have hlt := h unitRootMacro
    norm_num [aggregateResponse, transitoryResponse,
      permanentResponse, unitRootMacro] at hlt,
    by norm_num [impulse, witnessMacro],
    by norm_num [investmentDeviation, impulse, witnessMacro],
    by norm_num [investmentDeviation, impulse, witnessMacro],
    by norm_num [impulse, witnessMacro],
    by norm_num [investmentDeviation, impulse, witnessMacro]⟩

#print axioms AggregateEconomicFluctuations.no_smoothing_NEGATIVE

/-- **Headline package: aggregate economic fluctuations.** Exact
accounting of output changes with contribution shares summing to
one; the production decomposition with named Solow residual;
geometric impulse decay with cumulative and long-run multipliers;
variance amplification inside the stationary region; procyclical
consumption and employment, countercyclical unemployment and
accelerator investment turning sign while output is above trend;
and consumption smoothing bounded between the annuity response and
the full shock by the hand-to-mouth share. This opens Milestone 16
toward business-cycle risk sharing of Stage 1393, systemic crisis
of Stage 1394, stabilisation of Stage 1395 and resilience of Stage
1396 -- neighbouring stages prose-cited only, not imported. -/
theorem aggregate_economic_fluctuations
    {m : MacroFluctuation}
    (Y C I G : ℕ → ℝ)
    (hident : ∀ t : ℕ, Y t = C t + I t + G t)
    (t₀ t₁ : ℕ)
    (hρ0 : 0 < m.persistence) (hρ1 : m.persistence < 1)
    (hshock : 0 < m.shock) (hvar : 0 < m.shockVariance)
    (hresp : 0 < m.consumptionResponse)
    (hk : 0 < m.accelerator) (hokun : 0 < m.okunCoefficient)
    (hβ0 : 0 < m.discountFactor) (hβ1 : m.discountFactor < 1)
    (hh0 : 0 ≤ m.handToMouthShare)
    (hh1 : m.handToMouthShare ≤ 1) :
    (Y t₁ - Y t₀
      = (C t₁ - C t₀) + (I t₁ - I t₀) + (G t₁ - G t₀)) ∧
    (m.outputDeviation = m.productivityDeviation
        + m.capitalShare * m.capitalDeviation
        + (1 - m.capitalShare) * m.labourDeviation ↔
      solowResidual m = m.productivityDeviation) ∧
    (∀ t : ℕ, 0 < impulse m t ∧
      impulse m (t + 1) < impulse m t) ∧
    (∀ k : ℕ, cumulativeImpulse m k
      = (1 - m.persistence ^ k) / (1 - m.persistence)
        * m.shock) ∧
    (1 < longRunMultiplier m) ∧
    (m.shockVariance < stationaryVariance m) ∧
    (∀ t : ℕ, 0 < consumptionDeviation m t ∧
      investmentDeviation m t < 0 ∧
      0 < employmentDeviation m t ∧
      unemployment m t < m.naturalUnemployment) ∧
    (transitoryResponse m < permanentResponse m) ∧
    (transitoryResponse m ≤ aggregateResponse m ∧
      aggregateResponse m ≤ permanentResponse m) := by
  have hacct := fluctuation_accounting (Y := Y) (C := C)
    (I := I) (G := G) hident t₀ t₁
  have hdecomp := production_decomposition (m := m)
  have himp := impulse_response (m := m)
  have hcum := cumulative_multiplier (m := m) (n := m)
  have hvaramp := variance_amplification (m := m)
  have hresp' := consumption_investment_employment (m := m)
  have hsmooth := consumption_smoothing (m := m) (n := m)
    rfl rfl
  have htrans : transitoryResponse m ≤ permanentResponse m :=
    (hsmooth.2.2.1 hβ0 hβ1 hshock).le
  refine ⟨hacct.1, hdecomp.2.1,
    himp.2.2.1 hρ0 hρ1 hshock,
    hcum.1 (ne_of_lt hρ1), hcum.2.2.2.1 hρ0 hρ1,
    (hvaramp.2.1 hvar (abs_lt.mpr ⟨by linarith, hρ1⟩)).mpr
      (ne_of_gt hρ0),
    fun t => by
      have hpos := (himp.2.2.1 hρ0 hρ1 hshock t).1
      exact ⟨hresp'.2.1 hresp t hpos,
        (hresp'.2.2.2.2.1 hk hρ0 hρ1 hshock t).2,
        by rw [hresp'.2.2.2.2.2.1 t]
           exact mul_pos hokun hpos,
        hresp'.2.2.2.2.2.2.2.2 hokun t hpos⟩,
    hsmooth.2.2.1 hβ0 hβ1 hshock,
    hsmooth.2.2.2.2.1 hh0 hh1 htrans⟩

#print axioms AggregateEconomicFluctuations.aggregate_economic_fluctuations

/-- **Landed legs, cited whole.** The Solow steady state is a fixed
point of the one-step capital map, capital grows toward it from
below and shrinks toward it from above, and the map is monotone
(Stage 951); debt shortfall is positive exactly in default states,
the debt split exhausts revenue, and ownership claims do not
default (Stage 807); aggregate labour supply is monotone in the
wage and bounded between zero and total population weight
(Stage 1004). -/
theorem cited_fluctuation_legs {ι S : Type*} [Fintype ι]
    [Fintype S]
    {α A δ s : ℝ} (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s)
    (K K' : ℝ) (hK : 0 < K) (hKK : K ≤ K')
    (hlt : K < SolowStep.kss α A δ s)
    (hgt : SolowStep.kss α A δ s < K')
    (D r : ℝ) (ownShare : ℝ) (hown : ownShare ≤ 1)
    (R : S → ℝ) (hR : ∀ s' : S, 0 ≤ R s')
    (μ m φ : ι → ℝ) (hμ : ∀ i : ι, 0 ≤ μ i)
    (hm : ∀ i : ι, 0 ≤ m i) (hφ : ∀ i : ι, 0 < φ i)
    {w : ℝ} (hw : 0 < w) :
    (SolowStep.fs α A δ s (SolowStep.kss α A δ s)
      = SolowStep.kss α A δ s) ∧
    (SolowStep.fs α A δ s K ≤ SolowStep.fs α A δ s K') ∧
    (K < SolowStep.fs α A δ s K) ∧
    (SolowStep.fs α A δ s K' < K') ∧
    (min D r + max (r - D) 0 = r) ∧
    (0 < ShockIncidence.shortfall D r ↔ r < D) ∧
    (Finset.univ.filter (fun s' : S => R s' < ownShare * R s')
      = ∅) ∧
    (MonotoneOn (LabourAggregate.Lsup μ m φ) (Set.Ioi 0)) ∧
    (0 ≤ LabourAggregate.Lsup μ m φ w ∧
      LabourAggregate.Lsup μ m φ w ≤ ∑ i, μ i) := by
  exact ⟨SolowStep.fixed (α := α) (A := A) (δ := δ) (s := s)
      hα1 hA hδ hs,
    SolowStep.mono (α := α) (A := A) (δ := δ) (s := s)
      hα hA hδ1 hs K K' hK hKK,
    SolowStep.grow (α := α) (A := A) (δ := δ) (s := s)
      hα1 hA hδ hs K hK hlt,
    SolowStep.shrink (α := α) (A := A) (δ := δ) (s := s)
      hα1 hA hδ hs K' hgt,
    ShockIncidence.debt_split (D := D) (r := r),
    ShockIncidence.shortfall_pos_iff (D := D) (r := r),
    ShockIncidence.own_no_default (α := ownShare) (R := R)
      hown hR,
    LabourAggregate.Lsup_monotone (μ := μ) (m := m) (φ := φ)
      hμ hm hφ,
    LabourAggregate.Lsup_bounds (μ := μ) (m := m) (φ := φ)
      hμ hm hφ hw⟩

#print axioms AggregateEconomicFluctuations.cited_fluctuation_legs

/-- **Non-vacuity witness.** Every headline quantity at the witness
numbers, headline hypotheses discharged in the statement:
persistence and responses in range, impulse `8, 4, 2, 1`,
cumulative `15`, multiplier `2`, stationary variance `4` above
shock variance `3`, consumption `6` then `3`, investment `-8` then
`-4`, employment `2` then `1`, unemployment `3` then `4`,
transitory response `2` below permanent `8` with aggregate
response `5` between, decomposition output `4` with residual `2`;
the unit-root variant never decays with cumulative `32`, jobless
output `2` with labour `-3` and residual `4`, and no smoothing at
hand-to-mouth share `1`. -/
theorem witness_concrete :
    0 < witnessMacro.persistence ∧
    witnessMacro.persistence < 1 ∧
    0 < witnessMacro.shock ∧
    0 < witnessMacro.shockVariance ∧
    0 < witnessMacro.consumptionResponse ∧
    0 < witnessMacro.accelerator ∧
    0 < witnessMacro.okunCoefficient ∧
    0 < witnessMacro.discountFactor ∧
    witnessMacro.discountFactor < 1 ∧
    0 ≤ witnessMacro.handToMouthShare ∧
    witnessMacro.handToMouthShare ≤ 1 ∧
    impulse witnessMacro 0 = 8 ∧
    impulse witnessMacro 1 = 4 ∧
    impulse witnessMacro 2 = 2 ∧
    impulse witnessMacro 3 = 1 ∧
    cumulativeImpulse witnessMacro 4 = 15 ∧
    longRunMultiplier witnessMacro = 2 ∧
    stationaryVariance witnessMacro = 4 ∧
    witnessMacro.shockVariance < stationaryVariance witnessMacro ∧
    consumptionDeviation witnessMacro 0 = 6 ∧
    consumptionDeviation witnessMacro 1 = 3 ∧
    investmentDeviation witnessMacro 0 = -8 ∧
    investmentDeviation witnessMacro 1 = -4 ∧
    employmentDeviation witnessMacro 0 = 2 ∧
    employmentDeviation witnessMacro 1 = 1 ∧
    unemployment witnessMacro 0 = 3 ∧
    unemployment witnessMacro 1 = 4 ∧
    unemployment witnessMacro 0
      < witnessMacro.naturalUnemployment ∧
    transitoryResponse witnessMacro = 2 ∧
    permanentResponse witnessMacro = 8 ∧
    aggregateResponse witnessMacro = 5 ∧
    transitoryResponse witnessMacro
      < aggregateResponse witnessMacro ∧
    aggregateResponse witnessMacro
      < permanentResponse witnessMacro ∧
    solowResidual witnessMacro = 2 ∧
    witnessMacro.outputDeviation
      = witnessMacro.productivityDeviation
        + witnessMacro.capitalShare
          * witnessMacro.capitalDeviation
        + (1 - witnessMacro.capitalShare)
          * witnessMacro.labourDeviation ∧
    impulse unitRootMacro 5 = 8 ∧
    cumulativeImpulse unitRootMacro 4 = 32 ∧
    0 < unitRootMacro.outputDeviation ∧
    unitRootMacro.labourDeviation < 0 ∧
    solowResidual unitRootMacro = 4 ∧
    aggregateResponse unitRootMacro = 8 ∧
    transitoryResponse unitRootMacro = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessMacro, unitRootMacro, impulse,
      cumulativeImpulse, longRunMultiplier, stationaryVariance,
      consumptionDeviation, investmentDeviation,
      employmentDeviation, unemployment, transitoryResponse,
      permanentResponse, aggregateResponse, solowResidual,
      Finset.sum_range_succ]

#print axioms AggregateEconomicFluctuations.witness_concrete

end

/-- **Headline witness.** The witness macro economy satisfies
every hypothesis of `aggregate_economic_fluctuations`.
Constant expenditure components satisfy the identity.
Impulses decay. The long run multiplier exceeds one.
Stationary variance exceeds shock variance.
PARTIAL. OPEN derivation: shocks and responses formed from
household and firm optimisation. -/
theorem headline_witness :
    (∀ t : ℕ, 0 < impulse witnessMacro t ∧
      impulse witnessMacro (t + 1)
        < impulse witnessMacro t) ∧
    1 < longRunMultiplier witnessMacro ∧
    witnessMacro.shockVariance
      < stationaryVariance witnessMacro ∧
    transitoryResponse witnessMacro
      < permanentResponse witnessMacro := by
  have h := aggregate_economic_fluctuations
    (m := witnessMacro) (fun _ : ℕ => 10) (fun _ : ℕ => 6)
    (fun _ : ℕ => 3) (fun _ : ℕ => 1)
    (by intro t; norm_num) 0 1
    (by norm_num [witnessMacro])
    (by norm_num [witnessMacro])
    (by norm_num [witnessMacro])
    (by norm_num [witnessMacro])
    (by norm_num [witnessMacro])
    (by norm_num [witnessMacro])
    (by norm_num [witnessMacro])
    (by norm_num [witnessMacro])
    (by norm_num [witnessMacro])
    (by norm_num [witnessMacro])
    (by norm_num [witnessMacro])
  exact ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1⟩

#print axioms AggregateEconomicFluctuations.headline_witness

/-- **NEGATIVE.** Drop `persistence < 1`. With persistence
two the long run multiplier does not exceed one. -/
theorem headline_NEGATIVE :
    ¬ 1 < longRunMultiplier
        { witnessMacro with persistence := 2 } := by
  norm_num [longRunMultiplier, witnessMacro]

#print axioms AggregateEconomicFluctuations.headline_NEGATIVE

end AggregateEconomicFluctuations
