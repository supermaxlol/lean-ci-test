/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousMoney
import MoneyDynamics
import OLGMoney

/-!
# Price level and inflation dynamics (Stage 1380)

Roadmap 1367--1416, Milestone 13 (1377--1381), Stage 1380: price-level formation,
inflation dynamics and alternative nominal anchors. The landed base already has a
stationary price level clearing the money market (`OLGMoney.price_clears`,
`OLGMoney.price_return`), money growth taxing balances through the price path
(`EndogenousMoney.price_return`, `EndogenousMoney.young_balances`), and inflation
along equilibrium paths of real balances (`MoneyDynamics.infl_path`,
`MoneyDynamics.infl_limit_gt`). What no landed stage states is the scalar dictionary
connecting them: how a price level is formed from money, velocity and real output,
how inflation decomposes exactly into money growth, velocity growth and output
growth, what each candidate nominal anchor requires and where anchors conflict.
Neighbouring stages in this milestone are being drafted in parallel and are
prose-cited only; nothing is imported from them.

A `PriceEconomy` has a `moneyStock`, `realOutput` and `velocity`, growth rates
`moneyGrowth`, `outputGrowth` and `velocityGrowth`, a `targetInflation`, an
`anchorPriceLevel`, a `nominalOutputTarget`, an `adjustmentSpeed` toward the anchor,
`expectedInflation`, an `outputGap`, a `supplyShock` (positive is favourable), a
`phillipsSlope`, a fixed `nominalClaim` and a `nominalRate`. The price level is
formed by money-market clearing, `P = M * V / Y`; inflation is the exact ratio of
next period's formed price level to this period's, not an approximation.

**Results.**

* `price_level_formation`: `P = M * V / Y` is positive, `P * Y = M * V`, nominal
  output is `M * V`, real balances are `Y / V`, and `P` is the unique level clearing
  `P * Y = M * V`. Formation is clearing, not decree.
* `inflation_dynamics`: next period's formed level is `P` times the inflation factor
  `(1 + moneyGrowth) * (1 + velocityGrowth) / (1 + outputGrowth)`; inflation is that
  factor less one, positive exactly when money and velocity growth together outrun
  output growth, zero exactly at equality, negative exactly below it. With constant
  velocity, inflation is `(moneyGrowth - outputGrowth) / (1 + outputGrowth)` exactly.
* `comparative_statics_price`: doubling money or velocity doubles the price level,
  doubling real output halves it; raising money growth raises the inflation factor by
  the exact amount, raising velocity growth raises it, raising output growth lowers it.
* `nominal_anchors`: three anchors priced exactly. A money-growth anchor hits target
  inflation at the unique required growth rate
  `(1 + targetInflation) * (1 + outputGrowth) / (1 + velocityGrowth) - 1`; a
  price-level anchor is hit by the unique money stock `anchorPriceLevel * Y / V`; a
  nominal-output anchor by the unique stock `nominalOutputTarget / V`, implying price
  level `nominalOutputTarget / Y`. The price-level and nominal-output anchors demand
  the same money stock exactly when `anchorPriceLevel = nominalOutputTarget / Y`.
* `price_level_anchor_dynamics`: adjusting toward the anchor at speed `kappa` scales
  the gap by `1 - kappa` each period, so after `n` periods the gap is
  `(1 - kappa) ^ n` times the initial gap; for `0 < kappa <= 1` there is no overshoot
  and the gap shrinks in absolute value.
* `phillips_and_expectations`: Phillips inflation is expected inflation plus slope
  times the output gap less the supply shock; the surprise over expectations is
  exactly that gap-and-shock term, expectations pass through one-for-one, and anchored
  expectations with no gap and no shock deliver target inflation.
* `claims_and_real_return`: a fixed nominal claim's real value is divided by the
  inflation factor, losing the fraction `inflation / (1 + inflation)` when inflation
  is positive; the gross real return `(1 + nominalRate) / (1 + inflation)` exceeds
  one exactly when the nominal rate exceeds inflation, equals one exactly at equality.
* `seigniorage_and_dilution`: real seigniorage is new money over next period's price
  level, positive when money grows, equal to `moneyGrowth / (1 + moneyGrowth)` times
  next period's real balances; existing holders' balances are diluted by exactly the
  inflation factor.
* `money_growth_is_not_inflation_NEGATIVE` (NEGATIVE): positive money growth with
  faster output growth is deflation, at an exact rate; the same money growth gives
  different inflation at different output growth. Money growth alone determines
  neither the sign nor the size of inflation.
* `anchor_conflict_NEGATIVE` (NEGATIVE): returning the price level to an anchor below
  its current level requires deflation, so it cannot be combined with positive target
  inflation in the same period. A price-level anchor and an inflation anchor are
  different commitments and can demand opposite signs.
* `fixed_money_is_not_fixed_price_NEGATIVE` (NEGATIVE): with money and velocity
  fixed, output growth is deflation at rate `-outputGrowth / (1 + outputGrowth)` and
  the price level falls. Fixing the money stock does not fix the price level.
* `adjustment_overshoot_NEGATIVE` (NEGATIVE): adjustment speed `2` flips the gap's
  sign at unchanged magnitude and never reaches the anchor from off it; any speed
  above `2` strictly enlarges the gap. Faster adjustment is not always stabilising.
* `cited_price_legs`: landed legs cited whole -- `EndogenousMoney.price_return`,
  `EndogenousMoney.young_balances`, `OLGMoney.price_clears`, `OLGMoney.price_return`,
  `MoneyDynamics.infl_path`, `MoneyDynamics.infl_limit_gt`.
* `witness_concrete`: non-vacuity at numbers (money `400`, output `100`, velocity
  `1 / 2`, money growth `1 / 2`, output growth `1 / 4`, velocity growth `0`, target
  inflation `1 / 10`, anchor price level `3`, nominal output target `300`, adjustment
  speed `1 / 2`, expected inflation `1 / 10`, output gap `1 / 5`, supply shock `0`,
  Phillips slope `1 / 2`, nominal claim `60`, nominal rate `8 / 25`): price level
  `2`, inflation factor `6 / 5`, inflation `1 / 5`, next price level `12 / 5`,
  required money growth `3 / 8`, anchor money stocks `600`, adjusted price `5 / 2`
  then `11 / 4`, Phillips inflation `1 / 5`, claim real value `30` falling to `25`,
  gross real return `11 / 10`, real seigniorage `250 / 3`.

**Supplied:** money stock, real output, velocity, the three growth rates, target
inflation, anchor price level, nominal output target, adjustment speed, expected
inflation, output gap, supply shock, Phillips slope, nominal claim, nominal rate, and
the clearing form `P * Y = M * V` itself.
**Derived:** the formed price level and its uniqueness, nominal output and real
balances, the exact inflation factor and its sign thresholds, every comparative
static, the required money growth and anchor money stocks with uniqueness, when two
anchors coincide, the geometric gap dynamics of anchor adjustment, the Phillips
surprise decomposition and expectations pass-through, claim erosion and the real
return threshold, seigniorage and dilution, and all four NEGATIVEs.

**Built on.** `EndogenousMoney` (`price_return`, `young_balances`: the stationary
price path and money-market clearing under money growth), `OLGMoney` (`price_clears`,
`price_return`: the fixed-stock price level and its return), `MoneyDynamics`
(`infl_path`, `infl_limit_gt`: inflation along equilibrium balance paths and its
limit above stationary inflation). Every cited statement is used as proved there,
not re-derived.

**Status: PARTIAL.** The scalar price-level economy is complete as stated: one
clearing equation, exact growth decomposition, three anchors, linear anchor
adjustment, a supplied Phillips form. Not yet joined: velocity and real balances
solved from liquidity demand rather than supplied (the neighbouring liquidity stage
is prose-cited only), sticky prices and staggered price-setting microfoundations,
expectations formation and credibility of the anchor, fiscal backing and the
price-level determination of the fiscal theory, exchange-rate and imported-price
channels, relative-price dispersion and menu costs, a welfare ranking of anchors,
and any join to the landed general equilibrium or to the landed balance-path
dynamics beyond citation.

**Not claimed.** No claim that `P * Y = M * V` with supplied velocity describes any
real economy, that any anchor named here is optimal or credible, that the Phillips
form or linear adjustment describe real price-setting, or that seigniorage at the
stated formula is available to any real issuer; and no number about any real
economy's price level, inflation or money growth. -/

noncomputable section

namespace PriceLevelAndInflationDynamics

/-- A scalar price-level economy: money stock, real output, velocity, money, output and velocity growth
rates, target inflation, anchor price level, nominal output target, adjustment speed toward the anchor,
expected inflation, output gap, supply shock, Phillips slope, a fixed nominal claim, and a nominal rate.
Each field on its own line with its own type. -/
structure PriceEconomy where
  moneyStock : ℝ
  realOutput : ℝ
  velocity : ℝ
  moneyGrowth : ℝ
  outputGrowth : ℝ
  velocityGrowth : ℝ
  targetInflation : ℝ
  anchorPriceLevel : ℝ
  nominalOutputTarget : ℝ
  adjustmentSpeed : ℝ
  expectedInflation : ℝ
  outputGap : ℝ
  supplyShock : ℝ
  phillipsSlope : ℝ
  nominalClaim : ℝ
  nominalRate : ℝ

#print axioms PriceLevelAndInflationDynamics.PriceEconomy

/-- The formed price level: money-market clearing, `moneyStock * velocity / realOutput`. -/
noncomputable def priceLevel (e : PriceEconomy) : ℝ := e.moneyStock * e.velocity / e.realOutput

#print axioms PriceLevelAndInflationDynamics.priceLevel

/-- Nominal output: price level times real output. -/
noncomputable def nominalOutput (e : PriceEconomy) : ℝ := priceLevel e * e.realOutput

#print axioms PriceLevelAndInflationDynamics.nominalOutput

/-- Real balances: money stock deflated by the price level. -/
noncomputable def realBalances (e : PriceEconomy) : ℝ := e.moneyStock / priceLevel e

#print axioms PriceLevelAndInflationDynamics.realBalances

/-- Next period's money stock under money growth. -/
noncomputable def nextMoneyStock (e : PriceEconomy) : ℝ := e.moneyStock * (1 + e.moneyGrowth)

#print axioms PriceLevelAndInflationDynamics.nextMoneyStock

/-- Next period's real output under output growth. -/
noncomputable def nextRealOutput (e : PriceEconomy) : ℝ := e.realOutput * (1 + e.outputGrowth)

#print axioms PriceLevelAndInflationDynamics.nextRealOutput

/-- Next period's velocity under velocity growth. -/
noncomputable def nextVelocity (e : PriceEconomy) : ℝ := e.velocity * (1 + e.velocityGrowth)

#print axioms PriceLevelAndInflationDynamics.nextVelocity

/-- Next period's formed price level: next money times next velocity over next output. -/
noncomputable def nextPriceLevel (e : PriceEconomy) : ℝ :=
  nextMoneyStock e * nextVelocity e / nextRealOutput e

#print axioms PriceLevelAndInflationDynamics.nextPriceLevel

/-- The inflation factor: money and velocity growth over output growth,
`(1 + moneyGrowth) * (1 + velocityGrowth) / (1 + outputGrowth)`. -/
noncomputable def inflationFactor (e : PriceEconomy) : ℝ :=
  (1 + e.moneyGrowth) * (1 + e.velocityGrowth) / (1 + e.outputGrowth)

#print axioms PriceLevelAndInflationDynamics.inflationFactor

/-- The inflation rate: inflation factor less one. -/
noncomputable def inflationRate (e : PriceEconomy) : ℝ := inflationFactor e - 1

#print axioms PriceLevelAndInflationDynamics.inflationRate

/-- Money growth required to hit target inflation given output and velocity growth. -/
noncomputable def requiredMoneyGrowth (e : PriceEconomy) : ℝ :=
  (1 + e.targetInflation) * (1 + e.outputGrowth) / (1 + e.velocityGrowth) - 1

#print axioms PriceLevelAndInflationDynamics.requiredMoneyGrowth

/-- Money stock that forms exactly the anchor price level at current output and velocity. -/
noncomputable def anchorMoneyStock (e : PriceEconomy) : ℝ :=
  e.anchorPriceLevel * e.realOutput / e.velocity

#print axioms PriceLevelAndInflationDynamics.anchorMoneyStock

/-- Money stock that forms exactly the nominal output target at current velocity. -/
noncomputable def nominalAnchorMoneyStock (e : PriceEconomy) : ℝ := e.nominalOutputTarget / e.velocity

#print axioms PriceLevelAndInflationDynamics.nominalAnchorMoneyStock

/-- One period of adjustment of a price level `P` toward the anchor at the adjustment speed. -/
noncomputable def adjustedPrice (e : PriceEconomy) (P : ℝ) : ℝ :=
  P + e.adjustmentSpeed * (e.anchorPriceLevel - P)

#print axioms PriceLevelAndInflationDynamics.adjustedPrice

/-- The adjustment path of a price level toward the anchor, period by period. -/
noncomputable def pricePath (e : PriceEconomy) (P : ℝ) : ℕ → ℝ
  | 0 => P
  | n + 1 => adjustedPrice e (pricePath e P n)

#print axioms PriceLevelAndInflationDynamics.pricePath

/-- Phillips inflation: expected inflation plus slope times output gap less the supply shock. -/
noncomputable def phillipsInflation (e : PriceEconomy) : ℝ :=
  e.expectedInflation + e.phillipsSlope * e.outputGap - e.supplyShock

#print axioms PriceLevelAndInflationDynamics.phillipsInflation

/-- Inflation surprise over expectations in the Phillips form. -/
noncomputable def inflationSurprise (e : PriceEconomy) : ℝ := phillipsInflation e - e.expectedInflation

#print axioms PriceLevelAndInflationDynamics.inflationSurprise

/-- Real value of the fixed nominal claim at price level `P`. -/
noncomputable def realClaimValue (e : PriceEconomy) (P : ℝ) : ℝ := e.nominalClaim / P

#print axioms PriceLevelAndInflationDynamics.realClaimValue

/-- Gross real return on a nominal claim paying the nominal rate through inflation. -/
noncomputable def grossRealReturn (e : PriceEconomy) : ℝ := (1 + e.nominalRate) / inflationFactor e

#print axioms PriceLevelAndInflationDynamics.grossRealReturn

/-- Real seigniorage: new money created, valued at next period's price level. -/
noncomputable def realSeigniorage (e : PriceEconomy) : ℝ :=
  (nextMoneyStock e - e.moneyStock) / nextPriceLevel e

#print axioms PriceLevelAndInflationDynamics.realSeigniorage

/-- **Price-level formation.** The formed price level `M * V / Y` is positive, clears
`P * Y = M * V`, makes nominal output `M * V` and real balances `Y / V`, and is the unique
level clearing the money market at the given money, velocity and output. The level is
formed by clearing; it is not a free nominal choice once those three are given. -/
theorem price_level_formation {e : PriceEconomy} (hM : 0 < e.moneyStock)
    (hY : 0 < e.realOutput) (hV : 0 < e.velocity) : 0 < priceLevel e ∧
    priceLevel e * e.realOutput = e.moneyStock * e.velocity ∧
    nominalOutput e = e.moneyStock * e.velocity ∧ realBalances e = e.realOutput / e.velocity ∧
    (∀ P : ℝ, P * e.realOutput = e.moneyStock * e.velocity → P = priceLevel e) := by
  have hYne : e.realOutput ≠ 0 := ne_of_gt hY
  have hVne : e.velocity ≠ 0 := ne_of_gt hV
  have hMne : e.moneyStock ≠ 0 := ne_of_gt hM
  have hP : 0 < priceLevel e := by
    unfold priceLevel
    exact div_pos (mul_pos hM hV) hY
  refine ⟨hP, ?_, ?_, ?_, ?_⟩
  · unfold priceLevel
    field_simp
  · unfold nominalOutput priceLevel
    field_simp
  · unfold realBalances priceLevel
    field_simp
  · intro P hPclear
    unfold priceLevel
    rw [eq_div_iff hYne]
    linarith [hPclear]

#print axioms PriceLevelAndInflationDynamics.price_level_formation

/-- **Inflation dynamics.** Next period's formed price level is this period's times the
inflation factor `(1 + moneyGrowth) * (1 + velocityGrowth) / (1 + outputGrowth)`, inflation
is that factor less one and also next level over current level less one, and its sign is
exactly the race between nominal growth and output growth: positive exactly when
`(1 + moneyGrowth) * (1 + velocityGrowth) > 1 + outputGrowth`, zero exactly at equality,
negative exactly below. With constant velocity inflation is
`(moneyGrowth - outputGrowth) / (1 + outputGrowth)` exactly, no approximation. -/
theorem inflation_dynamics {e : PriceEconomy} (hM : 0 < e.moneyStock)
    (hY : 0 < e.realOutput) (hV : 0 < e.velocity) (hmu : -1 < e.moneyGrowth)
    (hg : -1 < e.outputGrowth) (hnu : -1 < e.velocityGrowth) :
    0 < inflationFactor e ∧ nextPriceLevel e = priceLevel e * inflationFactor e ∧
    inflationRate e = nextPriceLevel e / priceLevel e - 1 ∧
    (0 < inflationRate e ↔ 1 + e.outputGrowth
      < (1 + e.moneyGrowth) * (1 + e.velocityGrowth)) ∧
    (inflationRate e = 0 ↔ (1 + e.moneyGrowth) * (1 + e.velocityGrowth)
      = 1 + e.outputGrowth) ∧
    (inflationRate e < 0 ↔ (1 + e.moneyGrowth) * (1 + e.velocityGrowth)
      < 1 + e.outputGrowth) ∧
    (e.velocityGrowth = 0 → inflationRate e
      = (e.moneyGrowth - e.outputGrowth) / (1 + e.outputGrowth)) := by
  have h1mu : 0 < 1 + e.moneyGrowth := by linarith
  have h1g : 0 < 1 + e.outputGrowth := by linarith
  have h1nu : 0 < 1 + e.velocityGrowth := by linarith
  have hfactor : 0 < inflationFactor e := by
    unfold inflationFactor
    exact div_pos (mul_pos h1mu h1nu) h1g
  have hP : 0 < priceLevel e := (price_level_formation hM hY hV).1
  have hYne : e.realOutput ≠ 0 := ne_of_gt hY
  have h1gne : (1 + e.outputGrowth) ≠ 0 := ne_of_gt h1g
  have hPne : priceLevel e ≠ 0 := ne_of_gt hP
  have hnext : nextPriceLevel e = priceLevel e * inflationFactor e := by
    unfold nextPriceLevel nextMoneyStock nextVelocity nextRealOutput priceLevel inflationFactor
    field_simp
  refine ⟨hfactor, hnext, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnext]
    unfold inflationRate
    field_simp
  · unfold inflationRate inflationFactor
    constructor
    · intro h
      have h1 : 1 < (1 + e.moneyGrowth) * (1 + e.velocityGrowth) / (1 + e.outputGrowth) := by
        linarith
      have h2 := (one_lt_div h1g).mp h1
      exact h2
    · intro h
      have h1 : 1 < (1 + e.moneyGrowth) * (1 + e.velocityGrowth) / (1 + e.outputGrowth) :=
        (one_lt_div h1g).mpr h
      linarith
  · unfold inflationRate inflationFactor
    constructor
    · intro h
      have h1 : (1 + e.moneyGrowth) * (1 + e.velocityGrowth) / (1 + e.outputGrowth) = 1 := by
        linarith
      exact (div_eq_one_iff_eq (ne_of_gt h1g)).mp h1
    · intro h
      rw [h]
      field_simp
      norm_num
  · unfold inflationRate inflationFactor
    constructor
    · intro h
      have h1 : (1 + e.moneyGrowth) * (1 + e.velocityGrowth) / (1 + e.outputGrowth) < 1 := by
        linarith
      exact (div_lt_one h1g).mp h1
    · intro h
      have h1 : (1 + e.moneyGrowth) * (1 + e.velocityGrowth) / (1 + e.outputGrowth) < 1 :=
        (div_lt_one h1g).mpr h
      linarith
  · intro hnu0
    unfold inflationRate inflationFactor
    rw [hnu0]
    field_simp
    ring

#print axioms PriceLevelAndInflationDynamics.inflation_dynamics

/-- **Comparative statics of the price level and inflation.** Doubling the money stock or
velocity doubles the formed price level; doubling real output halves it. Raising money
growth by `Δ` raises the inflation factor by exactly `Δ * (1 + velocityGrowth) /
(1 + outputGrowth)`; raising velocity growth raises the factor; raising output growth
lowers it. The level scales with nominal magnitudes and against real output, and inflation
moves with each growth rate at the derived sign. -/
theorem comparative_statics_price {e : PriceEconomy} (hM : 0 < e.moneyStock)
    (hY : 0 < e.realOutput) (hV : 0 < e.velocity) (hmu : -1 < e.moneyGrowth)
    (hg : -1 < e.outputGrowth) (hnu : -1 < e.velocityGrowth) :
    priceLevel { e with moneyStock := 2 * e.moneyStock } = 2 * priceLevel e ∧
    priceLevel { e with velocity := 2 * e.velocity } = 2 * priceLevel e ∧
    priceLevel { e with realOutput := 2 * e.realOutput } = priceLevel e / 2 ∧
    (∀ Δ : ℝ, inflationFactor { e with moneyGrowth := e.moneyGrowth + Δ }
      = inflationFactor e + Δ * (1 + e.velocityGrowth) / (1 + e.outputGrowth)) ∧
    (∀ Δ : ℝ, 0 < Δ → inflationFactor e
      < inflationFactor { e with velocityGrowth := e.velocityGrowth + Δ }) ∧
    (∀ Δ : ℝ, 0 < Δ → inflationFactor { e with outputGrowth := e.outputGrowth + Δ }
      < inflationFactor e) := by
  have h1mu : 0 < 1 + e.moneyGrowth := by linarith
  have h1g : 0 < 1 + e.outputGrowth := by linarith
  have h1nu : 0 < 1 + e.velocityGrowth := by linarith
  have hYne : e.realOutput ≠ 0 := ne_of_gt hY
  have h1gne : (1 + e.outputGrowth) ≠ 0 := ne_of_gt h1g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show 2 * e.moneyStock * e.velocity / e.realOutput
      = 2 * (e.moneyStock * e.velocity / e.realOutput)
    field_simp
  · show e.moneyStock * (2 * e.velocity) / e.realOutput
      = 2 * (e.moneyStock * e.velocity / e.realOutput)
    field_simp
  · show e.moneyStock * e.velocity / (2 * e.realOutput)
      = (e.moneyStock * e.velocity / e.realOutput) / 2
    field_simp
  · intro Δ
    show (1 + (e.moneyGrowth + Δ)) * (1 + e.velocityGrowth) / (1 + e.outputGrowth)
      = (1 + e.moneyGrowth) * (1 + e.velocityGrowth) / (1 + e.outputGrowth)
        + Δ * (1 + e.velocityGrowth) / (1 + e.outputGrowth)
    field_simp
    ring
  · intro Δ hΔ
    show (1 + e.moneyGrowth) * (1 + e.velocityGrowth) / (1 + e.outputGrowth)
      < (1 + e.moneyGrowth) * (1 + (e.velocityGrowth + Δ)) / (1 + e.outputGrowth)
    rw [div_lt_div_iff_of_pos_right h1g]
    nlinarith [mul_pos h1mu hΔ]
  · intro Δ hΔ
    show (1 + e.moneyGrowth) * (1 + e.velocityGrowth) / (1 + (e.outputGrowth + Δ))
      < (1 + e.moneyGrowth) * (1 + e.velocityGrowth) / (1 + e.outputGrowth)
    have hnum : 0 < (1 + e.moneyGrowth) * (1 + e.velocityGrowth) := mul_pos h1mu h1nu
    rw [div_lt_div_iff₀ (by linarith) h1g]
    nlinarith [mul_pos hnum hΔ]

#print axioms PriceLevelAndInflationDynamics.comparative_statics_price

/-- **Alternative nominal anchors, priced exactly.** A money-growth anchor: growing money
at `requiredMoneyGrowth` delivers inflation exactly at target, and it is the unique growth
rate doing so. A price-level anchor: the money stock `anchorPriceLevel * Y / V` forms
exactly the anchor level, uniquely. A nominal-output anchor: the stock
`nominalOutputTarget / V` forms nominal output exactly at target and price level
`nominalOutputTarget / Y`, uniquely. The price-level and nominal-output anchors demand
the same money stock exactly when the anchor level equals target nominal output over real
output: anchors coincide only at that one configuration, not in general. -/
theorem nominal_anchors {e : PriceEconomy} (hY : 0 < e.realOutput) (hV : 0 < e.velocity)
    (hg : -1 < e.outputGrowth) (hnu : -1 < e.velocityGrowth) :
    inflationRate { e with moneyGrowth := requiredMoneyGrowth e } = e.targetInflation ∧
    (∀ mu : ℝ, inflationRate { e with moneyGrowth := mu } = e.targetInflation
      → mu = requiredMoneyGrowth e) ∧
    priceLevel { e with moneyStock := anchorMoneyStock e } = e.anchorPriceLevel ∧
    (∀ M : ℝ, priceLevel { e with moneyStock := M } = e.anchorPriceLevel
      → M = anchorMoneyStock e) ∧
    nominalOutput { e with moneyStock := nominalAnchorMoneyStock e }
      = e.nominalOutputTarget ∧
    priceLevel { e with moneyStock := nominalAnchorMoneyStock e }
      = e.nominalOutputTarget / e.realOutput ∧
    (anchorMoneyStock e = nominalAnchorMoneyStock e
      ↔ e.anchorPriceLevel = e.nominalOutputTarget / e.realOutput) := by
  have h1g : 0 < 1 + e.outputGrowth := by linarith
  have h1nu : 0 < 1 + e.velocityGrowth := by linarith
  have hYne : e.realOutput ≠ 0 := ne_of_gt hY
  have hVne : e.velocity ≠ 0 := ne_of_gt hV
  have h1gne : (1 + e.outputGrowth) ≠ 0 := ne_of_gt h1g
  have h1nune : (1 + e.velocityGrowth) ≠ 0 := ne_of_gt h1nu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (1 + requiredMoneyGrowth e) * (1 + e.velocityGrowth) / (1 + e.outputGrowth) - 1
      = e.targetInflation
    unfold requiredMoneyGrowth
    field_simp
    ring
  · intro mu hmu
    have h1 : (1 + mu) * (1 + e.velocityGrowth) / (1 + e.outputGrowth) - 1
        = e.targetInflation := hmu
    unfold requiredMoneyGrowth
    have h2 : (1 + mu) * (1 + e.velocityGrowth)
        = (1 + e.targetInflation) * (1 + e.outputGrowth) := by
      have h3 := (div_eq_iff (ne_of_gt h1g)).mp (by linarith [h1] :
        (1 + mu) * (1 + e.velocityGrowth) / (1 + e.outputGrowth)
          = 1 + e.targetInflation)
      linarith [h3]
    have h4 : 1 + mu = (1 + e.targetInflation) * (1 + e.outputGrowth)
        / (1 + e.velocityGrowth) := by
      rw [eq_div_iff (ne_of_gt h1nu)]
      linarith [h2]
    linarith [h4]
  · show anchorMoneyStock e * e.velocity / e.realOutput = e.anchorPriceLevel
    unfold anchorMoneyStock
    field_simp
  · intro M hM
    have h1 : M * e.velocity / e.realOutput = e.anchorPriceLevel := hM
    unfold anchorMoneyStock
    have h2 : M * e.velocity = e.anchorPriceLevel * e.realOutput :=
      (div_eq_iff hYne).mp h1
    rw [eq_div_iff hVne]
    linarith [h2]
  · show nominalAnchorMoneyStock e * e.velocity / e.realOutput * e.realOutput
      = e.nominalOutputTarget
    unfold nominalAnchorMoneyStock
    field_simp
  · show nominalAnchorMoneyStock e * e.velocity / e.realOutput
      = e.nominalOutputTarget / e.realOutput
    unfold nominalAnchorMoneyStock
    field_simp
  · unfold anchorMoneyStock nominalAnchorMoneyStock
    constructor
    · intro h
      have h1 : e.anchorPriceLevel * e.realOutput = e.nominalOutputTarget := by
        have h2 := (div_eq_div_iff hVne hVne).mp h
        exact mul_right_cancel₀ hVne h2
      rw [eq_div_iff hYne]
      linarith [h1]
    · intro h
      have h1 : e.anchorPriceLevel * e.realOutput = e.nominalOutputTarget := by
        have h2 := (eq_div_iff hYne).mp h
        linarith [h2]
      rw [h1]

#print axioms PriceLevelAndInflationDynamics.nominal_anchors

/-- **Price-level anchor dynamics.** One period of adjustment at speed `kappa` scales the
gap to the anchor by exactly `1 - kappa`, so after `n` periods the gap is
`(1 - kappa) ^ n` times the initial gap, for every `n`. When `0 < kappa <= 1` the adjusted
level does not overshoot: it lies between the anchor and the starting level on either
side, and a nonzero gap strictly shrinks in absolute value. Convergence to the anchor is
geometric at the supplied speed; credibility of the anchor is not part of the statement. -/
theorem price_level_anchor_dynamics {e : PriceEconomy} :
    (∀ P : ℝ, adjustedPrice e P - e.anchorPriceLevel
      = (1 - e.adjustmentSpeed) * (P - e.anchorPriceLevel)) ∧
    (∀ P : ℝ, ∀ n : ℕ, pricePath e P n - e.anchorPriceLevel
      = (1 - e.adjustmentSpeed) ^ n * (P - e.anchorPriceLevel)) ∧
    (∀ P : ℝ, 0 < e.adjustmentSpeed → e.adjustmentSpeed ≤ 1 →
      e.anchorPriceLevel ≤ P → e.anchorPriceLevel ≤ adjustedPrice e P ∧
        adjustedPrice e P ≤ P) ∧
    (∀ P : ℝ, 0 < e.adjustmentSpeed → e.adjustmentSpeed ≤ 1 →
      P ≤ e.anchorPriceLevel → P ≤ adjustedPrice e P ∧
        adjustedPrice e P ≤ e.anchorPriceLevel) ∧
    (∀ P : ℝ, 0 < e.adjustmentSpeed → e.adjustmentSpeed ≤ 1 →
      P ≠ e.anchorPriceLevel → |adjustedPrice e P - e.anchorPriceLevel|
        < |P - e.anchorPriceLevel|) := by
  have hgap : ∀ P : ℝ, adjustedPrice e P - e.anchorPriceLevel
      = (1 - e.adjustmentSpeed) * (P - e.anchorPriceLevel) := by
    intro P
    unfold adjustedPrice
    ring
  refine ⟨hgap, ?_, ?_, ?_, ?_⟩
  · intro P n
    induction n with
    | zero =>
      simp [pricePath]
    | succ k ih =>
      have hstep : pricePath e P (k + 1) = adjustedPrice e (pricePath e P k) := by
        simp only [pricePath]
      rw [hstep, hgap (pricePath e P k), ih, pow_succ]
      ring
  · intro P hk0 hk1 hP
    constructor
    · rw [← sub_nonneg, hgap P]
      exact mul_nonneg (by linarith) (by linarith)
    · unfold adjustedPrice
      nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hP)]
  · intro P hk0 hk1 hP
    constructor
    · unfold adjustedPrice
      nlinarith [mul_nonneg hk0.le (sub_nonneg.mpr hP)]
    · rw [← sub_nonpos, hgap P]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · intro P hk0 hk1 hP
    rw [hgap P, abs_mul]
    have hfactor : |1 - e.adjustmentSpeed| < 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hgap0 : 0 < |P - e.anchorPriceLevel| :=
      abs_pos.mpr (sub_ne_zero.mpr hP)
    nlinarith [mul_lt_mul_of_pos_right hfactor hgap0,
      abs_nonneg (1 - e.adjustmentSpeed)]

#print axioms PriceLevelAndInflationDynamics.price_level_anchor_dynamics

/-- **Phillips inflation and expectations.** Phillips inflation is expected inflation plus
the surprise `phillipsSlope * outputGap - supplyShock`; the surprise is positive exactly
when the gap term exceeds the shock; expected inflation passes through one-for-one, a rise
of `Δ` in expectations raising Phillips inflation by exactly `Δ`; and anchored expectations
at target with no output gap and no supply shock deliver inflation exactly at target. The
anchor works here only through expectations, gap and shock jointly, not by announcement. -/
theorem phillips_and_expectations {e : PriceEconomy} :
    phillipsInflation e = e.expectedInflation
        + (e.phillipsSlope * e.outputGap - e.supplyShock) ∧
    inflationSurprise e = e.phillipsSlope * e.outputGap - e.supplyShock ∧
    (0 < inflationSurprise e ↔ e.supplyShock < e.phillipsSlope * e.outputGap) ∧
    (∀ Δ : ℝ, phillipsInflation { e with expectedInflation := e.expectedInflation + Δ }
      = phillipsInflation e + Δ) ∧
    (e.expectedInflation = e.targetInflation → e.outputGap = 0 → e.supplyShock = 0 →
      phillipsInflation e = e.targetInflation) ∧
    (e.outputGap = 0 → e.supplyShock = 0 → phillipsInflation e = e.expectedInflation) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold phillipsInflation
    ring
  · unfold inflationSurprise phillipsInflation
    ring
  · unfold inflationSurprise phillipsInflation
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · intro Δ
    show e.expectedInflation + Δ + e.phillipsSlope * e.outputGap - e.supplyShock
      = (e.expectedInflation + e.phillipsSlope * e.outputGap - e.supplyShock) + Δ
    ring
  · intro hexp hgap hshock
    unfold phillipsInflation
    rw [hexp, hgap, hshock]
    ring
  · intro hgap hshock
    unfold phillipsInflation
    rw [hgap, hshock]
    ring

#print axioms PriceLevelAndInflationDynamics.phillips_and_expectations

/-- **Nominal claims and the real return.** A fixed nominal claim's real value next period
is its current real value divided by the inflation factor; when inflation is positive the
claim loses exactly the fraction `inflationRate / (1 + inflationRate)` of its real value,
a positive loss. The gross real return `(1 + nominalRate) / (1 + inflationRate)` exceeds
one exactly when the nominal rate exceeds inflation, equals one exactly at equality, and
is below one exactly below it: a positive nominal rate is not a positive real return. -/
theorem claims_and_real_return {e : PriceEconomy} (hM : 0 < e.moneyStock)
    (hY : 0 < e.realOutput) (hV : 0 < e.velocity) (hmu : -1 < e.moneyGrowth)
    (hg : -1 < e.outputGrowth) (hnu : -1 < e.velocityGrowth)
    (hclaim : 0 < e.nominalClaim) :
    realClaimValue e (nextPriceLevel e) = realClaimValue e (priceLevel e)
        / inflationFactor e ∧
    (0 < inflationRate e → realClaimValue e (priceLevel e)
        - realClaimValue e (nextPriceLevel e)
      = realClaimValue e (priceLevel e)
        * (inflationRate e / (1 + inflationRate e)) ∧
      0 < realClaimValue e (priceLevel e) - realClaimValue e (nextPriceLevel e)) ∧
    grossRealReturn e = (1 + e.nominalRate) / (1 + inflationRate e) ∧
    (1 < grossRealReturn e ↔ inflationRate e < e.nominalRate) ∧
    (grossRealReturn e = 1 ↔ e.nominalRate = inflationRate e) ∧
    (grossRealReturn e < 1 ↔ e.nominalRate < inflationRate e) := by
  have hfactor : 0 < inflationFactor e :=
    (inflation_dynamics hM hY hV hmu hg hnu).1
  have hnext : nextPriceLevel e = priceLevel e * inflationFactor e :=
    (inflation_dynamics hM hY hV hmu hg hnu).2.1
  have hP : 0 < priceLevel e := (price_level_formation hM hY hV).1
  have hreal : 0 < realClaimValue e (priceLevel e) := by
    unfold realClaimValue
    exact div_pos hclaim hP
  have h1pi : 0 < 1 + inflationRate e := by
    unfold inflationRate
    linarith [hfactor]
  have hPne : priceLevel e ≠ 0 := ne_of_gt hP
  have hfactorne : inflationFactor e ≠ 0 := ne_of_gt hfactor
  have h1pine : (1 + inflationRate e) ≠ 0 := ne_of_gt h1pi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold realClaimValue
    rw [hnext]
    field_simp
  · intro hpi
    constructor
    · unfold realClaimValue
      rw [hnext]
      have h1piEq : 1 + inflationRate e = inflationFactor e := by
        unfold inflationRate
        ring
      rw [h1piEq]
      unfold inflationRate
      field_simp [hPne, hfactorne] <;> ring
    · have hloss : realClaimValue e (nextPriceLevel e)
          < realClaimValue e (priceLevel e) := by
        rw [show realClaimValue e (nextPriceLevel e)
            = realClaimValue e (priceLevel e) / inflationFactor e from by
          unfold realClaimValue
          rw [hnext]
          field_simp]
        rw [div_lt_iff₀ hfactor]
        have hfac1 : 1 < inflationFactor e := by
          unfold inflationRate at hpi
          linarith
        nlinarith [mul_lt_mul_of_pos_left hfac1 hreal]
      linarith
  · unfold grossRealReturn inflationRate
    congr 1
    ring
  · unfold grossRealReturn
    rw [one_lt_div hfactor]
    unfold inflationRate
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · unfold grossRealReturn
    rw [div_eq_one_iff_eq (ne_of_gt hfactor)]
    unfold inflationRate
    constructor
    · intro h
      linarith
    · intro h
      linarith
  · unfold grossRealReturn
    rw [div_lt_one hfactor]
    unfold inflationRate
    constructor
    · intro h
      linarith
    · intro h
      linarith

#print axioms PriceLevelAndInflationDynamics.claims_and_real_return

/-- **Seigniorage and dilution.** Real seigniorage is new money over next period's price
level, equal to `moneyGrowth * moneyStock / nextPriceLevel`, positive exactly in sign with
money growth, and equal to `moneyGrowth / (1 + moneyGrowth)` times next period's real
balances `nextRealOutput / nextVelocity`. Existing holders' money, valued next period, is
current real balances divided by the inflation factor: the issuer's gain and the holders'
dilution are the same inflation read from two sides. -/
theorem seigniorage_and_dilution {e : PriceEconomy} (hM : 0 < e.moneyStock)
    (hY : 0 < e.realOutput) (hV : 0 < e.velocity) (hmu : -1 < e.moneyGrowth)
    (hg : -1 < e.outputGrowth) (hnu : -1 < e.velocityGrowth) :
    realSeigniorage e = e.moneyGrowth * e.moneyStock / nextPriceLevel e ∧
    (0 < e.moneyGrowth → 0 < realSeigniorage e) ∧
    realSeigniorage e = e.moneyGrowth / (1 + e.moneyGrowth)
        * (nextRealOutput e / nextVelocity e) ∧
    e.moneyStock / nextPriceLevel e = realBalances e / inflationFactor e := by
  have hfactor : 0 < inflationFactor e :=
    (inflation_dynamics hM hY hV hmu hg hnu).1
  have hnext : nextPriceLevel e = priceLevel e * inflationFactor e :=
    (inflation_dynamics hM hY hV hmu hg hnu).2.1
  have hP : 0 < priceLevel e := (price_level_formation hM hY hV).1
  have hnextP : 0 < nextPriceLevel e := by
    rw [hnext]
    exact mul_pos hP hfactor
  have hMne : e.moneyStock ≠ 0 := ne_of_gt hM
  have hYne : e.realOutput ≠ 0 := ne_of_gt hY
  have hVne : e.velocity ≠ 0 := ne_of_gt hV
  have h1mune : (1 + e.moneyGrowth) ≠ 0 := ne_of_gt (by linarith)
  have h1gne : (1 + e.outputGrowth) ≠ 0 := ne_of_gt (by linarith)
  have h1nune : (1 + e.velocityGrowth) ≠ 0 := ne_of_gt (by linarith)
  have hPne : priceLevel e ≠ 0 := ne_of_gt hP
  have hfactorne : inflationFactor e ≠ 0 := ne_of_gt hfactor
  have hnextPne : nextPriceLevel e ≠ 0 := ne_of_gt hnextP
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold realSeigniorage nextMoneyStock
    field_simp
    ring
  · intro hmu0
    unfold realSeigniorage nextMoneyStock
    apply div_pos _ hnextP
    nlinarith [mul_pos hM hmu0]
  · unfold realSeigniorage nextMoneyStock nextPriceLevel nextVelocity nextRealOutput
    field_simp
    rw [show nextMoneyStock e = e.moneyStock * (1 + e.moneyGrowth) from rfl]
    field_simp [hMne, h1mune]
    ring
  · unfold realBalances
    rw [hnext]
    field_simp

#print axioms PriceLevelAndInflationDynamics.seigniorage_and_dilution

/-- **NEGATIVE: money growth is not inflation.** At any positive money growth, output
growth of `2 * moneyGrowth + 1` with constant velocity gives inflation factor exactly
`1 / 2` and inflation exactly `-1 / 2`: deflation under positive money growth. And the
same money growth at output growth `0` versus output growth `1` gives inflation
`moneyGrowth` versus `(moneyGrowth - 1) / 2`, strictly different. Money growth alone
determines neither the sign nor the size of inflation; the output and velocity legs of
the decomposition cannot be dropped. -/
theorem money_growth_is_not_inflation_NEGATIVE {e : PriceEconomy}
    (hmu : 0 < e.moneyGrowth) :
    inflationFactor { e with outputGrowth := 2 * e.moneyGrowth + 1, velocityGrowth := 0 } = 1 / 2 ∧
    inflationRate { e with outputGrowth := 2 * e.moneyGrowth + 1, velocityGrowth := 0 } = -1 / 2 ∧
    inflationRate { e with outputGrowth := 0, velocityGrowth := 0 } = e.moneyGrowth ∧
    inflationRate { e with outputGrowth := 1, velocityGrowth := 0 }
      = (e.moneyGrowth - 1) / 2 ∧
    inflationRate { e with outputGrowth := 1, velocityGrowth := 0 }
      < inflationRate { e with outputGrowth := 0, velocityGrowth := 0 } := by
  have hden : (1 + (2 * e.moneyGrowth + 1)) ≠ 0 := by
    have h1 : 0 < 1 + (2 * e.moneyGrowth + 1) := by linarith
    exact ne_of_gt h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (1 + e.moneyGrowth) * (1 + 0) / (1 + (2 * e.moneyGrowth + 1)) = 1 / 2
    field_simp
    ring
  · show (1 + e.moneyGrowth) * (1 + 0) / (1 + (2 * e.moneyGrowth + 1)) - 1 = -1 / 2
    field_simp
    ring
  · show (1 + e.moneyGrowth) * (1 + 0) / (1 + 0) - 1 = e.moneyGrowth
    field_simp
    ring
  · show (1 + e.moneyGrowth) * (1 + 0) / (1 + 1) - 1 = (e.moneyGrowth - 1) / 2
    field_simp
    ring
  · show (1 + e.moneyGrowth) * (1 + 0) / (1 + 1) - 1
      < (1 + e.moneyGrowth) * (1 + 0) / (1 + 0) - 1
    have h1 : (1 + e.moneyGrowth) * (1 + (0 : ℝ)) / (1 + 1) - 1
        = (e.moneyGrowth - 1) / 2 := by
      field_simp
      ring
    have h2 : (1 + e.moneyGrowth) * (1 + (0 : ℝ)) / (1 + 0) - 1 = e.moneyGrowth := by
      field_simp
      ring
    rw [h1, h2]
    linarith

#print axioms PriceLevelAndInflationDynamics.money_growth_is_not_inflation_NEGATIVE

/-- **NEGATIVE: a price-level anchor and an inflation anchor can conflict.** If the current
price level is above the anchor, bringing next period's level exactly to the anchor
requires inflation `anchorPriceLevel / priceLevel - 1`, strictly negative; so no economy
with positive target inflation can both return to the anchor next period and hit its
inflation target. The two anchors are different commitments: one promises a level, the
other a rate of change, and after an overshoot they demand opposite signs. -/
theorem anchor_conflict_NEGATIVE {e : PriceEconomy} (hM : 0 < e.moneyStock)
    (hY : 0 < e.realOutput) (hV : 0 < e.velocity) (hanchor : 0 < e.anchorPriceLevel)
    (habove : e.anchorPriceLevel < priceLevel e) (htarget : 0 < e.targetInflation)
    (hmu : -1 < e.moneyGrowth) (hg : -1 < e.outputGrowth)
    (hnu : -1 < e.velocityGrowth) :
    e.anchorPriceLevel / priceLevel e - 1 < 0 ∧
    ¬ (nextPriceLevel e = e.anchorPriceLevel ∧ inflationRate e = e.targetInflation) ∧
    (nextPriceLevel e = e.anchorPriceLevel
      → inflationRate e = e.anchorPriceLevel / priceLevel e - 1) := by
  have hP : 0 < priceLevel e := (price_level_formation hM hY hV).1
  have hYne : e.realOutput ≠ 0 := ne_of_gt hY
  have h1gne : (1 + e.outputGrowth) ≠ 0 := ne_of_gt (by linarith)
  have hneg : e.anchorPriceLevel / priceLevel e - 1 < 0 := by
    have h1 : e.anchorPriceLevel / priceLevel e < 1 := (div_lt_one hP).mpr habove
    linarith
  refine ⟨hneg, ?_, ?_⟩
  · intro hboth
    have hrate : inflationRate e = e.anchorPriceLevel / priceLevel e - 1 := by
      unfold inflationRate
      have hnext : nextPriceLevel e = priceLevel e * inflationFactor e := by
        unfold nextPriceLevel nextMoneyStock nextVelocity nextRealOutput priceLevel
          inflationFactor
        field_simp <;> ring
      rw [hboth.1] at hnext
      have hfac : inflationFactor e = e.anchorPriceLevel / priceLevel e := by
        rw [eq_div_iff (ne_of_gt hP)]
        linarith [hnext]
      rw [hfac]
    rw [hboth.2] at hrate
    linarith [hneg, htarget]
  · intro hnextanchor
    have hnext : nextPriceLevel e = priceLevel e * inflationFactor e := by
      unfold nextPriceLevel nextMoneyStock nextVelocity nextRealOutput priceLevel
        inflationFactor
      field_simp <;> ring
    rw [hnextanchor] at hnext
    have hfac : inflationFactor e = e.anchorPriceLevel / priceLevel e := by
      rw [eq_div_iff (ne_of_gt hP)]
      linarith [hnext]
    unfold inflationRate
    rw [hfac]

#print axioms PriceLevelAndInflationDynamics.anchor_conflict_NEGATIVE

/-- **NEGATIVE: fixed money is not a fixed price level.** With money growth and velocity
growth both zero and positive output growth, inflation is exactly
`-outputGrowth / (1 + outputGrowth)`, strictly negative, and next period's price level is
strictly below this period's. A constant money stock anchors nothing by itself when real
output moves; the anchor has to be stated in terms of the level or the rate, not the
stock alone. -/
theorem fixed_money_is_not_fixed_price_NEGATIVE {e : PriceEconomy}
    (hM : 0 < e.moneyStock) (hY : 0 < e.realOutput) (hV : 0 < e.velocity)
    (hg : 0 < e.outputGrowth) :
    inflationRate { e with moneyGrowth := 0, velocityGrowth := 0 }
      = -e.outputGrowth / (1 + e.outputGrowth) ∧
    inflationRate { e with moneyGrowth := 0, velocityGrowth := 0 } < 0 ∧
    nextPriceLevel { e with moneyGrowth := 0, velocityGrowth := 0 } < priceLevel e := by
  have hP : 0 < priceLevel e := (price_level_formation hM hY hV).1
  have h1gne : (1 + e.outputGrowth) ≠ 0 := ne_of_gt (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · show (1 + 0) * (1 + 0) / (1 + e.outputGrowth) - 1
      = -e.outputGrowth / (1 + e.outputGrowth)
    field_simp
    ring
  · show (1 + 0) * (1 + 0) / (1 + e.outputGrowth) - 1 < 0
    have h1 : (1 + (0 : ℝ)) * (1 + 0) / (1 + e.outputGrowth) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith
  · show e.moneyStock * (1 + 0) * (e.velocity * (1 + 0))
        / (e.realOutput * (1 + e.outputGrowth)) < priceLevel e
    unfold priceLevel
    rw [div_lt_div_iff₀ (mul_pos hY (by linarith)) hY]
    nlinarith [mul_pos (mul_pos hM hV) (mul_pos hg hY)]

#print axioms PriceLevelAndInflationDynamics.fixed_money_is_not_fixed_price_NEGATIVE

/-- **NEGATIVE: faster anchor adjustment is not always stabilising.** At adjustment speed
exactly `2` the gap flips sign at unchanged magnitude, so from any level off the anchor the
adjusted level is off the anchor on the other side and the path oscillates rather than
converging. At any speed above `2` the gap strictly grows in absolute value. The
stabilising range of the linear rule is bounded; overshooting the correction is a
different dynamics, not a faster version of convergence. -/
theorem adjustment_overshoot_NEGATIVE {e : PriceEconomy} :
    (∀ P : ℝ, e.adjustmentSpeed = 2 → P ≠ e.anchorPriceLevel →
      adjustedPrice e P - e.anchorPriceLevel = -(P - e.anchorPriceLevel) ∧
      adjustedPrice e P ≠ e.anchorPriceLevel ∧
      |adjustedPrice e P - e.anchorPriceLevel| = |P - e.anchorPriceLevel|) ∧
    (∀ P : ℝ, 2 < e.adjustmentSpeed → P ≠ e.anchorPriceLevel →
      |P - e.anchorPriceLevel| < |adjustedPrice e P - e.anchorPriceLevel|) := by
  have hgap : ∀ P : ℝ, adjustedPrice e P - e.anchorPriceLevel
      = (1 - e.adjustmentSpeed) * (P - e.anchorPriceLevel) := by
    intro P
    unfold adjustedPrice
    ring
  constructor
  · intro P hk hP
    have h1 : adjustedPrice e P - e.anchorPriceLevel = -(P - e.anchorPriceLevel) := by
      rw [hgap P, hk]
      ring
    refine ⟨h1, ?_, ?_⟩
    · intro hcontra
      rw [hcontra] at h1
      simp at h1
      exact hP (by linarith [h1])
    · rw [h1, abs_neg]
  · intro P hk hP
    rw [hgap P, abs_mul]
    have hfactor : 1 < |1 - e.adjustmentSpeed| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have hgap0 : 0 < |P - e.anchorPriceLevel| :=
      abs_pos.mpr (sub_ne_zero.mpr hP)
    nlinarith [mul_lt_mul_of_pos_right hfactor hgap0]

#print axioms PriceLevelAndInflationDynamics.adjustment_overshoot_NEGATIVE

/-- **The landed price legs, cited whole.** `EndogenousMoney.price_return` and
`young_balances`: under money growth the stationary price path returns `G / (1 + μ)` and
the young hold the whole stock at that price. `OLGMoney.price_clears` and `price_return`:
with a fixed stock the price level clears the money market and returns the growth factor.
`MoneyDynamics.infl_path`: inflation along an equilibrium balance path is the Euler ratio.
`MoneyDynamics.infl_limit_gt`: limiting inflation on a collapsing path exceeds stationary
inflation `(1 + μ) / G` whenever a stationary point exists. The scalar decomposition here
is the accounting frame those equilibrium paths live in, cited, not re-derived. -/
theorem cited_price_legs :
    (∀ (M0 : ℝ) (N0 : ℝ) (G : ℝ) (μ : ℝ) (m : ℝ), 0 < M0 → 0 < N0 → 0 < G →
      -1 < μ → 0 < m → ∀ t : ℕ,
      EndogenousMoney.price M0 N0 G μ m t
          / EndogenousMoney.price M0 N0 G μ m (t + 1) = EndogenousMoney.ret G μ ∧
      EndogenousMoney.Mstock M0 μ t / EndogenousMoney.Npop N0 G t
          / EndogenousMoney.price M0 N0 G μ m t = m) ∧
    (∀ (M : ℝ) (N0 : ℝ) (G : ℝ) (m : ℝ), 0 < M → 0 < N0 → 0 < G → 0 < m → ∀ t : ℕ,
      N0 * G ^ t * m * OLGMoney.price M N0 G m t = M ∧
      OLGMoney.price M N0 G m t / OLGMoney.price M N0 G m (t + 1) = G) ∧
    (∀ (γ : ℝ) (β : ℝ) (G : ℝ) (μ : ℝ) (e1 : ℝ) (e2 : ℝ) (m : ℕ → ℝ), 0 < G →
      -1 < μ → MoneyDynamics.IsPath γ β G μ e1 e2 m → ∀ t : ℕ,
      MoneyDynamics.infl G μ (m t) (m (t + 1))
        = β * (e2 + G * m (t + 1)) ^ (-γ) / (e1 - m t) ^ (-γ)) ∧
    (∀ (γ : ℝ) (β : ℝ) (G : ℝ) (μ : ℝ) (e1 : ℝ) (e2 : ℝ) (ms : ℝ), 0 < γ → 0 < β →
      0 < G → 0 < e1 → 0 < e2 → -1 < μ → MoneyDynamics.IsStat γ β G μ e1 e2 ms →
      (1 + μ) / G < β * (e1 / e2) ^ γ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M0 N0 G μ m hM hN hG hμ hm t
    exact ⟨EndogenousMoney.price_return (M0 := M0) (N0 := N0) (G := G) (μ := μ)
        (m := m) hM hN hG hμ hm t,
      EndogenousMoney.young_balances (M0 := M0) (N0 := N0) (G := G) (μ := μ)
        (m := m) hM hN hG hμ hm t⟩
  · intro M N0 G m hM hN hG hm t
    exact ⟨OLGMoney.price_clears (M := M) (N0 := N0) (G := G) (m := m) hN hG hm t,
      OLGMoney.price_return (M := M) (N0 := N0) (G := G) (m := m) hM hN hG hm t⟩
  · intro γ β G μ e1 e2 m hG hμ hp t
    exact MoneyDynamics.infl_path (γ := γ) (β := β) (G := G) (μ := μ) (e1 := e1)
      (e2 := e2) (m := m) hG hμ hp t
  · intro γ β G μ e1 e2 ms hγ hβ hG he1 he2 hμ hs
    exact MoneyDynamics.infl_limit_gt (γ := γ) (β := β) (G := G) (μ := μ) (e1 := e1)
      (e2 := e2) (ms := ms) hγ hβ hG he1 he2 hμ hs

#print axioms PriceLevelAndInflationDynamics.cited_price_legs

/-- The witness economy: money stock `400`, real output `100`, velocity `1 / 2`, money growth
`1 / 2`, output growth `1 / 4`, velocity growth `0`, target inflation `1 / 10`, anchor price
level `3`, nominal output target `300`, adjustment speed `1 / 2`, expected inflation
`1 / 10`, output gap `1 / 5`, supply shock `0`, Phillips slope `1 / 2`, nominal claim `60`,
nominal rate `8 / 25`. -/
noncomputable def witnessEconomy : PriceEconomy where
  moneyStock := 400
  realOutput := 100
  velocity := 1 / 2
  moneyGrowth := 1 / 2
  outputGrowth := 1 / 4
  velocityGrowth := 0
  targetInflation := 1 / 10
  anchorPriceLevel := 3
  nominalOutputTarget := 300
  adjustmentSpeed := 1 / 2
  expectedInflation := 1 / 10
  outputGap := 1 / 5
  supplyShock := 0
  phillipsSlope := 1 / 2
  nominalClaim := 60
  nominalRate := 8 / 25

#print axioms PriceLevelAndInflationDynamics.witnessEconomy

/-- **Non-vacuity witness.** Every headline quantity at the witness numbers: price level
`2`, nominal output `200`, real balances `200`, inflation factor `6 / 5` and inflation
`1 / 5`, next money `600`, next output `125`, next price level `12 / 5`, required money
growth for target `1 / 10` exactly `3 / 8`, anchor and nominal-anchor money stocks both
`600` (the anchors coincide here because `3 = 300 / 100`), adjusted price `5 / 2` after one
period and `11 / 4` after two with gap `-1 / 4`, Phillips inflation and surprise `1 / 5`
and `1 / 10`, claim real value `30` falling to `25`, gross real return `11 / 10`, real
seigniorage `250 / 3`, existing holders' money worth `500 / 3` next period, doubling money
forming price level `4` and doubling output forming `1`. The headline positivity hypotheses
are discharged at these numbers in the statement itself. -/
theorem witness_concrete : 0 < witnessEconomy.moneyStock ∧
    0 < witnessEconomy.realOutput ∧ 0 < witnessEconomy.velocity ∧
    -1 < witnessEconomy.moneyGrowth ∧ -1 < witnessEconomy.outputGrowth ∧
    -1 < witnessEconomy.velocityGrowth ∧ 0 < witnessEconomy.targetInflation ∧
    0 < witnessEconomy.anchorPriceLevel ∧ 0 < witnessEconomy.adjustmentSpeed ∧
    witnessEconomy.adjustmentSpeed ≤ 1 ∧ 0 < witnessEconomy.nominalClaim ∧
    priceLevel witnessEconomy = 2 ∧ nominalOutput witnessEconomy = 200 ∧
    realBalances witnessEconomy = 200 ∧ inflationFactor witnessEconomy = 6 / 5 ∧
    inflationRate witnessEconomy = 1 / 5 ∧ nextMoneyStock witnessEconomy = 600 ∧
    nextRealOutput witnessEconomy = 125 ∧ nextPriceLevel witnessEconomy = 12 / 5 ∧
    requiredMoneyGrowth witnessEconomy = 3 / 8 ∧
    anchorMoneyStock witnessEconomy = 600 ∧
    nominalAnchorMoneyStock witnessEconomy = 600 ∧
    adjustedPrice witnessEconomy (priceLevel witnessEconomy) = 5 / 2 ∧
    pricePath witnessEconomy (priceLevel witnessEconomy) 2 = 11 / 4 ∧
    pricePath witnessEconomy (priceLevel witnessEconomy) 2
        - witnessEconomy.anchorPriceLevel = -1 / 4 ∧
    phillipsInflation witnessEconomy = 1 / 5 ∧
    inflationSurprise witnessEconomy = 1 / 10 ∧
    realClaimValue witnessEconomy (priceLevel witnessEconomy) = 30 ∧
    realClaimValue witnessEconomy (nextPriceLevel witnessEconomy) = 25 ∧
    grossRealReturn witnessEconomy = 11 / 10 ∧
    realSeigniorage witnessEconomy = 250 / 3 ∧
    witnessEconomy.moneyStock / nextPriceLevel witnessEconomy = 500 / 3 ∧
    priceLevel { witnessEconomy with moneyStock := 2 * witnessEconomy.moneyStock } = 4 ∧
    priceLevel { witnessEconomy with realOutput := 2 * witnessEconomy.realOutput } = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, priceLevel, nominalOutput, realBalances, nextMoneyStock,
      nextRealOutput, nextVelocity, nextPriceLevel, inflationFactor, inflationRate,
      requiredMoneyGrowth, anchorMoneyStock, nominalAnchorMoneyStock, adjustedPrice,
      pricePath, phillipsInflation, inflationSurprise, realClaimValue, grossRealReturn,
      realSeigniorage]

#print axioms PriceLevelAndInflationDynamics.witness_concrete

end PriceLevelAndInflationDynamics
