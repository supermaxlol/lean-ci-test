/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousMoney
import FactorPrices
import FinancingClaims

/-!
# Real and nominal economy (Stage 1377)

Roadmap 1367--1416, Milestone 13 (1377--1381), Stage 1377:
real production versus nominal prices, accounting units, and
financial claims. The landed base prices factors in real terms
and exhausts real output between wage and rent
(`FactorPrices.euler`, `FactorPrices.homogeneous`), derives
money's return and the real wealth identity
(`EndogenousMoney.price_return`, `EndogenousMoney.cons_id`),
and settles claims against a pool that never pays more than it
holds (`FinancingClaims.par_trilemma`,
`FinancingClaims.units_value`). No landed stage states the
dictionary itself: which objects are real (quantities,
relative prices, shares, real claim values), which are nominal
(price level, money stock, nominal wage, face values, nominal
profit), and exactly what a change of nominal scale does and
does not do. This stage builds that dictionary as a scalar
economy and proves its neutrality, redistribution and
accounting consequences, with NEGATIVEs where the nominal side
is asked to do real work.

A `NominalEconomy` has `realOutput` and `labourInput`
quantities, a `priceLevel` converting real values to nominal
amounts, a `moneyStock`, a `nominalWage`, a `nominalClaim` of
fixed face value, an `indexedShare` of real output, an
`inflationRate`, a `nominalInterestRate`, and a
`moneyGrowthRate`. Every real quantity is a deflation by the
price level or a ratio in which it cancels; every nominal
amount is the price level times a real value.

**Results.**

* `nominal_real_dictionary`: nominal output is price level
  times real output; deflating it returns real output;
  inflating a relative price and deflating back (and the
  reverse) is the identity; nominal output is positive.
* `homogeneity_neutrality`: redenominating by any positive
  factor -- price level, money stock, nominal wage and claim
  scaled together -- leaves real wage, real balances, real
  claim value, labour share, indexed claim and real output
  exactly unchanged, while nominal output scales. The unit of
  account is a ruler, not a resource.
* `relative_prices_and_budgets`: nominal price ratios are
  relative price ratios, nominal order is relative order, the
  real value of nominal expenditure is its relative-price
  cost, and nominal affordability against a nominal budget is
  exactly relative-price cost within the budget's real value.
* `quantity_equation_accounting`: velocity as nominal output
  over money stock satisfies `M * V = P * Y` exactly, is
  positive, makes real balances output over velocity, and the
  implied price level at prevailing velocity is the prevailing
  level, scaling with money at fixed velocity. Accounting,
  not causation -- see the NEGATIVE below.
* `wage_share_and_surplus`: labour share is real wage times
  labour over real output; nominal surplus is price level
  times real surplus, same sign; labour plus surplus share is
  one; a nominal wage rise matched by a price rise leaves the
  share unchanged. Shares and signs are real; levels nominal.
* `nominal_versus_indexed_claims`: a fixed nominal claim
  loses real value strictly as the price level rises; an
  indexed claim is worth its output share at every price
  level, its nominal value rising with the level; they are
  equal exactly at break-even `D / (sigma * Y)`, indexed
  worth more above it, nominal more below it.
* `inflation_redistribution`: the nominal claim's next real
  value is its current real value deflated by the inflation
  factor, strictly less; the creditor's real loss is exactly
  current real value times `pi / (1 + pi)`, positive, and
  exactly the debtor's gain. Inflation here is a measured
  transfer, not a disappearance.
* `seigniorage_and_dilution`: at money growth equal to
  inflation, new money is the growth rate times the stock,
  worth `pi * M / (P * (1 + pi))` real at new prices;
  aggregate real balances are exactly maintained; existing
  holders' dilution loss equals the issuer's seigniorage
  exactly.
* `nominal_units_create_nothing_NEGATIVE` (NEGATIVE):
  scaling all nominal magnitudes by a factor above one
  strictly raises nominal output and changes no real quantity
  at all. Creating nominal units creates no real resources.
* `claims_exceed_output_NEGATIVE` (NEGATIVE): total nominal
  claims exceed nominal output exactly when total real claims
  exceed real output; then no payments from output honour
  both claims in full -- someone is paid strictly below claim.
  Claims are bounded by production however denominated; the
  scalar shadow of `FinancingClaims.par_trilemma`.
* `nominal_profit_NEGATIVE` (NEGATIVE): at four times the
  price level, half the real surplus presents as twice the
  nominal surplus. Rising nominal profit alone is no evidence
  of rising real performance.
* `positive_nominal_rate_NEGATIVE` (NEGATIVE): net real
  return is exactly `(i - pi) / (1 + pi)`; a positive nominal
  rate below inflation is a strictly negative real return,
  equal to inflation is zero real, above is positive real.
* `quantity_identity_NEGATIVE` (NEGATIVE): every positive
  price level is consistent with the quantity equation at
  some velocity, and doubled money is consistent with an
  unchanged price level at half velocity. The identity pins
  no magnitude by itself.
* `cited_nominal_legs`: landed legs cited whole --
  `EndogenousMoney.price_return`/`cons_id`,
  `FinancingClaims.units_value`/`par_trilemma`,
  `FactorPrices.euler`/`homogeneous`.
* `witness_concrete`: output `100`, labour `50`, price level
  `2`, money `400`, nominal wage `3`, claim `60`, indexed
  share `1 / 5`, inflation and money growth `1 / 4`, nominal
  rate `1 / 10`: nominal output `200`, real wage `3 / 2`,
  labour share `3 / 4`, surpluses `50` nominal and `25` real,
  claim `30` real, indexed `20` real and `40` nominal,
  break-even `3`, velocity `1 / 2`, real balances `200`, next
  price level `5 / 2`, claim then `24` real, loss `6`, gross
  real return `22 / 25`, net `-3 / 25`, new money `100`,
  seigniorage `40` equal to dilution, tenfold redenomination
  giving nominal output `2000` at unchanged real wage `3 / 2`.

**Supplied:** real output and labour, price level, money
stock, nominal wage, claim face value, indexed share,
inflation, nominal rate, money growth rate.
**Derived:** the dictionary and its inverses, redenomination
neutrality, relative-price and budget invariance, the quantity
equation as accounting, shares with sign preservation, the
claim break-even, the exact inflation transfer, seigniorage
as dilution, and all five NEGATIVEs.

**Built on.** `EndogenousMoney` (`price_return`, `cons_id`),
`FinancingClaims` (`units_value`, `par_trilemma`),
`FactorPrices` (`euler`, `homogeneous`), cited as proved
there, not re-derived. Neighbouring Milestone 13 stages are
drafted in parallel, prose-cited only, not imported.

**Status: PARTIAL.** The scalar dictionary is complete as
stated: one price level, one nominal and one indexed claim,
one inflation period. Not yet joined: an equilibrium price
level (money demand, sticky prices, price-setting), many
goods with a moving-weight price index, maturities and
default, bank money against the landed ledger stages,
exchange rates between accounting units, join to landed GE.

**Not claimed.** No neutrality claim for any real economy --
neutrality is exact only for pure redenomination, and the
inflation results show where non-neutrality enters, through
fixed nominal claims; no costless indexation; no optimal
inflation; the quantity equation is not claimed false, only
undetermining alone; no number about any real economy.
-/

noncomputable section

namespace RealAndNominalEconomy

open scoped BigOperators

/-- A scalar real-and-nominal economy. Each field on its own
line with its own type. -/
structure NominalEconomy where
  realOutput : ℝ
  labourInput : ℝ
  priceLevel : ℝ
  moneyStock : ℝ
  nominalWage : ℝ
  nominalClaim : ℝ
  indexedShare : ℝ
  inflationRate : ℝ
  nominalInterestRate : ℝ
  moneyGrowthRate : ℝ

#print axioms RealAndNominalEconomy.NominalEconomy

/-- Nominal output: real output valued at the price level. -/
noncomputable def nominalOutput (e : NominalEconomy) : ℝ :=
  e.priceLevel * e.realOutput

#print axioms RealAndNominalEconomy.nominalOutput

/-- Real value of a nominal amount: deflate by the price
level. -/
noncomputable def realValue (e : NominalEconomy) (x : ℝ) : ℝ :=
  x / e.priceLevel

#print axioms RealAndNominalEconomy.realValue

/-- Nominal price of a good with relative (real) price `p`. -/
noncomputable def nominalPriceOf (e : NominalEconomy) (p : ℝ) : ℝ :=
  e.priceLevel * p

#print axioms RealAndNominalEconomy.nominalPriceOf

/-- Relative (real) price behind a nominal price `q`. -/
noncomputable def relativePriceOf (e : NominalEconomy) (q : ℝ) : ℝ :=
  q / e.priceLevel

#print axioms RealAndNominalEconomy.relativePriceOf

/-- The real wage, in output per unit of labour. -/
noncomputable def realWage (e : NominalEconomy) : ℝ :=
  e.nominalWage / e.priceLevel

#print axioms RealAndNominalEconomy.realWage

/-- The nominal wage bill. -/
noncomputable def wageBill (e : NominalEconomy) : ℝ :=
  e.nominalWage * e.labourInput

#print axioms RealAndNominalEconomy.wageBill

/-- The labour share of nominal output. -/
noncomputable def labourShare (e : NominalEconomy) : ℝ :=
  wageBill e / nominalOutput e

#print axioms RealAndNominalEconomy.labourShare

/-- Nominal surplus: nominal output less the wage bill. -/
noncomputable def nominalSurplus (e : NominalEconomy) : ℝ :=
  nominalOutput e - wageBill e

#print axioms RealAndNominalEconomy.nominalSurplus

/-- Real surplus: real output less the real wage bill. -/
noncomputable def realSurplus (e : NominalEconomy) : ℝ :=
  e.realOutput - realWage e * e.labourInput

#print axioms RealAndNominalEconomy.realSurplus

/-- Real value of the fixed nominal claim. -/
noncomputable def realClaimValue (e : NominalEconomy) : ℝ :=
  e.nominalClaim / e.priceLevel

#print axioms RealAndNominalEconomy.realClaimValue

/-- Real value of the indexed claim: its share of real
output at every price level. -/
noncomputable def indexedRealValue (e : NominalEconomy) : ℝ :=
  e.indexedShare * e.realOutput

#print axioms RealAndNominalEconomy.indexedRealValue

/-- Nominal value of the indexed claim. -/
noncomputable def indexedNominalValue (e : NominalEconomy) : ℝ :=
  e.priceLevel * indexedRealValue e

#print axioms RealAndNominalEconomy.indexedNominalValue

/-- Real money balances. -/
noncomputable def realBalances (e : NominalEconomy) : ℝ :=
  e.moneyStock / e.priceLevel

#print axioms RealAndNominalEconomy.realBalances

/-- Velocity: nominal output per unit of money stock, the
residual making the quantity equation an identity. -/
noncomputable def velocity (e : NominalEconomy) : ℝ :=
  nominalOutput e / e.moneyStock

#print axioms RealAndNominalEconomy.velocity

/-- Price level implied by money, velocity and real output:
`M * V / Y`. -/
noncomputable def impliedPriceLevel (e : NominalEconomy) (V : ℝ) : ℝ :=
  e.moneyStock * V / e.realOutput

#print axioms RealAndNominalEconomy.impliedPriceLevel

/-- Next period's price level at the inflation rate. -/
noncomputable def nextPriceLevel (e : NominalEconomy) : ℝ :=
  e.priceLevel * (1 + e.inflationRate)

#print axioms RealAndNominalEconomy.nextPriceLevel

/-- Real value of the nominal claim next period. -/
noncomputable def nextRealClaimValue (e : NominalEconomy) : ℝ :=
  e.nominalClaim / nextPriceLevel e

#print axioms RealAndNominalEconomy.nextRealClaimValue

/-- Creditor's real loss on the nominal claim over one
inflation period; the debtor's gain is the same number. -/
noncomputable def claimRealLoss (e : NominalEconomy) : ℝ :=
  realClaimValue e - nextRealClaimValue e

#print axioms RealAndNominalEconomy.claimRealLoss

/-- Gross real return on nominal lending. -/
noncomputable def grossRealReturn (e : NominalEconomy) : ℝ :=
  (1 + e.nominalInterestRate) / (1 + e.inflationRate)

#print axioms RealAndNominalEconomy.grossRealReturn

/-- Net real return on nominal lending. -/
noncomputable def netRealReturn (e : NominalEconomy) : ℝ :=
  grossRealReturn e - 1

#print axioms RealAndNominalEconomy.netRealReturn

/-- New money issued at the money growth rate. -/
noncomputable def newMoney (e : NominalEconomy) : ℝ :=
  e.moneyGrowthRate * e.moneyStock

#print axioms RealAndNominalEconomy.newMoney

/-- Real seigniorage: new money at next period's prices. -/
noncomputable def seigniorageReal (e : NominalEconomy) : ℝ :=
  newMoney e / nextPriceLevel e

#print axioms RealAndNominalEconomy.seigniorageReal

/-- Redenomination by `c`: price level, money stock, nominal
wage and claim scale by `c`; real quantities, shares and
rates are untouched. -/
noncomputable def redenominated (e : NominalEconomy) (c : ℝ) :
    NominalEconomy where
  realOutput := e.realOutput
  labourInput := e.labourInput
  priceLevel := c * e.priceLevel
  moneyStock := c * e.moneyStock
  nominalWage := c * e.nominalWage
  nominalClaim := c * e.nominalClaim
  indexedShare := e.indexedShare
  inflationRate := e.inflationRate
  nominalInterestRate := e.nominalInterestRate
  moneyGrowthRate := e.moneyGrowthRate

#print axioms RealAndNominalEconomy.redenominated

/-- **The dictionary is exact.** Nominal output is price
level times real output, deflation inverts inflation in both
directions, nominal output is positive. -/
theorem nominal_real_dictionary {e : NominalEconomy}
    (hP : 0 < e.priceLevel) (hY : 0 < e.realOutput) :
    nominalOutput e = e.priceLevel * e.realOutput ∧
    realValue e (nominalOutput e) = e.realOutput ∧
    (∀ p : ℝ, relativePriceOf e (nominalPriceOf e p) = p) ∧
    (∀ q : ℝ, nominalPriceOf e (relativePriceOf e q) = q) ∧
    0 < nominalOutput e := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold realValue nominalOutput
    field_simp
  · intro p
    unfold relativePriceOf nominalPriceOf
    field_simp
  · intro q
    unfold nominalPriceOf relativePriceOf
    field_simp
  · unfold nominalOutput
    exact mul_pos hP hY

#print axioms RealAndNominalEconomy.nominal_real_dictionary

/-- **Redenomination neutrality.** Scaling price level,
money, nominal wage and claim together leaves every real
magnitude and share exactly unchanged; nominal output
scales. -/
theorem homogeneity_neutrality {e : NominalEconomy}
    (hP : 0 < e.priceLevel) (hY : 0 < e.realOutput)
    {c : ℝ} (hc : 0 < c) :
    realWage (redenominated e c) = realWage e ∧
    realBalances (redenominated e c) = realBalances e ∧
    realClaimValue (redenominated e c) = realClaimValue e ∧
    labourShare (redenominated e c) = labourShare e ∧
    indexedRealValue (redenominated e c)
      = indexedRealValue e ∧
    (redenominated e c).realOutput = e.realOutput ∧
    nominalOutput (redenominated e c)
      = c * nominalOutput e := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · show (c * e.nominalWage) / (c * e.priceLevel)
        = e.nominalWage / e.priceLevel
    field_simp
  · show (c * e.moneyStock) / (c * e.priceLevel)
        = e.moneyStock / e.priceLevel
    field_simp
  · show (c * e.nominalClaim) / (c * e.priceLevel)
        = e.nominalClaim / e.priceLevel
    field_simp
  · show (c * e.nominalWage) * e.labourInput
        / ((c * e.priceLevel) * e.realOutput)
      = e.nominalWage * e.labourInput
        / (e.priceLevel * e.realOutput)
    field_simp
  · show (c * e.priceLevel) * e.realOutput
        = c * (e.priceLevel * e.realOutput)
    ring

#print axioms RealAndNominalEconomy.homogeneity_neutrality

/-- **Relative prices and budgets are real.** Nominal ratios
and order are relative ones; nominal affordability is
relative-price cost within the budget's real value. -/
theorem relative_prices_and_budgets {e : NominalEconomy}
    (hP : 0 < e.priceLevel) :
    (∀ p₁ : ℝ, ∀ p₂ : ℝ, p₂ ≠ 0 →
      nominalPriceOf e p₁ / nominalPriceOf e p₂ = p₁ / p₂) ∧
    (∀ p₁ : ℝ, ∀ p₂ : ℝ,
      nominalPriceOf e p₁ < nominalPriceOf e p₂ ↔ p₁ < p₂) ∧
    (∀ p₁ : ℝ, ∀ p₂ : ℝ, ∀ x₁ : ℝ, ∀ x₂ : ℝ,
      realValue e (nominalPriceOf e p₁ * x₁
          + nominalPriceOf e p₂ * x₂)
        = p₁ * x₁ + p₂ * x₂) ∧
    (∀ p₁ : ℝ, ∀ p₂ : ℝ, ∀ x₁ : ℝ, ∀ x₂ : ℝ, ∀ B : ℝ,
      nominalPriceOf e p₁ * x₁ + nominalPriceOf e p₂ * x₂ ≤ B
        ↔ p₁ * x₁ + p₂ * x₂ ≤ realValue e B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p₁ p₂ hp₂
    unfold nominalPriceOf
    field_simp
  · intro p₁ p₂
    unfold nominalPriceOf
    exact mul_lt_mul_iff_of_pos_left hP
  · intro p₁ p₂ x₁ x₂
    unfold realValue nominalPriceOf
    field_simp
  · intro p₁ p₂ x₁ x₂ B
    have hcost : nominalPriceOf e p₁ * x₁
          + nominalPriceOf e p₂ * x₂
        = e.priceLevel * (p₁ * x₁ + p₂ * x₂) := by
      unfold nominalPriceOf
      ring
    rw [hcost]
    unfold realValue
    rw [le_div_iff₀ hP]
    constructor
    · intro h
      nlinarith [h]
    · intro h
      nlinarith [h]

#print axioms RealAndNominalEconomy.relative_prices_and_budgets

/-- **The quantity equation as accounting.** `M * V = P * Y`
exactly, velocity positive, real balances output over
velocity, implied price level scaling with money at fixed
velocity. -/
theorem quantity_equation_accounting {e : NominalEconomy}
    (hP : 0 < e.priceLevel) (hY : 0 < e.realOutput)
    (hM : 0 < e.moneyStock) :
    e.moneyStock * velocity e = nominalOutput e ∧
    0 < velocity e ∧
    realBalances e = e.realOutput / velocity e ∧
    impliedPriceLevel e (velocity e) = e.priceLevel ∧
    (∀ c : ℝ, 0 < c →
      impliedPriceLevel { e with moneyStock := c * e.moneyStock }
          (velocity e)
        = c * e.priceLevel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold velocity nominalOutput
    field_simp
  · unfold velocity nominalOutput
    exact div_pos (mul_pos hP hY) hM
  · unfold realBalances velocity nominalOutput
    field_simp
  · unfold impliedPriceLevel velocity nominalOutput
    field_simp
  · intro c hc
    show (c * e.moneyStock) * velocity e / e.realOutput
        = c * e.priceLevel
    unfold velocity nominalOutput
    field_simp

#print axioms RealAndNominalEconomy.quantity_equation_accounting

/-- **Shares and signs are real; levels nominal.** Labour
share from the real wage, nominal surplus the price level
times real surplus with the same sign, shares exhausting
output. -/
theorem wage_share_and_surplus {e : NominalEconomy}
    (hP : 0 < e.priceLevel) (hY : 0 < e.realOutput) :
    labourShare e
      = realWage e * e.labourInput / e.realOutput ∧
    nominalSurplus e = e.priceLevel * realSurplus e ∧
    (0 < nominalSurplus e ↔ 0 < realSurplus e) ∧
    labourShare e + nominalSurplus e / nominalOutput e = 1 ∧
    (∀ c : ℝ, 0 < c →
      labourShare { e with
          nominalWage := c * e.nominalWage,
          priceLevel := c * e.priceLevel }
        = labourShare e) := by
  have hsurplus : nominalSurplus e
      = e.priceLevel * realSurplus e := by
    unfold nominalSurplus realSurplus realWage
      nominalOutput wageBill
    field_simp
  refine ⟨?_, hsurplus, ?_, ?_, ?_⟩
  · unfold labourShare realWage wageBill nominalOutput
    field_simp
  · rw [hsurplus]
    constructor
    · intro h
      by_contra hneg
      push Not at hneg
      have hle := mul_nonpos_of_nonneg_of_nonpos hP.le hneg
      linarith
    · intro h
      exact mul_pos hP h
  · unfold labourShare nominalSurplus wageBill
      nominalOutput
    field_simp
    ring
  · intro c hc
    show (c * e.nominalWage) * e.labourInput
        / ((c * e.priceLevel) * e.realOutput)
      = e.nominalWage * e.labourInput
        / (e.priceLevel * e.realOutput)
    field_simp

#print axioms RealAndNominalEconomy.wage_share_and_surplus

/-- **Nominal versus indexed claims.** The nominal claim
falls in real value as the price level rises; the indexed
claim holds its output share; break-even at
`D / (sigma * Y)`. -/
theorem nominal_versus_indexed_claims {e : NominalEconomy}
    (hP : 0 < e.priceLevel) (hY : 0 < e.realOutput)
    (hD : 0 < e.nominalClaim) (hσ : 0 < e.indexedShare) :
    realClaimValue e = e.nominalClaim / e.priceLevel ∧
    (∀ P₂ : ℝ, e.priceLevel < P₂ →
      e.nominalClaim / P₂ < realClaimValue e) ∧
    (∀ P₂ : ℝ,
      indexedRealValue { e with priceLevel := P₂ }
        = indexedRealValue e) ∧
    indexedNominalValue e
      = e.priceLevel * (e.indexedShare * e.realOutput) ∧
    e.nominalClaim / (e.nominalClaim
        / (e.indexedShare * e.realOutput))
      = indexedRealValue e ∧
    (∀ P₂ : ℝ,
      e.nominalClaim / (e.indexedShare * e.realOutput) < P₂ →
      e.nominalClaim / P₂ < indexedRealValue e) ∧
    (∀ P₂ : ℝ, 0 < P₂ →
      P₂ < e.nominalClaim / (e.indexedShare * e.realOutput) →
      indexedRealValue e < e.nominalClaim / P₂) := by
  have hσY : (0 : ℝ) < e.indexedShare * e.realOutput :=
    mul_pos hσ hY
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro P₂ hlt
    unfold realClaimValue
    rw [div_lt_div_iff₀ (by linarith) hP]
    nlinarith [mul_pos hD (sub_pos.mpr hlt)]
  · intro P₂
    rfl
  · unfold indexedRealValue
    field_simp
  · intro P₂ hlt
    have hP₂ : (0 : ℝ) < P₂ := by
      have hbe : (0 : ℝ)
          < e.nominalClaim
            / (e.indexedShare * e.realOutput) :=
        div_pos hD hσY
      linarith
    unfold indexedRealValue
    rw [div_lt_iff₀ hP₂]
    rw [div_lt_iff₀ hσY] at hlt
    nlinarith [hlt]
  · intro P₂ hP₂ hlt
    unfold indexedRealValue
    rw [lt_div_iff₀ hP₂]
    rw [lt_div_iff₀ hσY] at hlt
    nlinarith [hlt]

#print axioms RealAndNominalEconomy.nominal_versus_indexed_claims

/-- **Inflation is an exact transfer.** The claim's next
real value is deflated by the inflation factor; creditor
loss is current real value times `pi / (1 + pi)`, the
debtor's gain. -/
theorem inflation_redistribution {e : NominalEconomy}
    (hP : 0 < e.priceLevel) (hD : 0 < e.nominalClaim)
    (hπ : 0 < e.inflationRate) :
    nextPriceLevel e
      = e.priceLevel * (1 + e.inflationRate) ∧
    nextRealClaimValue e
      = realClaimValue e / (1 + e.inflationRate) ∧
    nextRealClaimValue e < realClaimValue e ∧
    claimRealLoss e
      = realClaimValue e
        * (e.inflationRate / (1 + e.inflationRate)) ∧
    0 < claimRealLoss e ∧
    realClaimValue e - nextRealClaimValue e
      = claimRealLoss e := by
  have h1π : (0 : ℝ) < 1 + e.inflationRate := by linarith
  have hreal : (0 : ℝ) < realClaimValue e := by
    unfold realClaimValue
    exact div_pos hD hP
  have hloss : claimRealLoss e
      = realClaimValue e
        * (e.inflationRate / (1 + e.inflationRate)) := by
    unfold claimRealLoss realClaimValue nextRealClaimValue
      nextPriceLevel
    field_simp
    ring
  refine ⟨rfl, ?_, ?_, hloss, ?_, rfl⟩
  · unfold nextRealClaimValue realClaimValue nextPriceLevel
    field_simp
  · have hpos : (0 : ℝ) < claimRealLoss e := by
      rw [hloss]
      exact mul_pos hreal (div_pos hπ h1π)
    unfold claimRealLoss at hpos
    linarith
  · rw [hloss]
    exact mul_pos hreal (div_pos hπ h1π)

#print axioms RealAndNominalEconomy.inflation_redistribution

/-- **Seigniorage is dilution.** At money growth equal to
inflation, real balances are maintained and holders'
dilution loss equals issuer seigniorage exactly. -/
theorem seigniorage_and_dilution {e : NominalEconomy}
    (hP : 0 < e.priceLevel) (hM : 0 < e.moneyStock)
    (hπ : 0 < e.inflationRate)
    (hμ : e.moneyGrowthRate = e.inflationRate) :
    newMoney e = e.inflationRate * e.moneyStock ∧
    seigniorageReal e
      = e.inflationRate * e.moneyStock
        / (e.priceLevel * (1 + e.inflationRate)) ∧
    0 < seigniorageReal e ∧
    (e.moneyStock + newMoney e) / nextPriceLevel e
      = realBalances e ∧
    realBalances e - e.moneyStock / nextPriceLevel e
      = seigniorageReal e := by
  have h1π : (0 : ℝ) < 1 + e.inflationRate := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold newMoney
    rw [hμ]
  · unfold seigniorageReal newMoney nextPriceLevel
    rw [hμ]
  · unfold seigniorageReal newMoney nextPriceLevel
    rw [hμ]
    exact div_pos (mul_pos hπ hM) (mul_pos hP h1π)
  · unfold newMoney nextPriceLevel realBalances
    rw [hμ]
    field_simp
  · have hPne : e.priceLevel ≠ 0 := ne_of_gt hP
    have h1πne : (1 + e.inflationRate) ≠ 0 := ne_of_gt h1π
    unfold realBalances seigniorageReal newMoney nextPriceLevel
    rw [hμ]
    field_simp; ring

#print axioms RealAndNominalEconomy.seigniorage_and_dilution

/-- **NEGATIVE: nominal units create nothing real.** Scaling
nominal magnitudes up raises nominal output and changes no
real quantity at all. -/
theorem nominal_units_create_nothing_NEGATIVE
    {e : NominalEconomy} (hP : 0 < e.priceLevel)
    (hY : 0 < e.realOutput) {c : ℝ} (hc : 1 < c) :
    nominalOutput e < nominalOutput (redenominated e c) ∧
    (redenominated e c).realOutput = e.realOutput ∧
    realWage (redenominated e c) = realWage e ∧
    realBalances (redenominated e c) = realBalances e ∧
    realClaimValue (redenominated e c) = realClaimValue e ∧
    indexedRealValue (redenominated e c)
      = indexedRealValue e ∧
    labourShare (redenominated e c) = labourShare e := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hneut := homogeneity_neutrality (e := e) hP hY hc0
  refine ⟨?_, hneut.2.2.2.2.2.1, hneut.1, hneut.2.1,
    hneut.2.2.1, hneut.2.2.2.2.1, hneut.2.2.2.1⟩
  rw [hneut.2.2.2.2.2.2]
  unfold nominalOutput
  nlinarith [mul_pos (sub_pos.mpr hc) (mul_pos hP hY)]

#print axioms RealAndNominalEconomy.nominal_units_create_nothing_NEGATIVE

/-- **NEGATIVE: claims cannot exceed production.** Nominal
claims exceed nominal output exactly when real claims exceed
real output; then someone is paid below claim. -/
theorem claims_exceed_output_NEGATIVE {e : NominalEconomy}
    (hP : 0 < e.priceLevel) :
    (nominalOutput e
        < e.nominalClaim + indexedNominalValue e
      ↔ e.realOutput
        < realClaimValue e + indexedRealValue e) ∧
    (e.realOutput
        < realClaimValue e + indexedRealValue e →
      ∀ x : ℝ, ∀ y : ℝ, x + y ≤ e.realOutput →
        x < realClaimValue e ∨ y < indexedRealValue e) := by
  constructor
  · unfold nominalOutput indexedNominalValue
      realClaimValue indexedRealValue
    have hkey : e.priceLevel
        * (e.nominalClaim / e.priceLevel)
        = e.nominalClaim := by
      field_simp
    constructor
    · intro h
      have h2 : e.priceLevel * e.realOutput
          < e.priceLevel
            * (e.nominalClaim / e.priceLevel
              + e.indexedShare * e.realOutput) := by
        rw [mul_add, hkey]
        exact h
      exact lt_of_mul_lt_mul_left h2 hP.le
    · intro h
      have h2 := mul_lt_mul_of_pos_left h hP
      rw [mul_add, hkey] at h2
      exact h2
  · intro hexcess x y hpay
    by_contra hboth
    push Not at hboth
    linarith

#print axioms RealAndNominalEconomy.claims_exceed_output_NEGATIVE

/-- **NEGATIVE: nominal profit growth is not real
performance.** Four times the price level on half the real
surplus presents as twice the nominal surplus. -/
theorem nominal_profit_NEGATIVE {P : ℝ} {s : ℝ}
    (hP : 0 < P) (hs : 0 < s) :
    (4 * P) * (s / 2) = 2 * (P * s) ∧
    P * s < (4 * P) * (s / 2) ∧
    s / 2 < s := by
  refine ⟨by ring, ?_, by linarith⟩
  nlinarith [mul_pos hP hs]

#print axioms RealAndNominalEconomy.nominal_profit_NEGATIVE

/-- **NEGATIVE: a positive nominal rate can be a negative
real return.** Net real return is `(i - pi) / (1 + pi)`;
only distance from inflation settles its sign. -/
theorem positive_nominal_rate_NEGATIVE {e : NominalEconomy}
    (hπ : 0 < e.inflationRate) :
    netRealReturn e
      = (e.nominalInterestRate - e.inflationRate)
        / (1 + e.inflationRate) ∧
    (0 < e.nominalInterestRate →
      e.nominalInterestRate < e.inflationRate →
      grossRealReturn e < 1 ∧ netRealReturn e < 0) ∧
    (e.nominalInterestRate = e.inflationRate →
      netRealReturn e = 0) ∧
    (e.inflationRate < e.nominalInterestRate →
      0 < netRealReturn e) := by
  have h1π : (0 : ℝ) < 1 + e.inflationRate := by linarith
  have hnet : netRealReturn e
      = (e.nominalInterestRate - e.inflationRate)
        / (1 + e.inflationRate) := by
    unfold netRealReturn grossRealReturn
    field_simp
    ring
  refine ⟨hnet, ?_, ?_, ?_⟩
  · intro _ hlt
    constructor
    · unfold grossRealReturn
      rw [div_lt_one h1π]
      linarith
    · rw [hnet]
      exact div_neg_of_neg_of_pos (by linarith) h1π
  · intro heq
    rw [hnet, heq]
    simp
  · intro hlt
    rw [hnet]
    exact div_pos (by linarith) h1π

#print axioms RealAndNominalEconomy.positive_nominal_rate_NEGATIVE

/-- **NEGATIVE: the quantity identity determines no price
level.** Every positive level fits at some velocity; doubled
money fits an unchanged level at half velocity. -/
theorem quantity_identity_NEGATIVE {e : NominalEconomy}
    (hP : 0 < e.priceLevel) (hY : 0 < e.realOutput)
    (hM : 0 < e.moneyStock) :
    (∀ P₂ : ℝ, 0 < P₂ →
      ∃ V : ℝ, e.moneyStock * V = P₂ * e.realOutput) ∧
    (∃ V : ℝ, (2 * e.moneyStock) * V = nominalOutput e ∧
      V = velocity e / 2) := by
  constructor
  · intro P₂ _
    refine ⟨P₂ * e.realOutput / e.moneyStock, ?_⟩
    field_simp
  · refine ⟨velocity e / 2, ?_, rfl⟩
    unfold velocity nominalOutput
    field_simp

#print axioms RealAndNominalEconomy.quantity_identity_NEGATIVE

/-- **The cited legs, whole.** Landed money return and real
wealth identity, units at value and the par trilemma, real
factor-price exhaustion and homogeneity, as proved there. -/
theorem cited_nominal_legs :
    (∀ (M0 : ℝ) (N0 : ℝ) (G : ℝ) (μ : ℝ) (m : ℝ),
      0 < M0 → 0 < N0 → 0 < G → -1 < μ → 0 < m →
      ∀ t : ℕ,
        EndogenousMoney.price M0 N0 G μ m t
            / EndogenousMoney.price M0 N0 G μ m (t + 1)
          = EndogenousMoney.ret G μ) ∧
    (∀ (G : ℝ) (μ : ℝ) (y : ℝ) (m : ℝ), -1 < μ →
      y + EndogenousMoney.tr G μ m
          + EndogenousMoney.ret G μ * m
        = y + G * m) ∧
    (∀ {m : ℝ} {v : ℝ}, 0 < v → (m / v) * v = m) ∧
    (∀ {ι : Type*} (s : Finset ι) (D : ι → ℝ)
        (pay : ι → ℝ) (A : ℝ),
      (∑ i ∈ s, pay i) ≤ A → A < (∑ i ∈ s, D i) →
      ∃ i ∈ s, pay i < D i) ∧
    (∀ (A : ℝ) (α : ℝ) (K : ℝ) (L : ℝ),
      0 < K → 0 < L →
      FactorPrices.wage A α K L * L
          + FactorPrices.rent A α K L * K
        = FactorPrices.output A α K L) ∧
    (∀ (A : ℝ) (α : ℝ) (K : ℝ) (L : ℝ) (c : ℝ),
      0 < c → 0 < K → 0 < L →
      FactorPrices.wage A α (c * K) (c * L)
          = FactorPrices.wage A α K L ∧
      FactorPrices.rent A α (c * K) (c * L)
          = FactorPrices.rent A α K L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M0 N0 G μ m hM hN hG hμ hm t
    exact EndogenousMoney.price_return (M0 := M0)
      (N0 := N0) (G := G) (μ := μ) (m := m) hM hN hG hμ hm t
  · intro G μ y m hμ
    exact EndogenousMoney.cons_id (G := G) (μ := μ)
      (y := y) (m := m) hμ
  · intro m v hv
    exact FinancingClaims.units_value (m := m) (v := v) hv
  · intro ι s D pay A hpay hshort
    exact FinancingClaims.par_trilemma (ι := ι) s D pay A
      hpay hshort
  · intro A α K L hK hL
    exact FactorPrices.euler (A := A) (α := α) (K := K)
      (L := L) hK hL
  · intro A α K L c hc hK hL
    exact FactorPrices.homogeneous (A := A) (α := α)
      (K := K) (L := L) (c := c) hc hK hL

#print axioms RealAndNominalEconomy.cited_nominal_legs

/-- The witness economy: output `100`, labour `50`, price
level `2`, money `400`, nominal wage `3`, claim `60`,
indexed share `1 / 5`, inflation and money growth `1 / 4`,
nominal rate `1 / 10`. -/
noncomputable def witnessEconomy : NominalEconomy where
  realOutput := 100
  labourInput := 50
  priceLevel := 2
  moneyStock := 400
  nominalWage := 3
  nominalClaim := 60
  indexedShare := 1 / 5
  inflationRate := 1 / 4
  nominalInterestRate := 1 / 10
  moneyGrowthRate := 1 / 4

#print axioms RealAndNominalEconomy.witnessEconomy

/-- **Non-vacuity witness.** Every headline quantity at the
witness numbers, with headline hypotheses discharged in the
statement itself. -/
theorem witness_concrete :
    0 < witnessEconomy.priceLevel ∧
    0 < witnessEconomy.realOutput ∧
    0 < witnessEconomy.moneyStock ∧
    0 < witnessEconomy.nominalClaim ∧
    0 < witnessEconomy.indexedShare ∧
    0 < witnessEconomy.inflationRate ∧
    witnessEconomy.moneyGrowthRate
      = witnessEconomy.inflationRate ∧
    nominalOutput witnessEconomy = 200 ∧
    realWage witnessEconomy = 3 / 2 ∧
    wageBill witnessEconomy = 150 ∧
    labourShare witnessEconomy = 3 / 4 ∧
    nominalSurplus witnessEconomy = 50 ∧
    realSurplus witnessEconomy = 25 ∧
    realClaimValue witnessEconomy = 30 ∧
    indexedRealValue witnessEconomy = 20 ∧
    indexedNominalValue witnessEconomy = 40 ∧
    witnessEconomy.nominalClaim
        / (witnessEconomy.indexedShare
          * witnessEconomy.realOutput) = 3 ∧
    realBalances witnessEconomy = 200 ∧
    velocity witnessEconomy = 1 / 2 ∧
    impliedPriceLevel witnessEconomy
        (velocity witnessEconomy) = 2 ∧
    nextPriceLevel witnessEconomy = 5 / 2 ∧
    nextRealClaimValue witnessEconomy = 24 ∧
    claimRealLoss witnessEconomy = 6 ∧
    grossRealReturn witnessEconomy = 22 / 25 ∧
    netRealReturn witnessEconomy = -3 / 25 ∧
    newMoney witnessEconomy = 100 ∧
    seigniorageReal witnessEconomy = 40 ∧
    realBalances witnessEconomy
        - witnessEconomy.moneyStock
          / nextPriceLevel witnessEconomy = 40 ∧
    realClaimValue witnessEconomy
        + indexedRealValue witnessEconomy = 50 ∧
    nominalOutput (redenominated witnessEconomy 10)
      = 2000 ∧
    realWage (redenominated witnessEconomy 10) = 3 / 2 ∧
    realBalances (redenominated witnessEconomy 10) = 200 ∧
    nominalPriceOf witnessEconomy 2 = 4 ∧
    nominalPriceOf witnessEconomy 5 = 10 ∧
    nominalPriceOf witnessEconomy 2
        / nominalPriceOf witnessEconomy 5 = 2 / 5 ∧
    (4 * witnessEconomy.priceLevel)
        * (realSurplus witnessEconomy / 2) = 100 ∧
    realValue witnessEconomy
        (nominalOutput witnessEconomy) = 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, nominalOutput, realWage,
      wageBill, labourShare, nominalSurplus, realSurplus,
      realClaimValue, indexedRealValue, indexedNominalValue,
      realBalances, velocity, impliedPriceLevel,
      nextPriceLevel, nextRealClaimValue, claimRealLoss,
      grossRealReturn, netRealReturn, newMoney,
      seigniorageReal, redenominated, nominalPriceOf,
      realValue]

#print axioms RealAndNominalEconomy.witness_concrete

/-- **Headline.** This joins the main nominal legs.
The nominal real dictionary, homogeneity and the quantity
equation hold together.
PARTIAL. OPEN derivation: price level formation from money
demand and supply behaviour. -/
theorem nominal_headline {e : NominalEconomy}
    (hP : 0 < e.priceLevel) (hY : 0 < e.realOutput)
    (hM : 0 < e.moneyStock) {c : ℝ} (hc : 0 < c) :
    realValue e (nominalOutput e) = e.realOutput ∧
    realWage (redenominated e c) = realWage e ∧
    e.moneyStock * velocity e = nominalOutput e ∧
    0 < velocity e :=
  ⟨(nominal_real_dictionary (e := e) hP hY).2.1,
    (homogeneity_neutrality (e := e) hP hY hc).1,
    (quantity_equation_accounting (e := e) hP hY hM).1,
    (quantity_equation_accounting (e := e) hP hY hM).2.1⟩

#print axioms RealAndNominalEconomy.nominal_headline

/-- **Headline witness.** The witness economy satisfies every
headline hypothesis at redenomination factor three. -/
theorem headline_witness :
    realWage (redenominated witnessEconomy 3)
        = realWage witnessEconomy ∧
    0 < velocity witnessEconomy :=
  let h := nominal_headline (e := witnessEconomy)
    (by norm_num [witnessEconomy])
    (by norm_num [witnessEconomy])
    (by norm_num [witnessEconomy]) (c := 3) (by norm_num)
  ⟨h.2.1, h.2.2.2⟩

#print axioms RealAndNominalEconomy.headline_witness

/-- **NEGATIVE.** Drop `0 < priceLevel`. With negative price
level nominal output is not positive. -/
theorem headline_NEGATIVE :
    ¬ 0 < nominalOutput
        { witnessEconomy with priceLevel := -2 } := by
  norm_num [nominalOutput, witnessEconomy]

#print axioms RealAndNominalEconomy.headline_NEGATIVE

end RealAndNominalEconomy
