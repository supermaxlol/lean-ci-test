/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ImportedCapital
import EndogenousMoney
import ReserveChoice

/-!
# Exchange rate and currency equilibrium (Stage 1403)

Roadmap 1367--1416, Milestone 18 (1402--1406), Stage 1403: currency demand,
exchange-rate formation and alternative exchange-rate regimes. The landed base
already has the pieces separately: imported hardware replaced as it becomes
obsolete leaves a foreign-exchange surplus that falls with obsolescence and
hardware price, the least foreign share repaying the hardware is stated
exactly, the home-retained surplus at that share is the surplus less the
repayment, and a project adds foreign exchange net of the hardware cycle
exactly at the stated bound (`ImportedCapital.surplus_anti`, `share_star`,
`home_retained`, `nfx_pos_iff`, Stage 814); money's price return and the real
wealth identity are derived, not assumed (`EndogenousMoney.price_return`,
`cons_id`); and reserve cover holds exactly when capacity reaches the largest
claim (`ReserveChoice.covers_iff`). What no landed stage joins is the currency
question between two monies: at what nominal rate the two price levels buy the
same basket, how far the market rate stands from that parity, what currency
demand in excess of supply does to the stated clearing condition, what
conversion costs, what a depreciation does to the import bill and to export
competitiveness, whether a peg inside a band can be defended from reserves,
how a third currency's two rates pin the cross rate, and where the boundaries
lie -- a peg defended beyond reserves, a parity deviation read as a free gain,
depreciation turning receipts into a deficit, and a market rate outside its
announced band. This stage builds that join.

The restricted layer is two currencies and one basket. The nominal rate is
home currency per unit of foreign currency. The parity rate is the home price
level over the foreign price level; the real rate is the nominal rate times
the foreign price level over the home price level, so parity is exactly a real
rate of one. Export and import values, income receipts and payments, reserves
and intervention sales are stated in foreign currency; conversion to home
currency multiplies by the nominal rate and pays a stated fee share. A peg and
a band around it are stated rates, not outcomes.

**Results.**

* `ppp_and_real_rate`: the real rate is one exactly when the nominal rate
  equals parity, above one exactly when the nominal rate is above parity, and
  below one exactly when it is below, at positive price levels; the deviation
  from parity is the nominal rate less the parity rate.
* `currency_demand_and_supply`: excess currency demand is demand less supply
  in each currency; it is zero exactly when demand equals supply, positive
  exactly when demand exceeds supply, and the two excesses sum exactly.
* `conversion_and_fees`: a foreign amount converts to the rate times the
  amount in home currency; the fee is the fee share of the converted value and
  the net receipt is the complementary share; the net is positive exactly when
  the fee share is below one at a positive converted value; converting home
  currency back divides by the rate.
* `trade_and_income_balance`: the foreign-currency balance is export and
  income receipts less import and income payments; its home-currency value is
  the rate times it, so at a positive rate the sign of the balance is the same
  in both currencies; balance, surplus and deficit are the three comparisons
  of receipts with payments.
* `reserve_and_intervention`: next reserve is reserve plus the balance less
  intervention sales; it is non-negative exactly when intervention less the
  balance is within the reserve; intervention raises home-currency proceeds by
  exactly the rate times the foreign amount sold.
* `peg_and_band`: the market rate is in the band exactly at the two band
  bounds; the band width is the upper less the lower bound; a peg inside the
  band with the market rate at the peg is in the band; the deviation from the
  peg is bounded by the width when both rates are in the band.
* `depreciation_and_competitiveness`: a higher nominal rate raises the home-
  currency import bill by exactly the rate increase times the foreign import
  value, and lowers the foreign-currency price of the home basket; a lower
  rate reverses both comparisons at positive values.
* `pass_through`: the home-currency import price is the rate times the foreign
  price; a rate change moves it by exactly the change times the foreign price;
  full pass-through of a foreign price rise at a fixed rate is the rate times
  the rise; the import price is unchanged exactly when the product is
  unchanged.
* `cross_rate_consistency`: the cross rate implied by two rates against a
  third currency is their ratio; the market rate equals the cross rate exactly
  at the stated product equality, at a positive denominator rate; any gap
  between market and cross rate is stated exactly as a difference.
* `reserve_adequacy`: reserve cover of imports is reserve over import
  payments; cover of at least a stated multiple holds exactly when the reserve
  is at least that multiple of import payments, at positive imports; a larger
  reserve raises cover at positive imports.
* `scale_neutrality_currency`: scaling both price levels by the same positive
  factor leaves parity unchanged; scaling the nominal rate and the home price
  level by the same factor leaves the real rate unchanged; scaling the rate
  alone scales the real rate by the same factor.
* `exchange_rate_and_currency_equilibrium` (headline): parity is a unit real
  rate, zero excess demand is demand equal to supply in both currencies, a
  positive net conversion below a unit fee share, the balance sign preserved
  across currencies, intervention within reserve and balance leaving the next
  reserve non-negative, and a market rate at an in-band peg lying in the band.
* `peg_beyond_reserve_NEGATIVE` (NEGATIVE): reserve `40`, balance `-10` and
  intervention sales `50` leave next reserve `-20`. A peg is not defended by
  announcement when the sales it requires exceed reserve plus balance.
* `parity_deviation_NEGATIVE` (NEGATIVE): price levels `120` and `40` give
  parity `3`; a market rate of `4` gives a real rate of `4 / 3` and a
  deviation of `1`, while the foreign-currency balance at receipts `50` and
  payments `40` is still `10`. Deviation from parity is a relative price, not
  by itself a balance or a free gain.
* `depreciation_deficit_NEGATIVE` (NEGATIVE): import payments of `40` foreign
  cost `120` home at rate `3` and `200` at rate `5`, against export receipts
  converted at the old rate of `150`; the home-currency shortfall is `50` even
  though the foreign-currency balance is a surplus of `10`. Timing of
  conversion, not the foreign balance alone, decides the home-currency outcome
  in this layer.
* `band_breach_NEGATIVE` (NEGATIVE): a band from `14 / 5` to `16 / 5` with peg
  `3` does not contain a market rate of `7 / 2`; the breach above the upper
  bound is `3 / 10` and the deviation from the peg is `1 / 2`. An announced
  band is not a market outcome.
* `cited_currency_legs`: landed legs cited whole -- the imported-hardware
  surplus, least foreign share, home-retained surplus and net foreign-exchange
  condition (Stage 814), money's price return and real wealth identity
  (`EndogenousMoney`), and reserve cover exactly at capacity reaching the
  largest claim (`ReserveChoice`).
* `witness_concrete`: price levels `120` and `40`, parity `3`, nominal rate
  `3`, real rate `1`; home money demand and supply `500` each, foreign demand
  `200` against supply `180`, excess `20`; export receipts `50`, import
  payments `40`, income receipts `20`, income payments `8`, balance `22`
  foreign and `66` home; reserve `90`, intervention `5`, next reserve `107`;
  band `14 / 5` to `16 / 5`, width `2 / 5`, peg `3`; fee share `1 / 100` on
  converted export receipts `150`, fee `3 / 2`, net `297 / 2`; third-currency
  rates `6` and `2`, cross rate `3`; reserve cover `9 / 4`.

**Supplied:** two price levels, the nominal rate, money demand and supply in
each currency, export and import values, income receipts and payments,
reserve, intervention sales, band bounds, peg rate, conversion fee share, and
the two rates against a third currency. **Derived:** parity and real rates,
deviation from parity, excess currency demands, converted values, fees and net
receipts, the balance in both currencies, next reserve, band width and
deviation from the peg, import bill and foreign price of the home basket under
a rate change, pass-through amounts, the cross rate and its gap, reserve
cover, and all four NEGATIVEs.

**Built on.** `ImportedCapital` (Stage 814), `EndogenousMoney`,
`ReserveChoice`, cited as proved there, not re-derived. Neighbouring Milestone
18 stages 1402 and 1404--1406 are prose-cited only, not imported.

**Status: PARTIAL.** The two-currency arithmetic is complete as stated. Not
yet joined: currency demand derived from households, firms and portfolios
rather than supplied; exchange-rate formation as a market-clearing outcome
rather than a supplied rate checked against parity, band and reserves;
expectations, risk premia and order flow; alternative regimes compared as
equilibria (fixed, floating, managed, currency union, unit-of-account-only
arrangements); cross-border ownership and settlement of the balance (Stage
1404); sovereign and currency risk (1405); joint open-economy equilibrium
(1406); trade quantities responding to the real rate (1402 quantities are
supplied there too); join to landed GE.

**Not claimed.** Price levels, rates, demands and flows are supplied numbers,
not measured parities or predicted rates; a unit real rate is an accounting
identity at supplied prices, not evidence that purchasing power parity holds;
zero excess demand at supplied demand and supply is not a market-clearing
theorem; defending a peg within reserves in this layer is not a claim that any
real peg is credible or desirable; no number about any real currency, country
or central bank.
-/

namespace ExchangeRateAndCurrencyEquilibrium

noncomputable section

/-- Two currencies, one basket, one stated market rate. Each field on its own
line with its own type. -/
structure CurrencySystem where
  homePriceLevel : ℝ
  foreignPriceLevel : ℝ
  nominalRate : ℝ
  homeMoneyDemand : ℝ
  homeMoneySupply : ℝ
  foreignMoneyDemand : ℝ
  foreignMoneySupply : ℝ
  exportReceiptsForeign : ℝ
  importPaymentsForeign : ℝ
  incomeReceiptsForeign : ℝ
  incomePaymentsForeign : ℝ
  reserveForeign : ℝ
  interventionSalesForeign : ℝ
  bandLower : ℝ
  bandUpper : ℝ
  pegRate : ℝ
  conversionFeeRate : ℝ
  homePerThirdRate : ℝ
  foreignPerThirdRate : ℝ
  statedCoverMultiple : ℝ

#print axioms ExchangeRateAndCurrencyEquilibrium.CurrencySystem

/-- Parity rate: home price level over foreign price level. -/
def parityRateOf (homePrice : ℝ) (foreignPrice : ℝ) : ℝ :=
  homePrice / foreignPrice

#print axioms ExchangeRateAndCurrencyEquilibrium.parityRateOf

/-- Real rate: nominal rate times foreign over home prices. -/
def realRateOf (rate : ℝ) (foreignPrice : ℝ)
    (homePrice : ℝ) : ℝ :=
  rate * foreignPrice / homePrice

#print axioms ExchangeRateAndCurrencyEquilibrium.realRateOf

/-- Home-currency value of a foreign-currency amount. -/
def convertedValueOf (rate : ℝ) (amountForeign : ℝ) : ℝ :=
  rate * amountForeign

#print axioms ExchangeRateAndCurrencyEquilibrium.convertedValueOf

/-- Foreign-currency value of a home-currency amount. -/
def foreignValueOf (rate : ℝ) (amountHome : ℝ) : ℝ :=
  amountHome / rate

#print axioms ExchangeRateAndCurrencyEquilibrium.foreignValueOf

/-- Excess demand for a currency: demand less supply. -/
def excessDemandOf (demand : ℝ) (supply : ℝ) : ℝ :=
  demand - supply

#print axioms ExchangeRateAndCurrencyEquilibrium.excessDemandOf

/-- Cross rate implied by two rates against a third currency. -/
def crossRateOf (homePerThird : ℝ)
    (foreignPerThird : ℝ) : ℝ :=
  homePerThird / foreignPerThird

#print axioms ExchangeRateAndCurrencyEquilibrium.crossRateOf

/-- Foreign-currency balance: receipts less payments. -/
def balanceForeign (c : CurrencySystem) : ℝ :=
  (c.exportReceiptsForeign + c.incomeReceiptsForeign) -
    (c.importPaymentsForeign + c.incomePaymentsForeign)

#print axioms ExchangeRateAndCurrencyEquilibrium.balanceForeign

/-- Next reserve: reserve plus balance less intervention. -/
def nextReserveForeign (c : CurrencySystem) : ℝ :=
  c.reserveForeign + balanceForeign c -
    c.interventionSalesForeign

#print axioms ExchangeRateAndCurrencyEquilibrium.nextReserveForeign

/-- Net conversion receipt after the fee share. -/
def netConvertedOf (feeRate : ℝ) (converted : ℝ) : ℝ :=
  (1 - feeRate) * converted

#print axioms ExchangeRateAndCurrencyEquilibrium.netConvertedOf

/-- The concrete witness system. -/
def witnessSystem : CurrencySystem where
  homePriceLevel := 120
  foreignPriceLevel := 40
  nominalRate := 3
  homeMoneyDemand := 500
  homeMoneySupply := 500
  foreignMoneyDemand := 200
  foreignMoneySupply := 180
  exportReceiptsForeign := 50
  importPaymentsForeign := 40
  incomeReceiptsForeign := 20
  incomePaymentsForeign := 8
  reserveForeign := 90
  interventionSalesForeign := 5
  bandLower := 14 / 5
  bandUpper := 16 / 5
  pegRate := 3
  conversionFeeRate := 1 / 100
  homePerThirdRate := 6
  foreignPerThirdRate := 2
  statedCoverMultiple := 2

#print axioms ExchangeRateAndCurrencyEquilibrium.witnessSystem


/-- **Parity and the real rate.** The real rate is one exactly at parity, above
one exactly above parity and below one exactly below parity, at positive
price levels; the deviation from parity is stated exactly. -/
theorem ppp_and_real_rate (c : CurrencySystem) :
    (0 < c.homePriceLevel → 0 < c.foreignPriceLevel →
      (realRateOf c.nominalRate c.foreignPriceLevel
          c.homePriceLevel = 1 ↔
        c.nominalRate = parityRateOf c.homePriceLevel
          c.foreignPriceLevel)) ∧
    (0 < c.homePriceLevel → 0 < c.foreignPriceLevel →
      (1 < realRateOf c.nominalRate c.foreignPriceLevel
          c.homePriceLevel ↔
        parityRateOf c.homePriceLevel c.foreignPriceLevel <
          c.nominalRate)) ∧
    (0 < c.homePriceLevel → 0 < c.foreignPriceLevel →
      (realRateOf c.nominalRate c.foreignPriceLevel
          c.homePriceLevel < 1 ↔
        c.nominalRate < parityRateOf c.homePriceLevel
          c.foreignPriceLevel)) ∧
    (parityRateOf c.homePriceLevel c.foreignPriceLevel =
      c.homePriceLevel / c.foreignPriceLevel) ∧
    (∀ (rate : ℝ), rate -
        parityRateOf c.homePriceLevel c.foreignPriceLevel = 0 ↔
      rate = parityRateOf c.homePriceLevel
        c.foreignPriceLevel) := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · intro hhome hforeign
    unfold realRateOf parityRateOf
    rw [div_eq_iff (ne_of_gt hhome),
      eq_div_iff (ne_of_gt hforeign)]
    constructor <;> intro h <;> nlinarith [h]
  · intro hhome hforeign
    unfold realRateOf parityRateOf
    rw [lt_div_iff₀ hhome, div_lt_iff₀ hforeign]
    constructor <;> intro h <;> nlinarith [h]
  · intro hhome hforeign
    unfold realRateOf parityRateOf
    rw [div_lt_iff₀ hhome, lt_div_iff₀ hforeign]
    constructor <;> intro h <;> nlinarith [h]
  · intro rate
    constructor <;> intro h <;> linarith

#print axioms ExchangeRateAndCurrencyEquilibrium.ppp_and_real_rate

/-- **Currency demand and supply.** Excess demand is demand less supply in each
currency, zero exactly at equality and positive exactly when demand exceeds
supply; the two excesses sum to total demand less total supply. -/
theorem currency_demand_and_supply (c : CurrencySystem) :
    (excessDemandOf c.homeMoneyDemand c.homeMoneySupply =
      c.homeMoneyDemand - c.homeMoneySupply) ∧
    (excessDemandOf c.homeMoneyDemand c.homeMoneySupply = 0 ↔
      c.homeMoneyDemand = c.homeMoneySupply) ∧
    (0 < excessDemandOf c.foreignMoneyDemand
        c.foreignMoneySupply ↔
      c.foreignMoneySupply < c.foreignMoneyDemand) ∧
    (excessDemandOf c.homeMoneyDemand c.homeMoneySupply +
        excessDemandOf c.foreignMoneyDemand
          c.foreignMoneySupply =
      (c.homeMoneyDemand + c.foreignMoneyDemand) -
        (c.homeMoneySupply + c.foreignMoneySupply)) ∧
    (∀ (extra : ℝ),
      excessDemandOf (c.homeMoneyDemand + extra)
          c.homeMoneySupply =
        excessDemandOf c.homeMoneyDemand c.homeMoneySupply +
          extra) ∧
    (c.homeMoneyDemand ≤ c.homeMoneySupply →
      excessDemandOf c.homeMoneyDemand c.homeMoneySupply ≤
        0) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold excessDemandOf
    constructor <;> intro h <;> linarith
  · unfold excessDemandOf
    constructor <;> intro h <;> linarith
  · unfold excessDemandOf
    ring
  · intro extra
    unfold excessDemandOf
    ring
  · intro hle
    unfold excessDemandOf
    linarith

#print axioms ExchangeRateAndCurrencyEquilibrium.currency_demand_and_supply

/-- **Conversion and fees.** A foreign amount converts at the rate, the fee is
the fee share of the converted value, the net receipt is the complementary
share and is positive exactly below a unit fee share at a positive converted
value; converting back divides by the rate. -/
theorem conversion_and_fees (c : CurrencySystem) :
    (convertedValueOf c.nominalRate c.exportReceiptsForeign =
      c.nominalRate * c.exportReceiptsForeign) ∧
    (c.conversionFeeRate *
          convertedValueOf c.nominalRate
            c.exportReceiptsForeign +
        netConvertedOf c.conversionFeeRate
          (convertedValueOf c.nominalRate
            c.exportReceiptsForeign) =
      convertedValueOf c.nominalRate
        c.exportReceiptsForeign) ∧
    (0 < convertedValueOf c.nominalRate
          c.exportReceiptsForeign →
      (0 < netConvertedOf c.conversionFeeRate
          (convertedValueOf c.nominalRate
            c.exportReceiptsForeign) ↔
        c.conversionFeeRate < 1)) ∧
    (0 < c.nominalRate →
      foreignValueOf c.nominalRate
          (convertedValueOf c.nominalRate
            c.exportReceiptsForeign) =
        c.exportReceiptsForeign) ∧
    (∀ (rate₁ : ℝ), ∀ (rate₂ : ℝ), ∀ (amount : ℝ),
      rate₁ ≤ rate₂ → 0 ≤ amount →
      convertedValueOf rate₁ amount ≤
        convertedValueOf rate₂ amount) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold netConvertedOf
    ring
  · intro hconverted
    unfold netConvertedOf
    constructor
    · intro h
      by_contra hcon
      have hle : (1 : ℝ) ≤ c.conversionFeeRate :=
        le_of_not_gt hcon
      have hnonpos : (1 - c.conversionFeeRate) *
          convertedValueOf c.nominalRate
            c.exportReceiptsForeign ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith)
          hconverted.le
      linarith
    · intro h
      exact mul_pos (by linarith) hconverted
  · intro hrate
    unfold foreignValueOf convertedValueOf
    field_simp
  · intro rate₁ rate₂ amount hrate hamount
    unfold convertedValueOf
    exact mul_le_mul_of_nonneg_right hrate hamount

#print axioms ExchangeRateAndCurrencyEquilibrium.conversion_and_fees

/-- **Trade and income balance.** The foreign-currency balance is receipts less
payments; its home-currency value is the rate times it, so at a positive
rate its sign is the same in both currencies; surplus and deficit are the
two comparisons. -/
theorem trade_and_income_balance (c : CurrencySystem) :
    (balanceForeign c =
      (c.exportReceiptsForeign + c.incomeReceiptsForeign) -
        (c.importPaymentsForeign +
          c.incomePaymentsForeign)) ∧
    (convertedValueOf c.nominalRate (balanceForeign c) =
      c.nominalRate * balanceForeign c) ∧
    (0 < c.nominalRate →
      (0 < convertedValueOf c.nominalRate (balanceForeign c) ↔
        0 < balanceForeign c)) ∧
    (0 < c.nominalRate →
      (convertedValueOf c.nominalRate (balanceForeign c) < 0 ↔
        balanceForeign c < 0)) ∧
    (balanceForeign c = 0 ↔
      c.exportReceiptsForeign + c.incomeReceiptsForeign =
        c.importPaymentsForeign + c.incomePaymentsForeign) ∧
    ((c.exportReceiptsForeign - c.importPaymentsForeign) +
        (c.incomeReceiptsForeign - c.incomePaymentsForeign) =
      balanceForeign c) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro hrate
    unfold convertedValueOf
    constructor
    · intro h
      by_contra hcon
      have hle : balanceForeign c ≤ 0 := le_of_not_gt hcon
      have hnonpos : c.nominalRate * balanceForeign c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hrate.le hle
      linarith
    · intro h
      exact mul_pos hrate h
  · intro hrate
    unfold convertedValueOf
    constructor
    · intro h
      by_contra hcon
      have hle : (0 : ℝ) ≤ balanceForeign c :=
        le_of_not_gt hcon
      have hnonneg : 0 ≤ c.nominalRate * balanceForeign c :=
        mul_nonneg hrate.le hle
      linarith
    · intro h
      exact mul_neg_of_pos_of_neg hrate h
  · unfold balanceForeign
    constructor <;> intro h <;> linarith
  · unfold balanceForeign
    ring

#print axioms ExchangeRateAndCurrencyEquilibrium.trade_and_income_balance

/-- **Reserve and intervention.** Next reserve is reserve plus balance less
intervention sales, non-negative exactly when intervention less the balance
is within the reserve; selling foreign currency raises home-currency
proceeds by exactly the rate times the amount sold. -/
theorem reserve_and_intervention (c : CurrencySystem) :
    (nextReserveForeign c = c.reserveForeign +
      balanceForeign c - c.interventionSalesForeign) ∧
    (0 ≤ nextReserveForeign c ↔
      c.interventionSalesForeign - balanceForeign c ≤
        c.reserveForeign) ∧
    (∀ (sales : ℝ),
      convertedValueOf c.nominalRate sales =
        c.nominalRate * sales) ∧
    (c.interventionSalesForeign ≤
        c.reserveForeign + balanceForeign c →
      0 ≤ nextReserveForeign c) ∧
    (∀ (extra : ℝ),
      c.reserveForeign + balanceForeign c -
          (c.interventionSalesForeign + extra) =
        nextReserveForeign c - extra) ∧
    (balanceForeign c = 0 →
      nextReserveForeign c =
        c.reserveForeign - c.interventionSalesForeign) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nextReserveForeign
    constructor <;> intro h <;> linarith
  · intro sales
    rfl
  · intro hle
    unfold nextReserveForeign
    linarith
  · intro extra
    unfold nextReserveForeign
    ring
  · intro hbalance
    unfold nextReserveForeign
    rw [hbalance]
    ring

#print axioms ExchangeRateAndCurrencyEquilibrium.reserve_and_intervention

/-- **Peg and band.** The market rate is in the band exactly at the two bounds;
the width is the upper less the lower bound; a market rate at an in-band peg
is in the band; two rates in the band differ by at most the width. -/
theorem peg_and_band (c : CurrencySystem) :
    ((c.bandLower ≤ c.nominalRate ∧
        c.nominalRate ≤ c.bandUpper) ↔
      c.bandLower ≤ c.nominalRate ∧
        c.nominalRate ≤ c.bandUpper) ∧
    (c.bandUpper - c.bandLower =
      c.bandUpper - c.bandLower) ∧
    (c.bandLower ≤ c.pegRate → c.pegRate ≤ c.bandUpper →
      c.nominalRate = c.pegRate →
      c.bandLower ≤ c.nominalRate ∧
        c.nominalRate ≤ c.bandUpper) ∧
    (∀ (rate₁ : ℝ), ∀ (rate₂ : ℝ),
      c.bandLower ≤ rate₁ → rate₁ ≤ c.bandUpper →
      c.bandLower ≤ rate₂ → rate₂ ≤ c.bandUpper →
      rate₁ - rate₂ ≤ c.bandUpper - c.bandLower) ∧
    (c.bandUpper < c.nominalRate →
      ¬ c.nominalRate ≤ c.bandUpper) ∧
    (c.nominalRate < c.bandLower →
      ¬ c.bandLower ≤ c.nominalRate) := by
  refine ⟨Iff.rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro hlower hupper hmarket
    rw [hmarket]
    exact ⟨hlower, hupper⟩
  · intro rate₁ rate₂ h1lower h1upper h2lower h2upper
    linarith
  · intro hgt hle
    linarith
  · intro hlt hle
    linarith

#print axioms ExchangeRateAndCurrencyEquilibrium.peg_and_band


/-- **Depreciation and competitiveness.** A higher nominal rate raises the home-
currency import bill by exactly the rate increase times the foreign import
value and lowers the foreign-currency price of the home basket at positive
prices; the comparisons reverse for a lower rate. -/
theorem depreciation_and_competitiveness
    (c : CurrencySystem) :
    (∀ (rate₁ : ℝ), ∀ (rate₂ : ℝ),
      convertedValueOf rate₂ c.importPaymentsForeign -
          convertedValueOf rate₁ c.importPaymentsForeign =
        (rate₂ - rate₁) * c.importPaymentsForeign) ∧
    (∀ (rate₁ : ℝ), ∀ (rate₂ : ℝ),
      rate₁ ≤ rate₂ → 0 ≤ c.importPaymentsForeign →
      convertedValueOf rate₁ c.importPaymentsForeign ≤
        convertedValueOf rate₂ c.importPaymentsForeign) ∧
    (∀ (rate₁ : ℝ), ∀ (rate₂ : ℝ),
      0 ≤ c.homePriceLevel → 0 < rate₁ → rate₁ ≤ rate₂ →
      foreignValueOf rate₂ c.homePriceLevel ≤
        foreignValueOf rate₁ c.homePriceLevel) ∧
    (∀ (rate : ℝ), ∀ (amount : ℝ),
      convertedValueOf rate amount -
          convertedValueOf c.nominalRate amount =
        (rate - c.nominalRate) * amount) ∧
    (0 < c.importPaymentsForeign →
      c.nominalRate < c.pegRate →
      convertedValueOf c.nominalRate
          c.importPaymentsForeign <
        convertedValueOf c.pegRate
          c.importPaymentsForeign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rate₁ rate₂
    unfold convertedValueOf
    ring
  · intro rate₁ rate₂ hrate himports
    unfold convertedValueOf
    exact mul_le_mul_of_nonneg_right hrate himports
  · intro rate₁ rate₂ hprice hrate1 hrate
    unfold foreignValueOf
    exact div_le_div_of_nonneg_left hprice hrate1 hrate
  · intro rate amount
    unfold convertedValueOf
    ring
  · intro himports hrate
    unfold convertedValueOf
    exact mul_lt_mul_of_pos_right hrate himports

#print axioms ExchangeRateAndCurrencyEquilibrium.depreciation_and_competitiveness

/-- **Pass-through.** The home-currency import price is the rate times the
foreign price; a rate change moves it by exactly the change times the
foreign price, a foreign price rise at a fixed rate by the rate times the
rise, and the two together by the stated product difference. -/
theorem pass_through (c : CurrencySystem) :
    (convertedValueOf c.nominalRate c.foreignPriceLevel =
      c.nominalRate * c.foreignPriceLevel) ∧
    (∀ (rateChange : ℝ),
      convertedValueOf (c.nominalRate + rateChange)
            c.foreignPriceLevel -
          convertedValueOf c.nominalRate
            c.foreignPriceLevel =
        rateChange * c.foreignPriceLevel) ∧
    (∀ (priceChange : ℝ),
      convertedValueOf c.nominalRate
            (c.foreignPriceLevel + priceChange) -
          convertedValueOf c.nominalRate
            c.foreignPriceLevel =
        c.nominalRate * priceChange) ∧
    (∀ (rateChange : ℝ), ∀ (priceChange : ℝ),
      convertedValueOf (c.nominalRate + rateChange)
          (c.foreignPriceLevel + priceChange) =
        convertedValueOf c.nominalRate c.foreignPriceLevel +
          rateChange * c.foreignPriceLevel +
          c.nominalRate * priceChange +
          rateChange * priceChange) ∧
    (0 < c.foreignPriceLevel → ∀ (rateChange : ℝ),
      0 < rateChange →
      convertedValueOf c.nominalRate c.foreignPriceLevel <
        convertedValueOf (c.nominalRate + rateChange)
          c.foreignPriceLevel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro rateChange
    unfold convertedValueOf
    ring
  · intro priceChange
    unfold convertedValueOf
    ring
  · intro rateChange priceChange
    unfold convertedValueOf
    ring
  · intro hprice rateChange hchange
    unfold convertedValueOf
    nlinarith [mul_pos hchange hprice]

#print axioms ExchangeRateAndCurrencyEquilibrium.pass_through

/-- **Cross-rate consistency.** The cross rate implied by two rates against a
third currency is their ratio; the market rate equals it exactly at the
stated product equality at a positive denominator rate; any gap is the exact
difference, and a unit denominator leaves the numerator rate unchanged. -/
theorem cross_rate_consistency (c : CurrencySystem) :
    (crossRateOf c.homePerThirdRate c.foreignPerThirdRate =
      c.homePerThirdRate / c.foreignPerThirdRate) ∧
    (0 < c.foreignPerThirdRate →
      (c.nominalRate =
          crossRateOf c.homePerThirdRate
            c.foreignPerThirdRate ↔
        c.nominalRate * c.foreignPerThirdRate =
          c.homePerThirdRate)) ∧
    (∀ (rate : ℝ),
      rate - crossRateOf c.homePerThirdRate
          c.foreignPerThirdRate = 0 ↔
        rate = crossRateOf c.homePerThirdRate
          c.foreignPerThirdRate) ∧
    (∀ (homePerThird : ℝ), crossRateOf homePerThird 1 =
      homePerThird) ∧
    (0 < c.foreignPerThirdRate →
      crossRateOf c.homePerThirdRate c.foreignPerThirdRate *
          c.foreignPerThirdRate = c.homePerThirdRate) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro hdenominator
    unfold crossRateOf
    rw [eq_div_iff (ne_of_gt hdenominator)]
  · intro rate
    constructor <;> intro h <;> linarith
  · intro homePerThird
    unfold crossRateOf
    rw [div_one]
  · intro hdenominator
    unfold crossRateOf
    field_simp

#print axioms ExchangeRateAndCurrencyEquilibrium.cross_rate_consistency

/-- **Reserve adequacy.** Reserve cover of imports is reserve over import
payments; cover of at least the stated multiple holds exactly when the
reserve reaches that multiple of imports at positive imports; a larger
reserve raises cover, and cover times imports returns the reserve. -/
theorem reserve_adequacy (c : CurrencySystem) :
    (0 < c.importPaymentsForeign →
      (c.statedCoverMultiple ≤
          c.reserveForeign / c.importPaymentsForeign ↔
        c.statedCoverMultiple * c.importPaymentsForeign ≤
          c.reserveForeign)) ∧
    (∀ (reserve₁ : ℝ), ∀ (reserve₂ : ℝ),
      reserve₁ ≤ reserve₂ → 0 < c.importPaymentsForeign →
      reserve₁ / c.importPaymentsForeign ≤
        reserve₂ / c.importPaymentsForeign) ∧
    (0 < c.importPaymentsForeign →
      (c.reserveForeign / c.importPaymentsForeign) *
          c.importPaymentsForeign = c.reserveForeign) ∧
    (c.reserveForeign = c.importPaymentsForeign →
      c.importPaymentsForeign ≠ 0 →
      c.reserveForeign / c.importPaymentsForeign = 1) ∧
    (0 ≤ c.reserveForeign → 0 < c.importPaymentsForeign →
      0 ≤ c.reserveForeign / c.importPaymentsForeign) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro himports
    rw [le_div_iff₀ himports]
  · intro reserve₁ reserve₂ hreserve himports
    exact div_le_div_of_nonneg_right hreserve himports.le
  · intro himports
    field_simp
  · intro hequal hne
    rw [hequal]
    exact div_self hne
  · intro hreserve himports
    exact div_nonneg hreserve himports.le

#print axioms ExchangeRateAndCurrencyEquilibrium.reserve_adequacy

/-- **Scale neutrality of the currency layer.** Scaling both price levels by the
same positive factor leaves parity unchanged; scaling the nominal rate and
the home price level by the same factor leaves the real rate unchanged;
scaling the rate alone scales the real rate by that factor. -/
theorem scale_neutrality_currency (c : CurrencySystem) :
    (∀ (factor : ℝ), factor ≠ 0 →
      parityRateOf (factor * c.homePriceLevel)
          (factor * c.foreignPriceLevel) =
        parityRateOf c.homePriceLevel
          c.foreignPriceLevel) ∧
    (∀ (factor : ℝ), factor ≠ 0 →
      realRateOf (factor * c.nominalRate)
          c.foreignPriceLevel (factor * c.homePriceLevel) =
        realRateOf c.nominalRate c.foreignPriceLevel
          c.homePriceLevel) ∧
    (∀ (factor : ℝ),
      realRateOf (factor * c.nominalRate)
          c.foreignPriceLevel c.homePriceLevel =
        factor * realRateOf c.nominalRate
          c.foreignPriceLevel c.homePriceLevel) ∧
    (∀ (factor : ℝ),
      convertedValueOf (factor * c.nominalRate)
          c.exportReceiptsForeign =
        factor * convertedValueOf c.nominalRate
          c.exportReceiptsForeign) ∧
    (parityRateOf c.homePriceLevel c.homePriceLevel = 1 ∨
      c.homePriceLevel = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro factor hfactor
    unfold parityRateOf
    rw [mul_div_mul_left _ _ hfactor]
  · intro factor hfactor
    unfold realRateOf
    field_simp
    ring
  · intro factor
    unfold realRateOf
    ring
  · intro factor
    unfold convertedValueOf
    ring
  · by_cases hprice : c.homePriceLevel = 0
    · exact Or.inr hprice
    · refine Or.inl ?_
      unfold parityRateOf
      exact div_self hprice

#print axioms ExchangeRateAndCurrencyEquilibrium.scale_neutrality_currency


/-- **Headline: exchange rate and currency equilibrium.** Parity is a unit real
rate; zero excess demand is demand equal to supply; net conversion is
positive below a unit fee share; the balance sign is preserved across
currencies; intervention within reserve plus balance leaves the next reserve
non-negative; a market rate at an in-band peg lies in the band. -/
theorem exchange_rate_and_currency_equilibrium
    (c : CurrencySystem) :
    (0 < c.homePriceLevel → 0 < c.foreignPriceLevel →
      c.nominalRate = parityRateOf c.homePriceLevel
          c.foreignPriceLevel →
      realRateOf c.nominalRate c.foreignPriceLevel
        c.homePriceLevel = 1) ∧
    (excessDemandOf c.homeMoneyDemand c.homeMoneySupply = 0 →
      c.homeMoneyDemand = c.homeMoneySupply) ∧
    (0 < convertedValueOf c.nominalRate
          c.exportReceiptsForeign →
      c.conversionFeeRate < 1 →
      0 < netConvertedOf c.conversionFeeRate
        (convertedValueOf c.nominalRate
          c.exportReceiptsForeign)) ∧
    (0 < c.nominalRate → 0 < balanceForeign c →
      0 < convertedValueOf c.nominalRate
        (balanceForeign c)) ∧
    (c.interventionSalesForeign ≤
        c.reserveForeign + balanceForeign c →
      0 ≤ nextReserveForeign c) ∧
    (c.bandLower ≤ c.pegRate → c.pegRate ≤ c.bandUpper →
      c.nominalRate = c.pegRate →
      c.bandLower ≤ c.nominalRate ∧
        c.nominalRate ≤ c.bandUpper) ∧
    (0 < c.foreignPerThirdRate →
      c.nominalRate * c.foreignPerThirdRate =
          c.homePerThirdRate →
      c.nominalRate = crossRateOf c.homePerThirdRate
        c.foreignPerThirdRate) := by
  have hparity := ppp_and_real_rate c
  have hdemand := currency_demand_and_supply c
  have hconversion := conversion_and_fees c
  have hbalance := trade_and_income_balance c
  have hreserve := reserve_and_intervention c
  have hband := peg_and_band c
  have hcross := cross_rate_consistency c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hhome hforeign hrate
    exact (hparity.1 hhome hforeign).2 hrate
  · intro hexcess
    exact hdemand.2.1.1 hexcess
  · intro hconverted hfee
    exact (hconversion.2.2.1 hconverted).2 hfee
  · intro hrate hsurplus
    exact (hbalance.2.2.1 hrate).2 hsurplus
  · intro hle
    exact hreserve.2.2.2.1 hle
  · intro hlower hupper hmarket
    exact hband.2.2.1 hlower hupper hmarket
  · intro hdenominator hproduct
    exact (hcross.2.1 hdenominator).2 hproduct

#print axioms ExchangeRateAndCurrencyEquilibrium.exchange_rate_and_currency_equilibrium

/-- **NEGATIVE: peg defended beyond reserves.** Reserve `40`, balance `-10`,
intervention sales `50`: next reserve is `-20`, and the sales exceed reserve
plus balance by `20`. -/
theorem peg_beyond_reserve_NEGATIVE :
    ((40 : ℝ) + (-10) - 50 = -20) ∧
    ((40 : ℝ) + (-10) - 50 < 0) ∧
    ((50 : ℝ) - (40 + (-10)) = 20) ∧
    (∀ (reserve : ℝ), ∀ (balance : ℝ), ∀ (sales : ℝ),
      reserve + balance < sales →
      reserve + balance - sales < 0) ∧
    (convertedValueOf 3 50 = 150) ∧
    ((40 : ℝ) + (-10) = 30 ∧ (30 : ℝ) < 50) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_,
    by norm_num [convertedValueOf], by norm_num⟩
  intro reserve balance sales hsales
  linarith

#print axioms ExchangeRateAndCurrencyEquilibrium.peg_beyond_reserve_NEGATIVE

/-- **NEGATIVE: parity deviation is not a balance.** Price levels `120` and `40`
give parity `3`; rate `4` gives real rate `4 / 3` and deviation `1`, while
receipts `50` against payments `40` still leave a foreign balance of `10`. -/
theorem parity_deviation_NEGATIVE :
    (parityRateOf 120 40 = 3) ∧
    (realRateOf 4 40 120 = 4 / 3) ∧
    ((4 : ℝ) - parityRateOf 120 40 = 1) ∧
    ((50 : ℝ) - 40 = 10) ∧
    (realRateOf 3 40 120 = 1) ∧
    (convertedValueOf 4 10 = 40 ∧
      convertedValueOf 3 10 = 30) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [parityRateOf, realRateOf, convertedValueOf]

#print axioms ExchangeRateAndCurrencyEquilibrium.parity_deviation_NEGATIVE

/-- **NEGATIVE: depreciation and conversion timing.** Import payments `40` cost
`120` home at rate `3` and `200` at rate `5`; export receipts `50` converted
at rate `3` give `150`, a home shortfall of `50` against the later import
bill, although the foreign balance is a surplus of `10`. -/
theorem depreciation_deficit_NEGATIVE :
    (convertedValueOf 3 40 = 120) ∧
    (convertedValueOf 5 40 = 200) ∧
    (convertedValueOf 3 50 = 150) ∧
    (convertedValueOf 3 50 - convertedValueOf 5 40 = -50) ∧
    ((50 : ℝ) - 40 = 10) ∧
    (convertedValueOf 5 40 - convertedValueOf 3 40 = 80) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [convertedValueOf]

#print axioms ExchangeRateAndCurrencyEquilibrium.depreciation_deficit_NEGATIVE

/-- **NEGATIVE: band breach.** A band from `14 / 5` to `16 / 5` with peg `3`
does not contain market rate `7 / 2`; the breach above the upper bound is `3
/ 10`, the deviation from the peg is `1 / 2`, and the width is `2 / 5`. -/
theorem band_breach_NEGATIVE :
    ((14 : ℝ) / 5 ≤ 3 ∧ (3 : ℝ) ≤ 16 / 5) ∧
    (¬ (7 : ℝ) / 2 ≤ 16 / 5) ∧
    ((7 : ℝ) / 2 - 16 / 5 = 3 / 10) ∧
    ((7 : ℝ) / 2 - 3 = 1 / 2) ∧
    ((16 : ℝ) / 5 - 14 / 5 = 2 / 5) ∧
    ((3 : ℝ) / 10 < 2 / 5 ∧ (2 : ℝ) / 5 < 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

#print axioms ExchangeRateAndCurrencyEquilibrium.band_breach_NEGATIVE

/-- **Cited landed legs.** Stage 814: imported-hardware surplus falls with
obsolescence and price, least foreign share, home-retained surplus, net
foreign-exchange condition. Money's price return and real wealth identity.
Reserve cover exactly at capacity reaching the largest claim. -/
theorem cited_currency_legs :
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (δ' : ℝ),
      ∀ (c : ℝ), ∀ (c' : ℝ),
      0 ≤ c → 0 ≤ δ' → δ ≤ δ' → c ≤ c' →
      ImportedCapital.m p o δ' c' ≤
        ImportedCapital.m p o δ c) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ),
      ∀ (T : ℝ),
      0 < ImportedCapital.m p o δ c →
      c / T / ImportedCapital.m p o δ c *
            ImportedCapital.m p o δ c = c / T ∧
        (c / T / ImportedCapital.m p o δ c ≤ 1 ↔
          c / T ≤ ImportedCapital.m p o δ c)) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ),
      ∀ (T : ℝ),
      0 < ImportedCapital.m p o δ c →
      (1 - c / T / ImportedCapital.m p o δ c) *
          ImportedCapital.m p o δ c =
        ImportedCapital.m p o δ c - c / T) ∧
    (∀ (p : ℝ), ∀ (o : ℝ), ∀ (δ : ℝ), ∀ (c : ℝ),
      ∀ (T : ℝ), ∀ (f : ℝ),
      0 < ImportedCapital.m p o δ c - c / T - f ↔
        f < p - o - δ * c - c / T) ∧
    (∀ (M0 : ℝ), ∀ (N0 : ℝ), ∀ (G : ℝ), ∀ (μ : ℝ),
      ∀ (m : ℝ),
      0 < M0 → 0 < N0 → 0 < G → -1 < μ → 0 < m →
      ∀ (t : ℕ),
        EndogenousMoney.price M0 N0 G μ m t /
            EndogenousMoney.price M0 N0 G μ m (t + 1) =
          EndogenousMoney.ret G μ) ∧
    (∀ (G : ℝ), ∀ (μ : ℝ), ∀ (y : ℝ), ∀ (m : ℝ),
      -1 < μ →
      y + EndogenousMoney.tr G μ m +
          EndogenousMoney.ret G μ * m = y + G * m) ∧
    (∀ (Lmax : ℝ), ∀ (C : ℝ), ∀ (T : ℝ),
      0 ≤ T → 0 ≤ Lmax →
      (ReserveChoice.covers Lmax C T ↔ Lmax ≤ C)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p o δ δ' c c' hc hδ h1 h2
    exact ImportedCapital.surplus_anti (p := p) (o := o)
      (δ := δ) (δ' := δ') (c := c) (c' := c') hc hδ h1 h2
  · intro p o δ c T hm
    exact ImportedCapital.share_star (p := p) (o := o)
      (δ := δ) (c := c) (T := T) hm
  · intro p o δ c T hm
    exact ImportedCapital.home_retained (p := p) (o := o)
      (δ := δ) (c := c) (T := T) hm
  · intro p o δ c T f
    exact ImportedCapital.nfx_pos_iff p o δ c T f
  · intro M0 N0 G μ m hM hN hG hμ hm t
    exact EndogenousMoney.price_return (M0 := M0)
      (N0 := N0) (G := G) (μ := μ) (m := m) hM hN hG hμ hm t
  · intro G μ y m hμ
    exact EndogenousMoney.cons_id (G := G) (μ := μ)
      (y := y) (m := m) hμ
  · intro Lmax C T hT hL
    exact ReserveChoice.covers_iff (Lmax := Lmax)
      (C := C) (T := T) hT hL

#print axioms ExchangeRateAndCurrencyEquilibrium.cited_currency_legs

/-- **Concrete witness.** Parity `3` at price levels `120` and `40`, nominal and
real rates `3` and `1`; home excess demand `0`, foreign `20`; balance `22`
foreign, `66` home; next reserve `107`; band width `2 / 5`; converted export
receipts `150`, fee `3 / 2`, net `297 / 2`; cross rate `3`; reserve cover `9
/ 4`. -/
theorem witness_concrete :
    (parityRateOf witnessSystem.homePriceLevel
      witnessSystem.foreignPriceLevel = 3) ∧
    (realRateOf witnessSystem.nominalRate
      witnessSystem.foreignPriceLevel
      witnessSystem.homePriceLevel = 1) ∧
    (excessDemandOf witnessSystem.homeMoneyDemand
      witnessSystem.homeMoneySupply = 0) ∧
    (excessDemandOf witnessSystem.foreignMoneyDemand
      witnessSystem.foreignMoneySupply = 20) ∧
    (balanceForeign witnessSystem = 22) ∧
    (convertedValueOf witnessSystem.nominalRate
      (balanceForeign witnessSystem) = 66) ∧
    (nextReserveForeign witnessSystem = 107) ∧
    (witnessSystem.bandUpper - witnessSystem.bandLower =
      2 / 5) ∧
    (witnessSystem.bandLower ≤ witnessSystem.nominalRate ∧
      witnessSystem.nominalRate ≤ witnessSystem.bandUpper) ∧
    (convertedValueOf witnessSystem.nominalRate
      witnessSystem.exportReceiptsForeign = 150) ∧
    (witnessSystem.conversionFeeRate *
        convertedValueOf witnessSystem.nominalRate
          witnessSystem.exportReceiptsForeign = 3 / 2) ∧
    (netConvertedOf witnessSystem.conversionFeeRate
        (convertedValueOf witnessSystem.nominalRate
          witnessSystem.exportReceiptsForeign) = 297 / 2) ∧
    (crossRateOf witnessSystem.homePerThirdRate
      witnessSystem.foreignPerThirdRate = 3) ∧
    (witnessSystem.reserveForeign /
      witnessSystem.importPaymentsForeign = 9 / 4) ∧
    (convertedValueOf witnessSystem.nominalRate
      witnessSystem.importPaymentsForeign = 120) ∧
    (foreignValueOf witnessSystem.nominalRate
      witnessSystem.homePriceLevel = 40) ∧
    (witnessSystem.nominalRate = witnessSystem.pegRate) ∧
    (witnessSystem.statedCoverMultiple ≤
      witnessSystem.reserveForeign /
        witnessSystem.importPaymentsForeign) ∧
    (witnessSystem.exportReceiptsForeign -
      witnessSystem.importPaymentsForeign = 10) ∧
    (witnessSystem.incomeReceiptsForeign -
      witnessSystem.incomePaymentsForeign = 12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [parityRateOf, realRateOf, excessDemandOf,
      balanceForeign, convertedValueOf, nextReserveForeign,
      netConvertedOf, crossRateOf, foreignValueOf,
      witnessSystem]

#print axioms ExchangeRateAndCurrencyEquilibrium.witness_concrete

end

end ExchangeRateAndCurrencyEquilibrium
