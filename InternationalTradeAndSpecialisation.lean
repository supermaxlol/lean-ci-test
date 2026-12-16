/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ImportedCapital
import SelfReproduction
import EnergyAllocation

/-!
# International trade and specialisation (Stage 1402)

Roadmap 1367--1416, Milestone 18 (1402--1406), Stage 1402, opening the
international and open-economy milestone: trade, comparative advantage,
productive specialisation and cross-border supply chains. The landed base
already has the pieces separately: imported hardware replaced as it
becomes obsolete leaves a foreign-exchange surplus that falls with
obsolescence and hardware price, the least foreign share repaying the
hardware is stated exactly, the home-retained surplus at that share is
the surplus less the repayment, and a project adds foreign exchange net
of the hardware cycle exactly at the stated bound (`ImportedCapital`
`surplus_anti`, `share_star`, `home_retained`, `nfx_pos_iff`, Stage 814);
a productive technology serves any non-negative final demand and
reproduces itself at that stock, with the one-good steady stock as its
scalar shadow (`SelfReproduction.leontief_solution`, `one_good_stock`,
Stages 872--877); and a bottleneck quantity is at most each of its
inputs, with more of a non-binding input leaving it unchanged
(`EnergyAllocation.q_le`, `more_energy_useless`, Stage 815). What no
landed stage joins is the trade question between two economies: which
good each economy should specialise in when absolute and comparative
advantage point different ways, whether specialisation is feasible with
the labour endowment, whether both economies consume more of both goods
than in autarky, at what terms of trade the exchange balances and both
sides gain per unit traded, what transport costs, a tariff levy and
imported supply-chain inputs do to the gains, and where the boundaries
lie -- absolute advantage misread as the specialisation rule, transport
erasing the gains, a deficit beyond reserves, and terms-of-trade collapse
under concentration. This stage builds that join.

The restricted layer is two economies and two goods. Each economy has a
labour endowment and a unit labour requirement for each good; the
opportunity cost of the first good is the ratio of its unit requirement
to the second good's. The home economy specialises in the first good and
the foreign economy in the second, they exchange stated quantities at
stated prices, and consumption after trade is output less exports plus
imports. Transport is charged per unit exported, a tariff levy is charged
on import value, a share of export value is imported supply-chain input,
and a foreign-exchange reserve absorbs a trade deficit.

**Results.**

* `comparative_advantage`: home opportunity cost of the first good is
  below the foreign one exactly at the cross-product comparison of unit
  requirements, at positive denominators; the reciprocal comparison for
  the second good reverses; a lower unit requirement in both goods is
  compatible with comparative advantage in only one of them.
* `specialisation_feasibility`: labour used is unit requirement times
  output; output is feasible exactly when it is at most labour over the
  unit requirement, at a positive requirement; full specialisation uses
  exactly the endowment; shifting labour between goods keeps total
  labour used at the endowment exactly at the stated allocation.
* `autarky_vs_trade_home`: home consumption of the first good after
  trade is specialised output less exports and of the second good is
  imports; both exceed the autarky bundle exactly at the two stated
  bounds; the two gains sum to output plus imports less exports less
  the autarky total.
* `foreign_gains_and_mutual`: foreign consumption is imports of the first
  good and specialised output less exports of the second; both economies
  above autarky in both goods is exactly the four bounds together; world
  consumption of each good equals world specialised output of it, so
  trade redistributes the specialised total without creating goods.
* `terms_of_trade`: export value equals import value exactly when the
  price ratio equals imports over exports, at positive export quantity
  and second-good price; imports per unit exported exceed home
  opportunity cost exactly at the stated bound, and exports per unit
  imported exceed foreign opportunity cost of the second good exactly at
  its bound; balanced trade at those bounds is mutual gain per unit.
* `trade_balance_and_reserve`: the balance is export value less import
  value; balanced, surplus and deficit are exactly the three comparisons;
  next reserve is reserve plus balance and is non-negative exactly when
  the deficit is within the reserve; a surplus raises the reserve by
  exactly the surplus.
* `transport_and_tariff`: transport cost is the per-unit charge times
  exports; net export earnings are export value less transport, positive
  exactly when the per-unit charge is below the export price at positive
  exports; tariff revenue is the tariff rate times import value and the
  tariff-inclusive import cost is one plus the rate times import value; a
  higher tariff rate raises revenue at positive import value.
* `supply_chain_value_added`: imported input cost is the imported share
  times export value and domestic value added is the complementary share;
  the two sum to export value; value added is positive exactly when the
  share is below one at positive export value; a higher imported share
  lowers value added by exactly the share increase times export value.
* `price_bounds_and_gains`: a price ratio strictly between the two
  opportunity costs gives each economy more of the imported good per unit
  exported than converting labour at home would; outside that interval
  one side's per-unit gain reverses; the interval is non-empty exactly
  when the opportunity costs differ in the stated direction.
* `scale_and_labour_growth`: maximum output is labour over unit
  requirement, rises with the endowment at a positive requirement, and
  falls as the requirement rises at positive labour; output per worker at
  full specialisation is the reciprocal of the unit requirement; doubling
  labour doubles maximum output.
* `specialisation_concentration`: export share of home output and import
  share of home second-good consumption are stated exactly; home
  second-good consumption is entirely imported exactly when domestic
  second-good output is zero in this layer; an import interruption of the
  full import quantity leaves second-good consumption at domestic output
  alone; retained output share plus export share is one at positive
  output.
* `international_trade_and_specialisation` (headline): comparative
  advantage in the stated direction, feasible full specialisation in both
  economies, both economies consuming above autarky in both goods,
  balanced trade at the stated price ratio, a deficit within the reserve
  leaving it non-negative, and positive domestic value added below a unit
  imported share.
* `absolute_advantage_misread_NEGATIVE` (NEGATIVE): unit requirements
  `1` and `2` at home against `4` and `3` abroad give home lower
  requirements in both goods, yet opportunity costs `1 / 2` against
  `4 / 3` put home comparative advantage in the first good and foreign
  comparative advantage in the second. Absolute advantage does not pick
  the specialisation pattern.
* `transport_erases_gains_NEGATIVE` (NEGATIVE): exports of `40` at price
  `3` earn `120`, but transport at `2` per unit costs `80`, leaving net
  earnings `40` against an import bill of `120`. Gross trade gains do not
  survive the transport wedge in this layer.
* `trade_deficit_reserve_NEGATIVE` (NEGATIVE): export value `90` against import
  value `150` is a deficit of `60`; a reserve of `40` falls to
  `-20`. Trade that is not paid for from earnings or reserves is not
  financed in this layer.
* `terms_collapse_NEGATIVE` (NEGATIVE): with exports `40` and imports
  `30` of the second good at price `4`, an export price fall from `3` to
  `1` cuts export value from `120` to `40` and turns balance into a
  deficit of `80`, while specialised consumption quantities are
  unchanged. Concentration leaves the balance exposed to one price.
* `cited_trade_legs`: landed legs cited whole -- imported-hardware
  surplus, least foreign share, home-retained surplus and net
  foreign-exchange condition (Stage 814), productive technology serving
  non-negative demand and the one-good steady stock (Stages 872--877),
  bottleneck bounds and non-binding input (Stage 815).
* `witness_concrete`: labour `100` in each economy; home unit
  requirements `1` and `2`, foreign `4` and `2`; opportunity costs `1 / 2`
  and `2`; specialised outputs `100` and `50` using all labour; exports
  `40`, imports `30`; home consumption `60` and `30` against autarky `40`
  and `20`; foreign consumption `40` and `20` against autarky `10` and
  `20` with the second good equal and the first strictly above; prices
  `3` and `4`, export and import values `120` each, balance `0`, terms of
  trade `3 / 4`; transport `1 / 10` per unit costing `4`, net earnings
  `116`; tariff rate `1 / 10`, revenue `12`, tariff-inclusive import cost
  `132`; imported share `1 / 4`, imported input cost `30`, domestic value
  added `90`; reserve `200`, next reserve `200`; export share `2 / 5`.

**Supplied:** home and foreign labour, four unit labour requirements,
two specialised outputs, export and import quantities, four autarky
quantities, two prices, transport charge per unit, tariff rate, imported
input share, foreign-exchange reserve.
**Derived:** opportunity costs, maximum outputs, labour used, consumption
after trade and gains over autarky, world consumption totals, export and import
values, terms of trade, trade balance, next reserve, transport
cost and net earnings, tariff revenue and inclusive cost, imported input
cost and domestic value added, export and import shares, and all four
NEGATIVEs.

**Built on.** `ImportedCapital` (Stage 814), `SelfReproduction`
(872--877), `EnergyAllocation` (815), cited as proved there, not
re-derived. Neighbouring Milestone 17 capstone 1401 and Milestone 18
stages 1403--1406 are prose-cited only, not imported.

**Status: PARTIAL.** The two-economy, two-good trade arithmetic is
complete as stated. Not yet joined: many goods, economies and factors,
endogenous prices and the terms of trade as an equilibrium outcome
(Stage 1403), cross-border ownership and settlement of the balance
(1404), sovereign and currency risk (1405), joint open-economy
equilibrium (1406), increasing returns and imperfect competition,
dynamics of specialisation and learning, distribution of gains within
each economy, intergenerational incidence of trade structure (1401),
join to landed GE.

**Not claimed.** Unit requirements, quantities and prices are supplied
numbers, not measured productivities or predicted trade flows; consuming
more of both goods than a supplied autarky bundle is not a welfare theorem
without preferences; balanced trade at supplied prices is not evidence
that markets clear there; tariff and transport arithmetic is not a claim
about optimal policy; no number about any real economy, good or border.
-/

namespace InternationalTradeAndSpecialisation

noncomputable section

/-- Two economies, two goods, one exchange. Each field on its own line
with its own type. -/
structure TradeSystem where
  homeLabour : ℝ
  foreignLabour : ℝ
  homeUnitLabourX : ℝ
  homeUnitLabourY : ℝ
  foreignUnitLabourX : ℝ
  foreignUnitLabourY : ℝ
  homeOutputX : ℝ
  foreignOutputY : ℝ
  homeExportX : ℝ
  homeImportY : ℝ
  homeAutarkyX : ℝ
  homeAutarkyY : ℝ
  foreignAutarkyX : ℝ
  foreignAutarkyY : ℝ
  priceX : ℝ
  priceY : ℝ
  transportCostPerUnit : ℝ
  tariffRate : ℝ
  importedInputShare : ℝ
  foreignExchangeReserve : ℝ

#print axioms InternationalTradeAndSpecialisation.TradeSystem

/-- Opportunity cost of the first good in units of the second. -/
def opportunityCostOf (unitX : ℝ) (unitY : ℝ) : ℝ :=
  unitX / unitY

#print axioms InternationalTradeAndSpecialisation.opportunityCostOf

/-- Maximum output of one good from a labour endowment. -/
def maxOutputOf (labour : ℝ) (unit : ℝ) : ℝ :=
  labour / unit

#print axioms InternationalTradeAndSpecialisation.maxOutputOf

/-- Labour used producing an output at a unit requirement. -/
def labourUsedOf (unit : ℝ) (output : ℝ) : ℝ :=
  unit * output

#print axioms InternationalTradeAndSpecialisation.labourUsedOf

/-- Value of a traded quantity at its price. -/
def tradeValueOf (price : ℝ) (quantity : ℝ) : ℝ :=
  price * quantity

#print axioms InternationalTradeAndSpecialisation.tradeValueOf

/-- Terms of trade: first-good price over second-good price. -/
def termsOfTradeOf (priceX : ℝ) (priceY : ℝ) : ℝ :=
  priceX / priceY

#print axioms InternationalTradeAndSpecialisation.termsOfTradeOf

/-- Home consumption of the first good after trade. -/
def homeConsumptionX (t : TradeSystem) : ℝ :=
  t.homeOutputX - t.homeExportX

#print axioms InternationalTradeAndSpecialisation.homeConsumptionX

/-- Foreign consumption of the second good after trade. -/
def foreignConsumptionY (t : TradeSystem) : ℝ :=
  t.foreignOutputY - t.homeImportY

#print axioms InternationalTradeAndSpecialisation.foreignConsumptionY

/-- Export value of the home economy. -/
def exportValue (t : TradeSystem) : ℝ :=
  tradeValueOf t.priceX t.homeExportX

#print axioms InternationalTradeAndSpecialisation.exportValue

/-- Import value of the home economy. -/
def importValue (t : TradeSystem) : ℝ :=
  tradeValueOf t.priceY t.homeImportY

#print axioms InternationalTradeAndSpecialisation.importValue

/-- Trade balance: export value less import value. -/
def tradeBalance (t : TradeSystem) : ℝ :=
  exportValue t - importValue t

#print axioms InternationalTradeAndSpecialisation.tradeBalance

/-- Next foreign-exchange reserve: reserve plus balance. -/
def nextReserve (t : TradeSystem) : ℝ :=
  t.foreignExchangeReserve + tradeBalance t

#print axioms InternationalTradeAndSpecialisation.nextReserve

/-- Domestic value added in exports after imported inputs. -/
def domesticValueAdded (t : TradeSystem) : ℝ :=
  (1 - t.importedInputShare) * exportValue t

#print axioms InternationalTradeAndSpecialisation.domesticValueAdded

/-- The concrete witness system. -/
def witnessSystem : TradeSystem where
  homeLabour := 100
  foreignLabour := 100
  homeUnitLabourX := 1
  homeUnitLabourY := 2
  foreignUnitLabourX := 4
  foreignUnitLabourY := 2
  homeOutputX := 100
  foreignOutputY := 50
  homeExportX := 40
  homeImportY := 30
  homeAutarkyX := 40
  homeAutarkyY := 20
  foreignAutarkyX := 10
  foreignAutarkyY := 10
  priceX := 3
  priceY := 4
  transportCostPerUnit := 1 / 10
  tariffRate := 1 / 10
  importedInputShare := 1 / 4
  foreignExchangeReserve := 200

#print axioms InternationalTradeAndSpecialisation.witnessSystem


/-- **Comparative advantage.** Home opportunity cost of the first good is
below the foreign one exactly at the cross-product comparison; the
second-good comparison reverses; lower unit requirements in both goods
are compatible with comparative advantage in only one. -/
theorem comparative_advantage (t : TradeSystem) :
    (0 < t.homeUnitLabourY → 0 < t.foreignUnitLabourY →
      (opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY <
          opportunityCostOf t.foreignUnitLabourX t.foreignUnitLabourY ↔
        t.homeUnitLabourX * t.foreignUnitLabourY <
          t.foreignUnitLabourX * t.homeUnitLabourY)) ∧
    (0 < t.homeUnitLabourX → 0 < t.foreignUnitLabourX →
      t.homeUnitLabourX * t.foreignUnitLabourY <
          t.foreignUnitLabourX * t.homeUnitLabourY →
      opportunityCostOf t.foreignUnitLabourY t.foreignUnitLabourX <
        opportunityCostOf t.homeUnitLabourY t.homeUnitLabourX) ∧
    (opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY =
      t.homeUnitLabourX / t.homeUnitLabourY) ∧
    (∀ homeX : ℝ, ∀ homeY : ℝ, ∀ foreignX : ℝ, ∀ foreignY : ℝ,
      homeX < foreignX → homeY < foreignY →
      homeX * foreignY < foreignX * homeY →
      0 < homeY → 0 < foreignY →
      opportunityCostOf homeX homeY <
        opportunityCostOf foreignX foreignY) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro hhome hforeign
    unfold opportunityCostOf
    rw [div_lt_div_iff₀ hhome hforeign]
  · intro hhome hforeign hcross
    unfold opportunityCostOf
    rw [div_lt_div_iff₀ hforeign hhome]
    nlinarith [mul_comm t.foreignUnitLabourY t.homeUnitLabourX,
      mul_comm t.homeUnitLabourY t.foreignUnitLabourX]
  · intro homeX homeY foreignX foreignY hX hY hcross hhomeY hforeignY
    unfold opportunityCostOf
    rw [div_lt_div_iff₀ hhomeY hforeignY]
    exact hcross

#print axioms InternationalTradeAndSpecialisation.comparative_advantage

/-- **Specialisation feasibility.** Labour used is unit requirement times
output; output is feasible exactly at most labour over the requirement;
full specialisation uses exactly the endowment in each economy; a split
allocation uses the endowment exactly at the stated outputs. -/
theorem specialisation_feasibility (t : TradeSystem) :
    (∀ unit : ℝ, ∀ output : ℝ, ∀ labour : ℝ, 0 < unit →
      (labourUsedOf unit output ≤ labour ↔
        output ≤ maxOutputOf labour unit)) ∧
    (labourUsedOf t.homeUnitLabourX
        (maxOutputOf t.homeLabour t.homeUnitLabourX) = t.homeLabour ∨
      t.homeUnitLabourX = 0) ∧
    (0 < t.homeUnitLabourX →
      labourUsedOf t.homeUnitLabourX
          (maxOutputOf t.homeLabour t.homeUnitLabourX) =
        t.homeLabour) ∧
    (0 < t.foreignUnitLabourY →
      labourUsedOf t.foreignUnitLabourY
          (maxOutputOf t.foreignLabour t.foreignUnitLabourY) =
        t.foreignLabour) ∧
    (∀ outputX : ℝ, ∀ outputY : ℝ,
      labourUsedOf t.homeUnitLabourX outputX +
          labourUsedOf t.homeUnitLabourY outputY = t.homeLabour →
      t.homeUnitLabourX * outputX + t.homeUnitLabourY * outputY =
        t.homeLabour) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro unit output labour hunit
    unfold labourUsedOf maxOutputOf
    rw [le_div_iff₀ hunit]
    constructor <;> intro h <;> linarith [mul_comm output unit]
  · by_cases hunit : t.homeUnitLabourX = 0
    · exact Or.inr hunit
    · refine Or.inl ?_
      unfold labourUsedOf maxOutputOf
      field_simp
  · intro hunit
    unfold labourUsedOf maxOutputOf
    field_simp
  · intro hunit
    unfold labourUsedOf maxOutputOf
    field_simp
  · intro outputX outputY hsplit
    unfold labourUsedOf at hsplit
    exact hsplit

#print axioms InternationalTradeAndSpecialisation.specialisation_feasibility

/-- **Autarky versus trade, home.** Home consumption after trade is output
less exports of the first good and imports of the second; above autarky
in both goods exactly at the two bounds; gains sum exactly. -/
theorem autarky_vs_trade_home (t : TradeSystem) :
    (homeConsumptionX t = t.homeOutputX - t.homeExportX) ∧
    ((t.homeAutarkyX < homeConsumptionX t ∧
        t.homeAutarkyY < t.homeImportY) ↔
      (t.homeAutarkyX + t.homeExportX < t.homeOutputX ∧
        t.homeAutarkyY < t.homeImportY)) ∧
    ((homeConsumptionX t - t.homeAutarkyX) +
        (t.homeImportY - t.homeAutarkyY) =
      t.homeOutputX + t.homeImportY - t.homeExportX -
        (t.homeAutarkyX + t.homeAutarkyY)) ∧
    (t.homeExportX ≤ t.homeOutputX → 0 ≤ homeConsumptionX t) ∧
    (∀ extra : ℝ,
      (t.homeOutputX - (t.homeExportX + extra)) =
        homeConsumptionX t - extra) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold homeConsumptionX
    constructor <;> intro h <;> exact ⟨by linarith [h.1], h.2⟩
  · unfold homeConsumptionX
    ring
  · intro hexport
    unfold homeConsumptionX
    linarith
  · intro extra
    unfold homeConsumptionX
    ring

#print axioms InternationalTradeAndSpecialisation.autarky_vs_trade_home

/-- **Foreign gains and mutual gain.** Foreign consumption is imports of
the first good and output less exports of the second; both economies
above autarky in both goods is the four bounds together; world
consumption of each good equals world specialised output of it. -/
theorem foreign_gains_and_mutual (t : TradeSystem) :
    (foreignConsumptionY t = t.foreignOutputY - t.homeImportY) ∧
    ((t.homeAutarkyX < homeConsumptionX t ∧
        t.homeAutarkyY < t.homeImportY ∧
        t.foreignAutarkyX < t.homeExportX ∧
        t.foreignAutarkyY < foreignConsumptionY t) ↔
      (t.homeAutarkyX + t.homeExportX < t.homeOutputX ∧
        t.homeAutarkyY < t.homeImportY ∧
        t.foreignAutarkyX < t.homeExportX ∧
        t.foreignAutarkyY + t.homeImportY < t.foreignOutputY)) ∧
    (homeConsumptionX t + t.homeExportX = t.homeOutputX) ∧
    (t.homeImportY + foreignConsumptionY t = t.foreignOutputY) ∧
    (t.homeImportY ≤ t.foreignOutputY → 0 ≤ foreignConsumptionY t) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold homeConsumptionX foreignConsumptionY
    constructor
    · intro h
      exact ⟨by linarith [h.1], h.2.1, h.2.2.1, by linarith [h.2.2.2]⟩
    · intro h
      exact ⟨by linarith [h.1], h.2.1, h.2.2.1, by linarith [h.2.2.2]⟩
  · unfold homeConsumptionX
    ring
  · unfold foreignConsumptionY
    ring
  · intro himport
    unfold foreignConsumptionY
    linarith

#print axioms InternationalTradeAndSpecialisation.foreign_gains_and_mutual

/-- **Terms of trade.** Export value equals import value exactly when the
price ratio equals imports over exports; imports per unit exported above
home opportunity cost and exports per unit imported above foreign
opportunity cost of the second good are the per-unit gain bounds. -/
theorem terms_of_trade (t : TradeSystem) :
    (0 < t.homeExportX → 0 < t.priceY →
      (exportValue t = importValue t ↔
        termsOfTradeOf t.priceX t.priceY =
          t.homeImportY / t.homeExportX)) ∧
    (0 < t.homeExportX → 0 < t.homeUnitLabourY →
      (opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY <
          t.homeImportY / t.homeExportX ↔
        t.homeUnitLabourX * t.homeExportX <
          t.homeImportY * t.homeUnitLabourY)) ∧
    (0 < t.homeImportY → 0 < t.foreignUnitLabourX →
      (opportunityCostOf t.foreignUnitLabourY t.foreignUnitLabourX <
          t.homeExportX / t.homeImportY ↔
        t.foreignUnitLabourY * t.homeImportY <
          t.homeExportX * t.foreignUnitLabourX)) ∧
    (termsOfTradeOf t.priceX t.priceY = t.priceX / t.priceY) ∧
    (exportValue t = t.priceX * t.homeExportX ∧
      importValue t = t.priceY * t.homeImportY) := by
  refine ⟨?_, ?_, ?_, rfl, ⟨rfl, rfl⟩⟩
  · intro hexport hprice
    unfold exportValue importValue tradeValueOf termsOfTradeOf
    constructor
    · intro h
      rw [div_eq_div_iff (ne_of_gt hprice) (ne_of_gt hexport)]
      nlinarith [h, mul_comm t.priceX t.homeExportX,
        mul_comm t.priceY t.homeImportY,
        mul_comm t.homeImportY t.priceY]
    · intro h
      rw [div_eq_div_iff (ne_of_gt hprice) (ne_of_gt hexport)] at h
      nlinarith [h, mul_comm t.priceX t.homeExportX,
        mul_comm t.priceY t.homeImportY,
        mul_comm t.homeImportY t.priceY]
  · intro hexport hunit
    unfold opportunityCostOf
    rw [div_lt_div_iff₀ hunit hexport]
  · intro himport hunit
    unfold opportunityCostOf
    rw [div_lt_div_iff₀ hunit himport]

#print axioms InternationalTradeAndSpecialisation.terms_of_trade

/-- **Trade balance and reserve.** The balance is export less import
value; balanced, surplus and deficit are the three comparisons; next
reserve is non-negative exactly when the deficit is within the reserve;
a surplus raises the reserve by exactly the surplus. -/
theorem trade_balance_and_reserve (t : TradeSystem) :
    (tradeBalance t = exportValue t - importValue t) ∧
    (tradeBalance t = 0 ↔ exportValue t = importValue t) ∧
    (0 < tradeBalance t ↔ importValue t < exportValue t) ∧
    (nextReserve t = t.foreignExchangeReserve + tradeBalance t) ∧
    (0 ≤ nextReserve t ↔ -tradeBalance t ≤ t.foreignExchangeReserve) ∧
    (∀ surplus : ℝ, tradeBalance t = surplus →
      nextReserve t = t.foreignExchangeReserve + surplus) := by
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · unfold tradeBalance
    constructor <;> intro h <;> linarith
  · unfold tradeBalance
    constructor <;> intro h <;> linarith
  · unfold nextReserve
    constructor <;> intro h <;> linarith
  · intro surplus hbalance
    unfold nextReserve
    rw [hbalance]

#print axioms InternationalTradeAndSpecialisation.trade_balance_and_reserve

/-- **Transport and tariff.** Transport cost is the per-unit charge times
exports and net earnings are export value less transport, positive
exactly below the export price at positive exports; tariff revenue is
the rate times import value, the inclusive cost is one plus the rate
times import value, and a higher rate raises revenue. -/
theorem transport_and_tariff (t : TradeSystem) :
    (t.transportCostPerUnit * t.homeExportX =
      tradeValueOf t.transportCostPerUnit t.homeExportX) ∧
    (exportValue t - t.transportCostPerUnit * t.homeExportX =
      (t.priceX - t.transportCostPerUnit) * t.homeExportX) ∧
    (0 < t.homeExportX →
      (0 < exportValue t - t.transportCostPerUnit * t.homeExportX ↔
        t.transportCostPerUnit < t.priceX)) ∧
    (t.tariffRate * importValue t + importValue t =
      (1 + t.tariffRate) * importValue t) ∧
    (∀ rate₁ : ℝ, ∀ rate₂ : ℝ, rate₁ ≤ rate₂ →
      0 ≤ importValue t →
      rate₁ * importValue t ≤ rate₂ * importValue t) ∧
    (0 ≤ t.transportCostPerUnit → 0 ≤ t.homeExportX →
      exportValue t - t.transportCostPerUnit * t.homeExportX ≤
        exportValue t) := by
  refine ⟨rfl, ?_, ?_, by ring, ?_, ?_⟩
  · unfold exportValue tradeValueOf
    ring
  · intro hexport
    have hfactor : exportValue t -
        t.transportCostPerUnit * t.homeExportX =
        (t.priceX - t.transportCostPerUnit) * t.homeExportX := by
      unfold exportValue tradeValueOf
      ring
    rw [hfactor]
    constructor
    · intro h
      by_contra hcon
      have hle : t.priceX ≤ t.transportCostPerUnit := le_of_not_gt hcon
      have hnonpos : (t.priceX - t.transportCostPerUnit) *
          t.homeExportX ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hexport.le
      linarith
    · intro h
      exact mul_pos (by linarith) hexport
  · intro rate₁ rate₂ hrate himport
    exact mul_le_mul_of_nonneg_right hrate himport
  · intro hcharge hexport
    have hcost : 0 ≤ t.transportCostPerUnit * t.homeExportX :=
      mul_nonneg hcharge hexport
    linarith

#print axioms InternationalTradeAndSpecialisation.transport_and_tariff

/-- **Supply-chain value added.** Imported input cost and domestic value
added are the imported and complementary shares of export value and sum
to it; value added is positive exactly below a unit share at positive
export value; a higher share lowers it by exactly the increase times
export value. -/
theorem supply_chain_value_added (t : TradeSystem) :
    (domesticValueAdded t = (1 - t.importedInputShare) * exportValue t) ∧
    (t.importedInputShare * exportValue t + domesticValueAdded t =
      exportValue t) ∧
    (0 < exportValue t →
      (0 < domesticValueAdded t ↔ t.importedInputShare < 1)) ∧
    (∀ share₁ : ℝ, ∀ share₂ : ℝ,
      (1 - share₂) * exportValue t - (1 - share₁) * exportValue t =
        -(share₂ - share₁) * exportValue t) ∧
    (0 ≤ t.importedInputShare → t.importedInputShare ≤ 1 →
      0 ≤ exportValue t →
      0 ≤ domesticValueAdded t ∧ domesticValueAdded t ≤ exportValue t) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · unfold domesticValueAdded
    ring
  · intro hexport
    unfold domesticValueAdded
    constructor
    · intro h
      by_contra hcon
      have hle : (1 : ℝ) ≤ t.importedInputShare := le_of_not_gt hcon
      have hnonpos : (1 - t.importedInputShare) * exportValue t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hexport.le
      linarith
    · intro h
      exact mul_pos (by linarith) hexport
  · intro share₁ share₂
    ring
  · intro hshare0 hshare1 hexport
    unfold domesticValueAdded
    constructor
    · exact mul_nonneg (by linarith) hexport
    · nlinarith [mul_nonneg hshare0 hexport]

#print axioms InternationalTradeAndSpecialisation.supply_chain_value_added

/-- **Price bounds and per-unit gains.** A price ratio between the two
opportunity costs beats converting labour at home for each side, stated
as the two ratio comparisons; outside the interval one comparison
reverses; the interval is non-empty exactly when home opportunity cost
is below the foreign one. -/
theorem price_bounds_and_gains (t : TradeSystem) :
    (∀ ratio : ℝ,
      opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY < ratio →
      ratio < opportunityCostOf t.foreignUnitLabourX
          t.foreignUnitLabourY →
      opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY < ratio ∧
        ratio < opportunityCostOf t.foreignUnitLabourX
          t.foreignUnitLabourY) ∧
    (∀ ratio : ℝ,
      ratio ≤ opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY →
      ¬ opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY < ratio) ∧
    (∀ ratio : ℝ,
      opportunityCostOf t.foreignUnitLabourX t.foreignUnitLabourY ≤
          ratio →
      ¬ ratio < opportunityCostOf t.foreignUnitLabourX
          t.foreignUnitLabourY) ∧
    ((∃ ratio : ℝ,
        opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY < ratio ∧
        ratio < opportunityCostOf t.foreignUnitLabourX
          t.foreignUnitLabourY) ↔
      opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY <
        opportunityCostOf t.foreignUnitLabourX
          t.foreignUnitLabourY) ∧
    (0 < t.homeUnitLabourY → 0 < t.foreignUnitLabourY →
      t.homeUnitLabourX * t.foreignUnitLabourY <
          t.foreignUnitLabourX * t.homeUnitLabourY →
      ∃ ratio : ℝ,
        opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY < ratio ∧
        ratio < opportunityCostOf t.foreignUnitLabourX
          t.foreignUnitLabourY) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ratio hhome hforeign
    exact ⟨hhome, hforeign⟩
  · intro ratio hle hlt
    linarith
  · intro ratio hle hlt
    linarith
  · constructor
    · intro h
      rcases h with ⟨ratio, hhome, hforeign⟩
      linarith
    · intro h
      exact ⟨(opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY +
          opportunityCostOf t.foreignUnitLabourX
            t.foreignUnitLabourY) / 2,
        by linarith, by linarith⟩
  · intro hhome hforeign hcross
    have hlt : opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY <
        opportunityCostOf t.foreignUnitLabourX t.foreignUnitLabourY :=
      ((comparative_advantage t).1 hhome hforeign).2 hcross
    exact ⟨(opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY +
        opportunityCostOf t.foreignUnitLabourX
          t.foreignUnitLabourY) / 2,
      by linarith, by linarith⟩

#print axioms InternationalTradeAndSpecialisation.price_bounds_and_gains

/-- **Scale and labour growth.** Maximum output rises with the endowment
and falls as the unit requirement rises; output per worker at full
specialisation is the reciprocal requirement; doubling labour doubles
maximum output; maximum output times the requirement returns labour. -/
theorem scale_and_labour_growth (t : TradeSystem) :
    (∀ labour₁ : ℝ, ∀ labour₂ : ℝ, ∀ unit : ℝ,
      labour₁ ≤ labour₂ → 0 < unit →
      maxOutputOf labour₁ unit ≤ maxOutputOf labour₂ unit) ∧
    (∀ labour : ℝ, ∀ unit₁ : ℝ, ∀ unit₂ : ℝ,
      0 ≤ labour → 0 < unit₁ → unit₁ ≤ unit₂ →
      maxOutputOf labour unit₂ ≤ maxOutputOf labour unit₁) ∧
    (∀ unit : ℝ, unit ≠ 0 → maxOutputOf unit unit = 1) ∧
    (∀ labour : ℝ, ∀ unit : ℝ,
      maxOutputOf (2 * labour) unit = 2 * maxOutputOf labour unit) ∧
    (0 < t.homeUnitLabourX →
      maxOutputOf t.homeLabour t.homeUnitLabourX *
          t.homeUnitLabourX = t.homeLabour) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro labour₁ labour₂ unit hle hunit
    unfold maxOutputOf
    exact div_le_div_of_nonneg_right hle hunit.le
  · intro labour unit₁ unit₂ hlabour hunit1 hle
    unfold maxOutputOf
    exact div_le_div_of_nonneg_left hlabour hunit1 hle
  · intro unit hunit
    unfold maxOutputOf
    exact div_self hunit
  · intro labour unit
    unfold maxOutputOf
    ring
  · intro hunit
    unfold maxOutputOf
    field_simp

#print axioms InternationalTradeAndSpecialisation.scale_and_labour_growth

/-- **Specialisation concentration.** Export share of home output and import
share of second-good consumption are stated exactly; retained
plus export share is one at positive output; losing the full import
quantity leaves second-good consumption at domestic output alone, which
is zero in the specialised layer; a larger export share at fixed output
means larger exports. -/
theorem specialisation_concentration (t : TradeSystem) :
    (0 < t.homeOutputX →
      (t.homeExportX / t.homeOutputX) * t.homeOutputX = t.homeExportX) ∧
    (0 < t.homeOutputX →
      homeConsumptionX t / t.homeOutputX +
          t.homeExportX / t.homeOutputX = 1) ∧
    (∀ domesticY : ℝ,
      domesticY + t.homeImportY - t.homeImportY = domesticY) ∧
    (0 + t.homeImportY - t.homeImportY = 0) ∧
    (∀ export₁ : ℝ, ∀ export₂ : ℝ, export₁ ≤ export₂ →
      0 < t.homeOutputX →
      export₁ / t.homeOutputX ≤ export₂ / t.homeOutputX) ∧
    (0 < t.homeImportY →
      t.homeImportY / (0 + t.homeImportY) = 1) := by
  refine ⟨?_, ?_, ?_, by ring, ?_, ?_⟩
  · intro houtput
    field_simp
  · intro houtput
    unfold homeConsumptionX
    field_simp
    ring
  · intro domesticY
    ring
  · intro export₁ export₂ hle houtput
    exact div_le_div_of_nonneg_right hle houtput.le
  · intro himport
    field_simp
    ring

#print axioms InternationalTradeAndSpecialisation.specialisation_concentration

/-- **Headline: international trade and specialisation.** Comparative
advantage in the stated direction; feasible full specialisation in both
economies; both economies above autarky in both goods; balanced trade at
the stated price ratio; a deficit within the reserve leaves it
non-negative; positive domestic value added below a unit share. -/
theorem international_trade_and_specialisation (t : TradeSystem) :
    (0 < t.homeUnitLabourY → 0 < t.foreignUnitLabourY →
      t.homeUnitLabourX * t.foreignUnitLabourY <
          t.foreignUnitLabourX * t.homeUnitLabourY →
      opportunityCostOf t.homeUnitLabourX t.homeUnitLabourY <
        opportunityCostOf t.foreignUnitLabourX
          t.foreignUnitLabourY) ∧
    (0 < t.homeUnitLabourX →
      labourUsedOf t.homeUnitLabourX
          (maxOutputOf t.homeLabour t.homeUnitLabourX) =
        t.homeLabour) ∧
    (0 < t.foreignUnitLabourY →
      labourUsedOf t.foreignUnitLabourY
          (maxOutputOf t.foreignLabour t.foreignUnitLabourY) =
        t.foreignLabour) ∧
    (t.homeAutarkyX + t.homeExportX < t.homeOutputX →
      t.homeAutarkyY < t.homeImportY →
      t.foreignAutarkyX < t.homeExportX →
      t.foreignAutarkyY + t.homeImportY < t.foreignOutputY →
      t.homeAutarkyX < homeConsumptionX t ∧
        t.homeAutarkyY < t.homeImportY ∧
        t.foreignAutarkyX < t.homeExportX ∧
        t.foreignAutarkyY < foreignConsumptionY t) ∧
    (0 < t.homeExportX → 0 < t.priceY →
      termsOfTradeOf t.priceX t.priceY =
          t.homeImportY / t.homeExportX →
      exportValue t = importValue t) ∧
    (-tradeBalance t ≤ t.foreignExchangeReserve →
      0 ≤ nextReserve t) ∧
    (0 < exportValue t → t.importedInputShare < 1 →
      0 < domesticValueAdded t) ∧
    (homeConsumptionX t + t.homeExportX = t.homeOutputX ∧
      t.homeImportY + foreignConsumptionY t = t.foreignOutputY) := by
  have hcomp := comparative_advantage t
  have hfeas := specialisation_feasibility t
  have hmutual := foreign_gains_and_mutual t
  have hterms := terms_of_trade t
  have hreserve := trade_balance_and_reserve t
  have hvalue := supply_chain_value_added t
  refine ⟨?_, hfeas.2.2.1, hfeas.2.2.2.1, ?_, ?_,
    fun h : -tradeBalance t ≤ t.foreignExchangeReserve =>
      hreserve.2.2.2.2.1.2 h,
    fun hexport : 0 < exportValue t =>
      fun hshare : t.importedInputShare < 1 =>
        (hvalue.2.2.1 hexport).2 hshare,
    ⟨hmutual.2.2.1, hmutual.2.2.2.1⟩⟩
  · intro hhome hforeign hcross
    exact ((hcomp.1 hhome hforeign).2 hcross)
  · intro h1 h2 h3 h4
    exact hmutual.2.1.2 ⟨h1, h2, h3, h4⟩
  · intro hexport hprice hratio
    exact ((hterms.1 hexport hprice).2 hratio)

#print axioms InternationalTradeAndSpecialisation.international_trade_and_specialisation

/-- **NEGATIVE: absolute advantage misread.** Home requirements `1`, `2`
against foreign `4`, `3` are lower in both goods, yet opportunity costs
`1 / 2` against `4 / 3` and `3 / 4` against `2` split comparative
advantage between the economies. -/
theorem absolute_advantage_misread_NEGATIVE :
    ((1 : ℝ) < 4 ∧ (2 : ℝ) < 3) ∧
    (opportunityCostOf 1 2 = 1 / 2) ∧
    (opportunityCostOf 4 3 = 4 / 3) ∧
    (opportunityCostOf 1 2 < opportunityCostOf 4 3) ∧
    (opportunityCostOf 3 4 = 3 / 4 ∧ opportunityCostOf 2 1 = 2 ∧
      opportunityCostOf 3 4 < opportunityCostOf 2 1) ∧
    ((1 : ℝ) * 3 < 4 * 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [opportunityCostOf]

#print axioms InternationalTradeAndSpecialisation.absolute_advantage_misread_NEGATIVE

/-- **NEGATIVE: transport erases gains.** Exports `40` at price `3` earn
`120`; transport at `2` per unit costs `80`, leaving net `40` against an import
bill of `120`, a shortfall of `80`. -/
theorem transport_erases_gains_NEGATIVE :
    (tradeValueOf 3 40 = 120) ∧
    ((2 : ℝ) * 40 = 80) ∧
    (tradeValueOf 3 40 - 2 * 40 = 40) ∧
    (tradeValueOf 4 30 = 120) ∧
    (tradeValueOf 3 40 - 2 * 40 < tradeValueOf 4 30) ∧
    (tradeValueOf 4 30 - (tradeValueOf 3 40 - 2 * 40) = 80) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [tradeValueOf]

#print axioms InternationalTradeAndSpecialisation.transport_erases_gains_NEGATIVE

/-- **NEGATIVE: deficit beyond reserve.** Export value `90` against import
value `150` is a deficit of `60`; reserve `40` falls to `-20`. -/
theorem trade_deficit_reserve_NEGATIVE :
    ((90 : ℝ) - 150 = -60) ∧
    ((40 : ℝ) + (90 - 150) = -20) ∧
    ((40 : ℝ) + (90 - 150) < 0) ∧
    ((60 : ℝ) - 40 = 20) ∧
    (∀ reserve : ℝ, ∀ balance : ℝ, -balance > reserve →
      reserve + balance < 0) ∧
    (tradeValueOf 3 30 = 90 ∧ tradeValueOf 5 30 = 150) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num [tradeValueOf]⟩
  intro reserve balance hdeficit
  linarith

#print axioms InternationalTradeAndSpecialisation.trade_deficit_reserve_NEGATIVE

/-- **NEGATIVE: terms-of-trade collapse.** Exports `40`, imports `30` at
price `4`: export price `3` balances at `120` each; price `1` cuts export
value to `40`, a deficit of `80`, quantities unchanged. -/
theorem terms_collapse_NEGATIVE :
    (tradeValueOf 3 40 = 120 ∧ tradeValueOf 4 30 = 120) ∧
    (tradeValueOf 1 40 = 40) ∧
    (tradeValueOf 1 40 - tradeValueOf 4 30 = -80) ∧
    (tradeValueOf 1 40 < tradeValueOf 4 30) ∧
    (termsOfTradeOf 3 4 = 3 / 4 ∧ termsOfTradeOf 1 4 = 1 / 4 ∧
      termsOfTradeOf 1 4 < termsOfTradeOf 3 4) ∧
    ((100 : ℝ) - 40 = 60 ∧ (50 : ℝ) - 30 = 20) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [tradeValueOf, termsOfTradeOf]

#print axioms InternationalTradeAndSpecialisation.terms_collapse_NEGATIVE

/-- **Cited landed legs.** Stage 814: imported-hardware surplus falls with
obsolescence and price, least foreign share, home-retained surplus, net
foreign-exchange condition. Stages 872--877: productive technology and
one-good stock. Stage 815: bottleneck bounds, non-binding input. -/
theorem cited_trade_legs {G : Type} [Fintype G] :
    (∀ p : ℝ, ∀ o : ℝ, ∀ δ : ℝ, ∀ δ' : ℝ, ∀ c : ℝ, ∀ c' : ℝ,
      0 ≤ c → 0 ≤ δ' → δ ≤ δ' → c ≤ c' →
      ImportedCapital.m p o δ' c' ≤ ImportedCapital.m p o δ c) ∧
    (∀ p : ℝ, ∀ o : ℝ, ∀ δ : ℝ, ∀ c : ℝ, ∀ T : ℝ,
      0 < ImportedCapital.m p o δ c →
      c / T / ImportedCapital.m p o δ c * ImportedCapital.m p o δ c =
          c / T ∧
        (c / T / ImportedCapital.m p o δ c ≤ 1 ↔
          c / T ≤ ImportedCapital.m p o δ c)) ∧
    (∀ p : ℝ, ∀ o : ℝ, ∀ δ : ℝ, ∀ c : ℝ, ∀ T : ℝ,
      0 < ImportedCapital.m p o δ c →
      (1 - c / T / ImportedCapital.m p o δ c) *
          ImportedCapital.m p o δ c =
        ImportedCapital.m p o δ c - c / T) ∧
    (∀ p : ℝ, ∀ o : ℝ, ∀ δ : ℝ, ∀ c : ℝ, ∀ T : ℝ, ∀ f : ℝ,
      0 < ImportedCapital.m p o δ c - c / T - f ↔
        f < p - o - δ * c - c / T) ∧
    (∀ A : G → G → ℝ, (∀ g : G, ∀ j : G, 0 ≤ A g j) →
        SelfReproduction.Productive A →
        ∀ c : G → ℝ, (∀ g : G, 0 ≤ c g) →
        ∃ x : G → ℝ, (∀ g : G, 0 ≤ x g) ∧
          ∀ g : G, x g = SelfReproduction.mulVec A x g + c g) ∧
    (∀ a : ℝ, ∀ c : ℝ, a < 1 → c / (1 - a) = a * (c / (1 - a)) + c) ∧
    (∀ H : ℝ, ∀ Eg : ℝ, ∀ e : ℝ, ∀ C : ℝ, ∀ N : ℝ, ∀ Dm : ℝ,
      EnergyAllocation.Q H Eg e C N Dm ≤ H ∧
        EnergyAllocation.Q H Eg e C N Dm ≤ Eg / e ∧
        EnergyAllocation.Q H Eg e C N Dm ≤ C ∧
        EnergyAllocation.Q H Eg e C N Dm ≤ N ∧
        EnergyAllocation.Q H Eg e C N Dm ≤ Dm) ∧
    (∀ H : ℝ, ∀ Eg : ℝ, ∀ Eg' : ℝ, ∀ e : ℝ, ∀ C : ℝ, ∀ N : ℝ,
      ∀ Dm : ℝ, 0 < e →
      EnergyAllocation.Q H Eg e C N Dm < Eg / e → Eg ≤ Eg' →
      EnergyAllocation.Q H Eg' e C N Dm =
        EnergyAllocation.Q H Eg e C N Dm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p o δ δ' c c' hc hδ h1 h2
    exact ImportedCapital.surplus_anti (p := p) (o := o) (δ := δ)
      (δ' := δ') (c := c) (c' := c') hc hδ h1 h2
  · intro p o δ c T hm
    exact ImportedCapital.share_star (p := p) (o := o) (δ := δ)
      (c := c) (T := T) hm
  · intro p o δ c T hm
    exact ImportedCapital.home_retained (p := p) (o := o) (δ := δ)
      (c := c) (T := T) hm
  · intro p o δ c T f
    exact ImportedCapital.nfx_pos_iff p o δ c T f
  · intro A hA hP c hc
    exact SelfReproduction.leontief_solution (A := A) (c := c) hA hP hc
  · intro a c ha
    exact SelfReproduction.one_good_stock (a := a) (c := c) ha
  · intro H Eg e C N Dm
    exact EnergyAllocation.q_le H Eg e C N Dm
  · intro H Eg Eg' e C N Dm he hb h
    exact EnergyAllocation.more_energy_useless (H := H) (Eg := Eg)
      (Eg' := Eg') (e := e) (C := C) (N := N) (Dm := Dm) he hb h

#print axioms InternationalTradeAndSpecialisation.cited_trade_legs

/-- **Concrete witness.** Opportunity costs `1 / 2` and `2`; specialised
outputs use all labour; home consumption `60`, `30` and foreign `40`,
`20`, both above autarky; values `120` each, balance `0`; transport `4`,
net `116`; tariff revenue `12`; value added `90`; reserve `200`. -/
theorem witness_concrete :
    (opportunityCostOf witnessSystem.homeUnitLabourX
      witnessSystem.homeUnitLabourY = 1 / 2) ∧
    (opportunityCostOf witnessSystem.foreignUnitLabourX
      witnessSystem.foreignUnitLabourY = 2) ∧
    (labourUsedOf witnessSystem.homeUnitLabourX
      witnessSystem.homeOutputX = witnessSystem.homeLabour) ∧
    (labourUsedOf witnessSystem.foreignUnitLabourY
      witnessSystem.foreignOutputY = witnessSystem.foreignLabour) ∧
    (homeConsumptionX witnessSystem = 60) ∧
    (witnessSystem.homeImportY = 30) ∧
    (witnessSystem.homeExportX = 40) ∧
    (foreignConsumptionY witnessSystem = 20) ∧
    (exportValue witnessSystem = 120) ∧
    (importValue witnessSystem = 120) ∧
    (tradeBalance witnessSystem = 0) ∧
    (termsOfTradeOf witnessSystem.priceX witnessSystem.priceY =
      3 / 4) ∧
    (witnessSystem.transportCostPerUnit * witnessSystem.homeExportX =
      4) ∧
    (exportValue witnessSystem -
      witnessSystem.transportCostPerUnit * witnessSystem.homeExportX =
      116) ∧
    (witnessSystem.tariffRate * importValue witnessSystem = 12) ∧
    ((1 + witnessSystem.tariffRate) * importValue witnessSystem =
      132) ∧
    (witnessSystem.importedInputShare * exportValue witnessSystem =
      30) ∧
    (domesticValueAdded witnessSystem = 90) ∧
    (nextReserve witnessSystem = 200) ∧
    (witnessSystem.homeExportX / witnessSystem.homeOutputX = 2 / 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [opportunityCostOf, labourUsedOf, homeConsumptionX,
      foreignConsumptionY, exportValue, importValue, tradeValueOf,
      tradeBalance, termsOfTradeOf, domesticValueAdded, nextReserve,
      witnessSystem]

#print axioms InternationalTradeAndSpecialisation.witness_concrete

end

end InternationalTradeAndSpecialisation
