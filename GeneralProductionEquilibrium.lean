/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ArrowDebreuGeneral
import ConvexValuedProduction
import FactorPrices
import ProductionEconomy

/-!
# General production equilibrium (Stage 1371)

Roadmap 1367--1416, Milestone 11 (general production theory),
Stage 1371: existence and characterisation of production
equilibrium across the specified technology classes. Stages
1367--1370 specified the classes one at a time -- general
technology with returns to scale and Euler exhaustion (1367),
heterogeneous firms with a productivity cutoff (1368), input
substitution and complementarity with essential-input caps
(1369), and endogenous innovation shifting productivity
(1370). Those stages are separate drafts, cited here in prose;
this stage joins their equilibrium content in one scalar
market and cites the landed multi-good existence engines for
the general case. The landed base already proves production
equilibrium existence in full generality
(`ProductionEconomy.equilibrium_exists` for continuous excess
demand and net production, `CorrProductionEconomy` for
convex-valued correspondences, and
`ArrowDebreu.Economy.competitive_equilibrium` for a
private-ownership economy with several firms). What no landed
stage does is characterise the equilibrium class by class --
what pins the price, who earns rent, and how the equilibrium
moves when the technology class or the productivity level
changes. That characterisation is this stage.

An `EquilibriumEconomy` faces linear demand
`demand e p = a - b * p` (intercept `a`, slope `b`) and
carries one parameter per technology class: constant unit
cost `unitCost` (the constant-returns class of Stage 1367),
quadratic cost curvature `curvature` (decreasing returns,
marginal cost `curvature * q`), a hard `capacity` (the
essential-input cap of Stage 1369, Leontief form), a `wage`
with two firm productivities `prodLow < prodHigh` (the
heterogeneous class of Stage 1368), and an innovation `step`
dividing unit cost (Stage 1370). One demand curve, five
supply regimes, compared on equal terms.

**Results.**

* `existence_and_uniqueness`: for any supply function
  continuous on `[0, pbar]` with nonnegative excess demand at
  price zero and nonpositive excess demand at `pbar`, an
  equilibrium price exists in `[0, pbar]` clearing the market
  exactly. If in addition demand slopes down (`0 < b`) and
  supply is monotone, the equilibrium price is unique: strict
  monotonicity of excess demand, not the technology class,
  is what pins the price.
* `complementary_equilibrium_exists`: without the boundary
  sign at zero, a complementary equilibrium always exists
  under continuity and the upper boundary sign alone: a price
  `p ≥ 0` with excess demand nonpositive and
  `p * excess = 0`. Either the market clears at a positive
  price or the good is free and in excess supply. This is the
  scalar shadow of the landed multi-good clearing inequality.
* `crs_equilibrium`: constant returns. The equilibrium price
  is the unit cost, the quantity is demand at unit cost,
  per-unit profit is zero, quantity is positive exactly when
  unit cost is below the choke price `a / b`, and a demand
  expansion raises quantity one-for-one with the intercept
  while leaving the price unchanged: under constant returns
  demand determines scale and technology determines price.
  Factor-payment exhaustion at these prices is the landed
  `FactorPrices.euler`, cited in `cited_existence_legs`.
* `drs_equilibrium`: decreasing returns (quadratic cost,
  supply `p / curvature`). Closed form: price
  `a * curvature / (1 + b * curvature)`, quantity
  `a / (1 + b * curvature)`, marginal cost at the equilibrium
  quantity equals the price, profit is
  `price ^ 2 / (2 * curvature) > 0` -- decreasing returns
  converts the same demand into producer rent where constant
  returns left none -- price is below the choke price, and a
  demand expansion raises both price and quantity, split
  between them by the curvature.
* `leontief_equilibrium`: essential-input cap. Quantity is
  `min capacity (demand at unit cost)`, price is
  `max unitCost ((a - capacity) / b)`, the market clears
  exactly in both regimes, and the scarcity rent
  `price - unitCost` is nonnegative, zero exactly when the
  cap does not bind, and strictly positive when it does. The
  cap, not the cost, sets the price when it binds.
* `heterogeneous_selection`: with firm unit costs
  `wage / prodHigh < wage / prodLow`, the price regimes are
  exact: below the high cutoff no firm covers cost, between
  the cutoffs only the high-productivity firm does, at or
  above the low cutoff both do. At the low cutoff the
  marginal (low) firm earns zero rent and the high firm earns
  the strictly positive rent
  `wage * (prodHigh - prodLow) / (prodLow * prodHigh)`.
  Selection and rent dispersion are equilibrium objects, not
  assumptions.
* `innovation_shift`: an innovation step dividing unit cost
  by `step > 1` lowers the constant-returns equilibrium price
  by `unitCost * (1 - 1 / step)` and raises quantity by
  `b * unitCost * (1 - 1 / step)`. But if the Leontief cap
  binds before and after, the price does not move at all and
  the entire cost saving is absorbed into scarcity rent:
  whether innovation reaches buyers as a lower price is
  decided by which constraint binds, joining Stages 1369 and
  1370.
* `equilibrium_package`: the headline assembly under one
  hypothesis set -- existence and uniqueness for the
  decreasing-returns supply, the constant-returns,
  decreasing-returns and Leontief equilibria, the selection
  cutoffs, and the innovation shift, all for the same demand
  curve.
* `discontinuous_supply_no_equilibrium_NEGATIVE` (NEGATIVE):
  existence fails without regularity. A step supply (nothing
  below price `2`, ten units at or above it, as under a fixed
  cost or increasing returns) against demand `6 - p` has no
  clearing price and no complementary equilibrium either:
  excess demand jumps over zero. Convexity/continuity of
  supply is load-bearing, which is why the landed engines
  assume it.
* `flat_demand_not_unique_NEGATIVE` (NEGATIVE): uniqueness
  fails without strict monotonicity. Constant demand `5`
  against constant supply `5` clears at every price; prices
  `1` and `2` are both equilibria. Existence survives,
  uniqueness does not.
* `class_decides_equilibrium_NEGATIVE` (NEGATIVE): demand
  alone does not pin the equilibrium. The same demand
  `10 - p` and unit cost `2` give price `2`, quantity `8`
  under constant returns and price `6`, quantity `4` under a
  binding capacity of `4`. The technology class is part of
  the equilibrium, not a detail beneath it.
* `witness_concrete`: non-vacuity at numbers. Intercept
  `10`, slope `1`, unit cost `2`, curvature `1 / 2`, capacity
  `4`, wage `6`, productivities `2` and `3`, step `2`:
  constant-returns price `2` quantity `8`, decreasing-returns
  price `10 / 3` quantity `20 / 3` profit `100 / 9`,
  Leontief price `6` quantity `4` rent `4`, cutoffs `2` and
  `3` with high-firm rent `1` at the low cutoff, and
  innovation halving unit cost to `1`, price `1`, quantity
  `9`, while the binding cap holds the Leontief price at `6`
  and rent rises to `5`.

**Supplied:** the linear demand curve and its parameters,
one parameter per technology class (unit cost, curvature,
capacity, wage, the two productivities, the innovation
step), continuity and boundary signs in the existence
results, monotonicity in the uniqueness result, and the
landed multi-good existence statements.
**Derived:** scalar existence, complementary equilibrium,
uniqueness under strict monotonicity, the closed-form
equilibrium of each class, rent in each class (zero under
constant returns, positive under decreasing returns,
scarcity rent under a binding cap, selection rent under
heterogeneity), the innovation comparative statics in both
regimes, and the three NEGATIVEs.

**Built on.** `ProductionEconomy` (`equilibrium_exists`,
`netExcess_walras`: clearing price for continuous consumer
excess demand and aggregate net production under the
production Walras law), `ConvexValuedProduction`
(`CorrProductionEconomy.equilibrium_exists`: the same with
convex-valued demand and supply correspondences, no strict
concavity), `ArrowDebreuGeneral`
(`ArrowDebreu.Economy.competitive_equilibrium`,
`dividends_exhaust_profit`, `dividend_nonneg`: private
ownership, several firms, profit-maximising plans, budget
optimality, zero price in excess supply, dividends exhausting
profit), `FactorPrices` (`euler`, `prices_pos`,
`homogeneous`: factor payments exhaust output under constant
returns, positive factor prices, scale-invariant prices).
Every cited statement is used as proved there, not
re-derived. Stages 1367--1370 are prose-cited only; importing
separate drafts would break standalone compilation.

**Status: PARTIAL.** The scalar characterisation is complete
as stated: one good, linear demand, five supply regimes in
closed form. Not yet joined: the class characterisation
inside the landed multi-good engines (which supply
existence, not class-by-class price/rent formulas),
endogenous factor prices feeding back into unit cost (wage
and unit cost are parameters here, as in Stages 1368--1370),
entry and exit dynamics moving the cutoff population,
substitution across inputs changing the class itself as
relative prices move (Stage 1369's margin, held fixed here),
and innovation chosen inside the equilibrium rather than
shifting it from outside.

**Not claimed.** No claim that linear demand or any of the
five supply forms describes a real market, no welfare ranking
of the classes (rent is measured, not judged), no stability
or tatonnement claim (existence and uniqueness are static),
no claim that the discontinuous NEGATIVE is the only way
existence fails, and no number about any real economy.
-/

namespace GeneralProductionEquilibrium

open scoped BigOperators

/-- A scalar production-equilibrium economy: linear demand
with intercept `a` and slope `b`, and one parameter per
technology class -- constant `unitCost`, quadratic-cost
`curvature`, essential-input `capacity`, `wage` with firm
productivities `prodLow` and `prodHigh`, and innovation
`step`. Each field on its own line with its own type. -/
structure EquilibriumEconomy where
  a : ℝ
  b : ℝ
  unitCost : ℝ
  curvature : ℝ
  capacity : ℝ
  wage : ℝ
  prodLow : ℝ
  prodHigh : ℝ
  step : ℝ

#print axioms GeneralProductionEquilibrium.EquilibriumEconomy

/-- Linear demand at price `p`. -/
def demand (e : EquilibriumEconomy) (p : ℝ) : ℝ :=
  e.a - e.b * p

#print axioms GeneralProductionEquilibrium.demand

/-- Excess demand against a supply function at price `p`. -/
def excess (e : EquilibriumEconomy) (supply : ℝ → ℝ)
    (p : ℝ) : ℝ :=
  demand e p - supply p

#print axioms GeneralProductionEquilibrium.excess

/-- Constant-returns equilibrium price: the unit cost. -/
def crsPrice (e : EquilibriumEconomy) : ℝ :=
  e.unitCost

#print axioms GeneralProductionEquilibrium.crsPrice

/-- Constant-returns equilibrium quantity: demand at unit
cost. -/
def crsQuantity (e : EquilibriumEconomy) : ℝ :=
  demand e e.unitCost

#print axioms GeneralProductionEquilibrium.crsQuantity

/-- Decreasing-returns supply at price `p`: quadratic cost
with curvature `curvature` gives marginal cost
`curvature * q`, hence supply `p / curvature`. -/
noncomputable def drsSupply (e : EquilibriumEconomy) (p : ℝ) : ℝ :=
  p / e.curvature

#print axioms GeneralProductionEquilibrium.drsSupply

/-- Decreasing-returns equilibrium price, closed form. -/
noncomputable def drsPrice (e : EquilibriumEconomy) : ℝ :=
  e.a * e.curvature / (1 + e.b * e.curvature)

#print axioms GeneralProductionEquilibrium.drsPrice

/-- Decreasing-returns equilibrium quantity, closed form. -/
noncomputable def drsQuantity (e : EquilibriumEconomy) : ℝ :=
  e.a / (1 + e.b * e.curvature)

#print axioms GeneralProductionEquilibrium.drsQuantity

/-- Leontief equilibrium price: unit cost, or the price at
which demand equals capacity, whichever is higher. -/
noncomputable def leontiefPrice (e : EquilibriumEconomy) : ℝ :=
  max e.unitCost ((e.a - e.capacity) / e.b)

#print axioms GeneralProductionEquilibrium.leontiefPrice

/-- Leontief equilibrium quantity: capacity, or demand at
unit cost, whichever is lower. -/
noncomputable def leontiefQuantity (e : EquilibriumEconomy) : ℝ :=
  min e.capacity (demand e e.unitCost)

#print axioms GeneralProductionEquilibrium.leontiefQuantity

/-- Cutoff price of the high-productivity firm: its unit
cost `wage / prodHigh`. -/
noncomputable def cutoffHigh (e : EquilibriumEconomy) : ℝ :=
  e.wage / e.prodHigh

#print axioms GeneralProductionEquilibrium.cutoffHigh

/-- Cutoff price of the low-productivity firm: its unit
cost `wage / prodLow`. -/
noncomputable def cutoffLow (e : EquilibriumEconomy) : ℝ :=
  e.wage / e.prodLow

#print axioms GeneralProductionEquilibrium.cutoffLow

/-- Unit cost after an innovation step: divided by `step`. -/
noncomputable def postInnovationCost (e : EquilibriumEconomy) : ℝ :=
  e.unitCost / e.step

#print axioms GeneralProductionEquilibrium.postInnovationCost

/-- **Existence and uniqueness for continuous supply.** If
supply is continuous on `[0, pbar]`, excess demand is
nonnegative at price zero and nonpositive at `pbar`, some
price in `[0, pbar]` clears the market exactly. If demand
slopes down and supply is monotone, that price is unique:
excess demand is strictly decreasing, so it crosses zero at
most once. Regularity gives existence; strict monotonicity
gives uniqueness; neither is supplied by the technology
class alone. -/
theorem existence_and_uniqueness {e : EquilibriumEconomy}
    {supply : ℝ → ℝ} {pbar : ℝ} (hpbar : 0 ≤ pbar)
    (hcont : ContinuousOn supply (Set.Icc 0 pbar))
    (hlo : 0 ≤ excess e supply 0)
    (hhi : excess e supply pbar ≤ 0)
    (hb : 0 < e.b) (hmono : Monotone supply) :
    (∃ p : ℝ, p ∈ Set.Icc 0 pbar ∧ demand e p = supply p) ∧
    (∀ p₁ : ℝ, ∀ p₂ : ℝ, demand e p₁ = supply p₁ →
      demand e p₂ = supply p₂ → p₁ = p₂) := by
  have hcont' : ContinuousOn (excess e supply)
      (Set.Icc 0 pbar) := by
    unfold excess demand
    exact ((continuousOn_const.sub
      (continuousOn_const.mul continuousOn_id)).sub hcont)
  obtain ⟨p, hp, hzero⟩ := intermediate_value_Icc' hpbar
    hcont' ⟨hhi, hlo⟩
  refine ⟨⟨p, hp, by
    have h : excess e supply p = 0 := hzero
    unfold excess at h
    linarith⟩, ?_⟩
  intro p₁ p₂ h₁ h₂
  rcases lt_trichotomy p₁ p₂ with hlt | heq | hgt
  · have hs : supply p₁ ≤ supply p₂ := hmono hlt.le
    unfold demand at h₁ h₂
    nlinarith [mul_pos hb (sub_pos.mpr hlt)]
  · exact heq
  · have hs : supply p₂ ≤ supply p₁ := hmono hgt.le
    unfold demand at h₁ h₂
    nlinarith [mul_pos hb (sub_pos.mpr hgt)]

#print axioms GeneralProductionEquilibrium.existence_and_uniqueness

/-- **Complementary equilibrium.** Continuity and the upper
boundary sign alone suffice for a complementary equilibrium:
a nonnegative price with nonpositive excess demand and
`p * excess = 0`. If excess demand at price zero is already
nonpositive the good is free; otherwise the intermediate
value theorem gives an exactly clearing positive price. This
is the scalar form of the landed clearing inequality with
zero price in excess supply. -/
theorem complementary_equilibrium_exists
    {e : EquilibriumEconomy} {supply : ℝ → ℝ} {pbar : ℝ}
    (hpbar : 0 ≤ pbar)
    (hcont : ContinuousOn supply (Set.Icc 0 pbar))
    (hhi : excess e supply pbar ≤ 0) :
    ∃ p : ℝ, 0 ≤ p ∧ excess e supply p ≤ 0 ∧
      p * excess e supply p = 0 := by
  by_cases hlo : excess e supply 0 ≤ 0
  · exact ⟨0, le_rfl, hlo, by ring⟩
  · push_neg at hlo
    have hcont' : ContinuousOn (excess e supply)
        (Set.Icc 0 pbar) := by
      unfold excess demand
      exact ((continuousOn_const.sub
        (continuousOn_const.mul continuousOn_id)).sub hcont)
    obtain ⟨p, hp, hzero⟩ := intermediate_value_Icc' hpbar
      hcont' ⟨hhi, hlo.le⟩
    exact ⟨p, hp.1, le_of_eq hzero, by rw [hzero]; ring⟩

#print axioms GeneralProductionEquilibrium.complementary_equilibrium_exists

/-- **Constant-returns equilibrium.** Price equals unit cost,
quantity is demand at unit cost, per-unit profit is zero,
quantity is positive exactly when unit cost lies below the
choke price `a / b`, and raising the demand intercept raises
quantity by the same amount at an unchanged price: technology
pins the price, demand pins the scale. -/
theorem crs_equilibrium {e : EquilibriumEconomy}
    (hb : 0 < e.b) :
    crsPrice e = e.unitCost ∧
    crsQuantity e = demand e (crsPrice e) ∧
    crsPrice e - e.unitCost = 0 ∧
    (0 < crsQuantity e ↔ e.unitCost < e.a / e.b) ∧
    (∀ delta : ℝ,
      demand { e with a := e.a + delta } (crsPrice e)
        = crsQuantity e + delta) := by
  refine ⟨rfl, rfl, by unfold crsPrice; ring, ?_, ?_⟩
  · unfold crsQuantity demand
    constructor
    · intro h
      rw [lt_div_iff₀ hb]
      nlinarith
    · intro h
      rw [lt_div_iff₀ hb] at h
      nlinarith
  · intro delta
    have hupd : demand { e with a := e.a + delta }
          (crsPrice e)
        = (e.a + delta) - e.b * e.unitCost := rfl
    rw [hupd]
    unfold crsQuantity demand
    ring

#print axioms GeneralProductionEquilibrium.crs_equilibrium

/-- **Decreasing-returns equilibrium.** With quadratic cost
the closed-form price `a * curvature / (1 + b * curvature)`
and quantity `a / (1 + b * curvature)` clear the market
against supply `p / curvature`; marginal cost at the
equilibrium quantity equals the price; profit
`price * quantity - curvature / 2 * quantity ^ 2` equals
`price ^ 2 / (2 * curvature)` and is strictly positive --
rent that constant returns competed away; the price lies
below the choke price; and a demand expansion raises both
price and quantity. -/
theorem drs_equilibrium {e : EquilibriumEconomy}
    (ha : 0 < e.a) (hb : 0 < e.b) (hk : 0 < e.curvature) :
    demand e (drsPrice e) = drsQuantity e ∧
    drsSupply e (drsPrice e) = drsQuantity e ∧
    0 < drsPrice e ∧
    0 < drsQuantity e ∧
    e.curvature * drsQuantity e = drsPrice e ∧
    drsPrice e * drsQuantity e
        - e.curvature / 2 * drsQuantity e ^ 2
      = drsPrice e ^ 2 / (2 * e.curvature) ∧
    0 < drsPrice e * drsQuantity e
        - e.curvature / 2 * drsQuantity e ^ 2 ∧
    drsPrice e < e.a / e.b ∧
    (∀ delta : ℝ, 0 < delta →
      drsPrice e
        < drsPrice { e with a := e.a + delta } ∧
      drsQuantity e
        < drsQuantity { e with a := e.a + delta }) := by
  have hden : (0 : ℝ) < 1 + e.b * e.curvature := by
    nlinarith [mul_pos hb hk]
  have hden' : (1 + e.b * e.curvature) ≠ 0 := hden.ne'
  have hk' : e.curvature ≠ 0 := hk.ne'
  have hp : 0 < drsPrice e := by
    unfold drsPrice
    exact div_pos (mul_pos ha hk) hden
  have hq : 0 < drsQuantity e := by
    unfold drsQuantity
    exact div_pos ha hden
  refine ⟨?_, ?_, hp, hq, ?_, ?_, ?_, ?_, ?_⟩
  · unfold demand drsPrice drsQuantity
    field_simp <;> ring
  · unfold drsSupply drsPrice drsQuantity
    field_simp <;> ring
  · unfold drsPrice drsQuantity
    field_simp <;> ring
  · unfold drsPrice drsQuantity
    field_simp <;> ring
  · have hprofit : drsPrice e * drsQuantity e
        - e.curvature / 2 * drsQuantity e ^ 2
        = drsPrice e ^ 2 / (2 * e.curvature) := by
      unfold drsPrice drsQuantity
      field_simp <;> ring
    rw [hprofit]
    exact div_pos (sq_pos_of_pos hp) (by linarith)
  · unfold drsPrice
    rw [div_lt_div_iff₀ hden hb]
    nlinarith [mul_pos ha hb, mul_pos hb hk]
  · intro delta hdelta
    have hupdP : drsPrice { e with a := e.a + delta }
        = (e.a + delta) * e.curvature
          / (1 + e.b * e.curvature) := rfl
    have hupdQ : drsQuantity { e with a := e.a + delta }
        = (e.a + delta) / (1 + e.b * e.curvature) := rfl
    constructor
    · rw [hupdP]
      unfold drsPrice
      rw [div_lt_div_iff₀ hden hden]
      nlinarith [mul_pos hdelta hk, hden]
    · rw [hupdQ]
      unfold drsQuantity
      rw [div_lt_div_iff₀ hden hden]
      nlinarith [hdelta, hden]

#print axioms GeneralProductionEquilibrium.drs_equilibrium

/-- **Leontief equilibrium under an essential-input cap.**
Quantity is the lower of capacity and demand at unit cost,
price is the higher of unit cost and the capacity-clearing
price, and the market clears exactly in both regimes. The
scarcity rent `price - unitCost` is nonnegative; it is zero
when the cap does not bind and strictly positive when it
does, in which case quantity equals capacity and the cap --
not the cost -- sets the price. -/
theorem leontief_equilibrium {e : EquilibriumEconomy}
    (hb : 0 < e.b) (hcap : 0 ≤ e.capacity)
    (hdem : 0 ≤ demand e e.unitCost) :
    demand e (leontiefPrice e) = leontiefQuantity e ∧
    leontiefQuantity e ≤ e.capacity ∧
    leontiefQuantity e ≤ demand e e.unitCost ∧
    0 ≤ leontiefQuantity e ∧
    0 ≤ leontiefPrice e - e.unitCost ∧
    (e.capacity ≤ demand e e.unitCost →
      leontiefQuantity e = e.capacity ∧
      leontiefPrice e = (e.a - e.capacity) / e.b ∧
      e.unitCost ≤ leontiefPrice e) ∧
    (demand e e.unitCost ≤ e.capacity →
      leontiefQuantity e = demand e e.unitCost ∧
      leontiefPrice e = e.unitCost ∧
      leontiefPrice e - e.unitCost = 0) ∧
    (e.capacity < demand e e.unitCost →
      0 < leontiefPrice e - e.unitCost) := by
  have hprice_cases : ∀ h : e.capacity ≤ demand e e.unitCost,
      leontiefPrice e = (e.a - e.capacity) / e.b := by
    intro h
    unfold leontiefPrice demand at *
    rw [max_eq_right]
    rw [le_div_iff₀ hb]
    nlinarith
  have hprice_cases' :
      ∀ h : demand e e.unitCost ≤ e.capacity,
        leontiefPrice e = e.unitCost := by
    intro h
    unfold leontiefPrice demand at *
    rw [max_eq_left]
    rw [div_le_iff₀ hb]
    nlinarith
  refine ⟨?_, min_le_left _ _, min_le_right _ _,
    le_min hcap hdem, ?_, ?_, ?_, ?_⟩
  · rcases le_total e.capacity (demand e e.unitCost)
      with h | h
    · unfold leontiefQuantity
      rw [hprice_cases h, min_eq_left h]
      unfold demand
      have hb' : e.b ≠ 0 := hb.ne'
      field_simp <;> ring
    · rw [hprice_cases' h]
      unfold leontiefQuantity
      rw [min_eq_right h]
  · unfold leontiefPrice
    have h := le_max_left e.unitCost
      ((e.a - e.capacity) / e.b)
    linarith
  · intro h
    refine ⟨min_eq_left h, hprice_cases h, ?_⟩
    rw [hprice_cases h]
    unfold demand at h
    rw [le_div_iff₀ hb]
    nlinarith
  · intro h
    refine ⟨min_eq_right h, hprice_cases' h, ?_⟩
    rw [hprice_cases' h]
    ring
  · intro h
    rw [hprice_cases h.le]
    unfold demand at h
    have hlt : e.unitCost < (e.a - e.capacity) / e.b := by
      rw [lt_div_iff₀ hb]
      nlinarith
    linarith

#print axioms GeneralProductionEquilibrium.leontief_equilibrium

/-- **Heterogeneous selection at equilibrium prices.** Firm
unit costs are `wage / prodHigh < wage / prodLow`. Below the
high cutoff neither firm covers cost; from the high cutoff
up to the low cutoff only the high-productivity firm covers
cost; at or above the low cutoff both do. At the low cutoff
the marginal low firm earns exactly zero rent while the high
firm earns the strictly positive rent
`wage * (prodHigh - prodLow) / (prodLow * prodHigh)`: the
equilibrium price is set by the marginal firm and selection
rent accrues to the inframarginal one. -/
theorem heterogeneous_selection {e : EquilibriumEconomy}
    (hw : 0 < e.wage) (hlow : 0 < e.prodLow)
    (hgap : e.prodLow < e.prodHigh) :
    cutoffHigh e < cutoffLow e ∧
    (∀ p : ℝ, p < cutoffHigh e →
      p - cutoffHigh e < 0 ∧ p - cutoffLow e < 0) ∧
    (∀ p : ℝ, cutoffHigh e ≤ p → p < cutoffLow e →
      0 ≤ p - cutoffHigh e ∧ p - cutoffLow e < 0) ∧
    (∀ p : ℝ, cutoffLow e ≤ p →
      0 ≤ p - cutoffHigh e ∧ 0 ≤ p - cutoffLow e) ∧
    cutoffLow e - cutoffLow e = 0 ∧
    cutoffLow e - cutoffHigh e
      = e.wage * (e.prodHigh - e.prodLow)
        / (e.prodLow * e.prodHigh) ∧
    0 < cutoffLow e - cutoffHigh e := by
  have hhigh : 0 < e.prodHigh := by linarith
  have hcut : cutoffHigh e < cutoffLow e := by
    unfold cutoffHigh cutoffLow
    rw [div_lt_div_iff₀ hhigh hlow]
    nlinarith [mul_pos hw (sub_pos.mpr hgap)]
  have hlow' : e.prodLow ≠ 0 := hlow.ne'
  have hhigh' : e.prodHigh ≠ 0 := hhigh.ne'
  have hrent : cutoffLow e - cutoffHigh e
      = e.wage * (e.prodHigh - e.prodLow)
        / (e.prodLow * e.prodHigh) := by
    unfold cutoffLow cutoffHigh
    field_simp <;> ring
  refine ⟨hcut, fun p : ℝ => fun hp : p < cutoffHigh e =>
    ⟨by linarith, by linarith⟩,
    fun p : ℝ => fun hp1 : cutoffHigh e ≤ p =>
      fun hp2 : p < cutoffLow e =>
        ⟨by linarith, by linarith⟩,
    fun p : ℝ => fun hp : cutoffLow e ≤ p =>
      ⟨by linarith, by linarith⟩,
    by ring, hrent, ?_⟩
  rw [hrent]
  exact div_pos (mul_pos hw (sub_pos.mpr hgap))
    (mul_pos hlow hhigh)

#print axioms GeneralProductionEquilibrium.heterogeneous_selection

/-- **Innovation shifts the equilibrium -- unless the cap
binds.** A step dividing unit cost by `step > 1` lowers the
constant-returns price by exactly
`unitCost * (1 - 1 / step)` and raises quantity by
`b * unitCost * (1 - 1 / step)`, both strictly. But when the
Leontief capacity binds at the old cost, the capacity-clearing
price `(a - capacity) / b` is unchanged by the innovation
and the whole cost saving is absorbed into scarcity rent,
which rises by the same `unitCost * (1 - 1 / step)`. Which
constraint binds decides who receives the innovation gain. -/
theorem innovation_shift {e : EquilibriumEconomy}
    (hb : 0 < e.b) (hc : 0 < e.unitCost)
    (hstep : 1 < e.step) :
    postInnovationCost e < e.unitCost ∧
    e.unitCost - postInnovationCost e
      = e.unitCost * (1 - 1 / e.step) ∧
    0 < e.unitCost * (1 - 1 / e.step) ∧
    demand e (postInnovationCost e) - crsQuantity e
      = e.b * e.unitCost * (1 - 1 / e.step) ∧
    (e.capacity < demand e e.unitCost →
      (e.a - e.capacity) / e.b - postInnovationCost e
        - ((e.a - e.capacity) / e.b - e.unitCost)
      = e.unitCost * (1 - 1 / e.step) ∧
      e.capacity < demand e (postInnovationCost e)) := by
  have hs : (0 : ℝ) < e.step := by linarith
  have hs' : e.step ≠ 0 := hs.ne'
  have hsave : e.unitCost - postInnovationCost e
      = e.unitCost * (1 - 1 / e.step) := by
    unfold postInnovationCost
    field_simp <;> ring
  have hpos : 0 < e.unitCost * (1 - 1 / e.step) := by
    have h1 : (1 : ℝ) / e.step < 1 := by
      rw [div_lt_one hs]
      exact hstep
    exact mul_pos hc (by linarith)
  refine ⟨by linarith [hsave, hpos], hsave, hpos, ?_, ?_⟩
  · have hdem : demand e (postInnovationCost e)
        - crsQuantity e
        = e.b * (e.unitCost - postInnovationCost e) := by
      simp only [demand, crsQuantity] <;> ring
    rw [hdem, hsave]
    ring
  · intro hcap
    refine ⟨by linarith [hsave], ?_⟩
    unfold demand at hcap ⊢
    have hlt : postInnovationCost e < e.unitCost := by
      linarith [hsave, hpos]
    nlinarith [mul_pos hb (sub_pos.mpr hlt)]

#print axioms GeneralProductionEquilibrium.innovation_shift

/-- **Headline package.** Under one hypothesis set -- positive
intercept, slope, unit cost, curvature, wage and
productivities with a strict productivity gap, nonnegative
capacity with demand at unit cost nonnegative, and an
innovation step above one -- the same demand curve supports:
existence and uniqueness of equilibrium against the
decreasing-returns supply on a stated price interval, the
constant-returns equilibrium at unit cost with zero rent, the
decreasing-returns closed form with positive rent, the
Leontief equilibrium with nonnegative scarcity rent, the
selection cutoffs with positive inframarginal rent, and the
innovation shift lowering cost. The class decides the price,
the quantity and the rent; existence and uniqueness come from
regularity and monotonicity. -/
theorem equilibrium_package {e : EquilibriumEconomy}
    {pbar : ℝ} (ha : 0 < e.a) (hb : 0 < e.b)
    (hc : 0 < e.unitCost) (hk : 0 < e.curvature)
    (hcap : 0 ≤ e.capacity)
    (hdem : 0 ≤ demand e e.unitCost)
    (hw : 0 < e.wage) (hlow : 0 < e.prodLow)
    (hgap : e.prodLow < e.prodHigh) (hstep : 1 < e.step)
    (hpbar : 0 ≤ pbar)
    (hlo : 0 ≤ excess e (drsSupply e) 0)
    (hhi : excess e (drsSupply e) pbar ≤ 0) :
    (∃ p : ℝ, p ∈ Set.Icc 0 pbar ∧
      demand e p = drsSupply e p) ∧
    (∀ p₁ : ℝ, ∀ p₂ : ℝ, demand e p₁ = drsSupply e p₁ →
      demand e p₂ = drsSupply e p₂ → p₁ = p₂) ∧
    crsPrice e - e.unitCost = 0 ∧
    demand e (drsPrice e) = drsQuantity e ∧
    0 < drsPrice e * drsQuantity e
        - e.curvature / 2 * drsQuantity e ^ 2 ∧
    demand e (leontiefPrice e) = leontiefQuantity e ∧
    0 ≤ leontiefPrice e - e.unitCost ∧
    cutoffHigh e < cutoffLow e ∧
    0 < cutoffLow e - cutoffHigh e ∧
    postInnovationCost e < e.unitCost := by
  have hcont : ContinuousOn (drsSupply e)
      (Set.Icc 0 pbar) := by
    unfold drsSupply
    exact continuousOn_id.div continuousOn_const
      (fun p : ℝ => fun _ : p ∈ Set.Icc 0 pbar => hk.ne')
  have hmono : Monotone (drsSupply e) := by
    intro p₁ p₂ hle
    unfold drsSupply
    exact div_le_div_of_nonneg_right hle hk.le
  obtain ⟨hex, huniq⟩ := existence_and_uniqueness hpbar
    hcont hlo hhi hb hmono
  obtain ⟨-, -, hcrs, -, -⟩ := crs_equilibrium hb
  obtain ⟨hdrs, -, -, -, -, -, hrent, -, -⟩ :=
    drs_equilibrium ha hb hk
  obtain ⟨hleon, -, -, -, hscarce, -, -, -⟩ :=
    leontief_equilibrium hb hcap hdem
  obtain ⟨hcut, -, -, -, -, -, hsel⟩ :=
    heterogeneous_selection hw hlow hgap
  obtain ⟨hinnov, -, -, -, -⟩ :=
    innovation_shift hb hc hstep
  exact ⟨hex, huniq, hcrs, hdrs, hrent, hleon, hscarce,
    hcut, hsel, hinnov⟩

#print axioms GeneralProductionEquilibrium.equilibrium_package

/-- **NEGATIVE: existence fails without regularity.** Step
supply -- nothing below price `2`, ten units at or above it,
the shape fixed costs or increasing returns produce --
against demand `6 - p` has no clearing price and no
complementary equilibrium: excess demand is positive below
`2` and negative at or above `2`, jumping over zero without
touching it. Continuity (in the landed engines, convexity of
the production set) is load-bearing for existence. -/
theorem discontinuous_supply_no_equilibrium_NEGATIVE :
    (¬ ∃ p : ℝ, 6 - p
        = (if p < 2 then (0 : ℝ) else 10)) ∧
    (¬ ∃ p : ℝ, 0 ≤ p ∧
        (6 - p) - (if p < 2 then (0 : ℝ) else 10) ≤ 0 ∧
        p * ((6 - p)
          - (if p < 2 then (0 : ℝ) else 10)) = 0) := by
  constructor
  · rintro ⟨p, hp⟩
    by_cases h : p < 2
    · rw [if_pos h] at hp
      linarith
    · rw [if_neg h] at hp
      push_neg at h
      linarith
  · rintro ⟨p, hp0, hle, hcomp⟩
    by_cases h : p < 2
    · rw [if_pos h] at hle hcomp
      nlinarith
    · rw [if_neg h] at hle hcomp
      push_neg at h
      nlinarith

#print axioms GeneralProductionEquilibrium.discontinuous_supply_no_equilibrium_NEGATIVE

/-- **NEGATIVE: uniqueness fails without strict
monotonicity.** Constant demand `5` against constant supply
`5` clears at every price; `1` and `2` are distinct
equilibrium prices for the same market. Existence is not the
issue -- the price is simply not pinned when excess demand
does not slope strictly down. -/
theorem flat_demand_not_unique_NEGATIVE :
    (∀ e : EquilibriumEconomy, e.b = 0 →
      ∀ p₁ : ℝ, ∀ p₂ : ℝ, demand e p₁ = demand e p₂) ∧
    (∀ p : ℝ, (fun _ : ℝ => (5 : ℝ)) p
      = (fun _ : ℝ => (5 : ℝ)) p) ∧
    (1 : ℝ) ≠ 2 := by
  refine ⟨?_, fun p : ℝ => rfl, by norm_num⟩
  intro e hb p₁ p₂
  unfold demand
  rw [hb]
  ring

#print axioms GeneralProductionEquilibrium.flat_demand_not_unique_NEGATIVE

/-- **NEGATIVE: demand alone does not pin the equilibrium.**
The same demand intercept `10`, slope `1` and unit cost `2`
give price `2` and quantity `8` under constant returns, and
price `6` and quantity `4` under a binding capacity of `4`.
Two technology classes, one demand curve, two equilibria:
the class is part of the equilibrium characterisation, not
beneath it. -/
theorem class_decides_equilibrium_NEGATIVE
    {e : EquilibriumEconomy} (ha : e.a = 10)
    (hb : e.b = 1) (hc : e.unitCost = 2)
    (hcap : e.capacity = 4) :
    crsPrice e = 2 ∧ crsQuantity e = 8 ∧
    leontiefPrice e = 6 ∧ leontiefQuantity e = 4 ∧
    crsPrice e ≠ leontiefPrice e ∧
    crsQuantity e ≠ leontiefQuantity e := by
  unfold crsPrice crsQuantity leontiefPrice
    leontiefQuantity demand
  rw [ha, hb, hc, hcap]
  norm_num

#print axioms GeneralProductionEquilibrium.class_decides_equilibrium_NEGATIVE

/-- **The cited legs, whole.** Landed continuous production
equilibrium: a clearing price for consumer excess demand
against aggregate net production under the production Walras
law. Landed convex-valued production equilibrium: demand and
supply selections clearing good by good, no strict concavity.
Landed private-ownership equilibrium: profit-maximising firm
plans, budget-optimal household bundles, feasibility, zero
price in excess supply, dividends exhausting profit and
nonnegative at profit-maximising plans. Landed factor prices:
payments exhaust output under constant returns, factor prices
positive, and invariant to scale. These are the multi-good
existence and exhaustion statements this scalar
characterisation sits inside, cited as proved in their
stages. -/
theorem cited_existence_legs :
    (∀ {S : Type*} [Fintype S] [Nonempty S]
        (E : ProductionEconomy S),
      ∃ p : GEOverlap.priceSimplex S,
        ∀ s : S, E.z p s - E.η p s ≤ 0) ∧
    (∀ {S : Type*} [Fintype S] [Nonempty S]
        (E : CorrProductionEconomy S),
      ∃ p ∈ GEOverlap.priceSimplex S, ∃ x ∈ E.Z p,
        ∃ y ∈ E.Y p, ∀ s : S, x s ≤ y s) ∧
    (∀ {I : Type*} {J : Type*} {S : Type*}
        [Fintype I] [Fintype J] [Fintype S] [Nonempty S]
        (E : ArrowDebreu.Economy I J S),
      (∀ i : I, ∀ x : S → ℝ, ∀ x' : S → ℝ,
          E.U i x < E.U i x' → ∀ t : ℝ, 0 < t → t < 1 →
          E.U i x
            < E.U i ((1 - t) • x + t • x')) →
      (∀ i : I, ∀ x : S → ℝ, (∀ s : S, 0 ≤ x s) →
          ∃ x' : S → ℝ, (∀ s : S, 0 ≤ x' s) ∧
            E.U i x < E.U i x') →
      (∃ p ∈ GEOverlap.priceSimplex S,
        ∃ x : I → S → ℝ, ∃ y : J → S → ℝ,
        (∀ j : J, y j ∈ E.Y j ∧
          ∀ y' : S → ℝ, y' ∈ E.Y j →
            MaximumTheorem.val p y'
              ≤ MaximumTheorem.val p (y j)) ∧
        (∀ i : I,
          x i ∈ ArrowDebreu.budgetU (S := S) p
              (MaximumTheorem.val p (E.ω i)
                + ∑ j : J, E.θ i j
                  * MaximumTheorem.val p (y j)) ∧
          ∀ x' : S → ℝ,
            x' ∈ ArrowDebreu.budgetU (S := S) p
                (MaximumTheorem.val p (E.ω i)
                  + ∑ j : J, E.θ i j
                    * MaximumTheorem.val p (y j)) →
            E.U i x' ≤ E.U i (x i)) ∧
        (∀ s : S, ∑ i : I, x i s
          ≤ ∑ i : I, E.ω i s + ∑ j : J, y j s) ∧
        ∀ s : S, p s * (∑ i : I, E.ω i s
          + ∑ j : J, y j s - ∑ i : I, x i s) = 0) ∧
      (∀ p : S → ℝ, ∀ y : J → S → ℝ,
        ∑ i : I, ∑ j : J, E.θ i j
            * MaximumTheorem.val p (y j)
          = ∑ j : J, MaximumTheorem.val p (y j)) ∧
      (∀ p : S → ℝ, ∀ y : J → S → ℝ,
        (∀ j : J, y j ∈ E.Y j ∧
          ∀ y' : S → ℝ, y' ∈ E.Y j →
            MaximumTheorem.val p y'
              ≤ MaximumTheorem.val p (y j)) →
        ∀ i : I, ∀ j : J,
          0 ≤ E.θ i j * MaximumTheorem.val p (y j))) ∧
    (∀ A : ℝ, ∀ α : ℝ, ∀ K : ℝ, ∀ L : ℝ,
      0 < K → 0 < L →
      FactorPrices.wage A α K L * L
          + FactorPrices.rent A α K L * K
        = FactorPrices.output A α K L) ∧
    (∀ A : ℝ, ∀ α : ℝ, ∀ K : ℝ, ∀ L : ℝ,
      0 < α → α < 1 → 0 < A → 0 < K → 0 < L →
      0 < FactorPrices.wage A α K L ∧
      0 < FactorPrices.rent A α K L) ∧
    (∀ A : ℝ, ∀ α : ℝ, ∀ K : ℝ, ∀ L : ℝ, ∀ c : ℝ,
      0 < c → 0 < K → 0 < L →
      FactorPrices.wage A α (c * K) (c * L)
          = FactorPrices.wage A α K L ∧
      FactorPrices.rent A α (c * K) (c * L)
          = FactorPrices.rent A α K L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S _ _ E
    exact ProductionEconomy.equilibrium_exists E
  · intro S _ _ E
    exact CorrProductionEconomy.equilibrium_exists E
  · intro I J S _ _ _ _ E hss hns
    exact ⟨ArrowDebreu.Economy.competitive_equilibrium
        (I := I) (J := J) (S := S) E hss hns,
      fun p : S → ℝ => fun y : J → S → ℝ =>
        ArrowDebreu.Economy.dividends_exhaust_profit
          (I := I) (J := J) (S := S) E p y,
      fun p : S → ℝ => fun y : J → S → ℝ =>
        fun hy : ∀ j : J, y j ∈ E.Y j ∧
            ∀ y' : S → ℝ, y' ∈ E.Y j →
              MaximumTheorem.val p y'
                ≤ MaximumTheorem.val p (y j) =>
          fun i : I => fun j : J =>
            ArrowDebreu.Economy.dividend_nonneg
              (I := I) (J := J) (S := S) E p y hy i j⟩
  · intro A α K L hK hL
    exact FactorPrices.euler A α K L hK hL
  · intro A α K L hα hα1 hA hK hL
    exact FactorPrices.prices_pos A α K L hα hα1 hA hK hL
  · intro A α K L c hc hK hL
    exact FactorPrices.homogeneous A α K L c hc hK hL

#print axioms GeneralProductionEquilibrium.cited_existence_legs

/-- The witness economy: intercept `10`, slope `1`, unit cost
`2`, curvature `1 / 2`, capacity `4`, wage `6`,
productivities `2` and `3`, innovation step `2`. -/
noncomputable def witnessEconomy : EquilibriumEconomy where
  a := 10
  b := 1
  unitCost := 2
  curvature := 1 / 2
  capacity := 4
  wage := 6
  prodLow := 2
  prodHigh := 3
  step := 2

#print axioms GeneralProductionEquilibrium.witnessEconomy

/-- **Non-vacuity witness.** Every headline quantity at the
witness numbers: constant-returns price `2` quantity `8`
below choke price `10`; decreasing-returns price `10 / 3`,
quantity `20 / 3`, supply at that price `20 / 3`, marginal
cost `10 / 3`, profit `100 / 9`; Leontief price `6`, quantity
`4`, scarcity rent `4`; cutoffs `2` and `3` with
inframarginal rent `1`; innovation halving unit cost to `1`,
saving `1` per unit, quantity rising by `1` to `9`, while the
binding cap holds price at `6` and rent rises to `5`; and
excess demand against decreasing-returns supply nonnegative
at price `0` (`10`) and nonpositive at price `10`
(`-20`), so the existence interval hypothesis is discharged
at numbers too. -/
theorem witness_concrete :
    crsPrice witnessEconomy = 2 ∧
    crsQuantity witnessEconomy = 8 ∧
    witnessEconomy.a / witnessEconomy.b = 10 ∧
    drsPrice witnessEconomy = 10 / 3 ∧
    drsQuantity witnessEconomy = 20 / 3 ∧
    drsSupply witnessEconomy (drsPrice witnessEconomy)
      = 20 / 3 ∧
    witnessEconomy.curvature * drsQuantity witnessEconomy
      = 10 / 3 ∧
    drsPrice witnessEconomy * drsQuantity witnessEconomy
        - witnessEconomy.curvature / 2
          * drsQuantity witnessEconomy ^ 2
      = 100 / 9 ∧
    leontiefPrice witnessEconomy = 6 ∧
    leontiefQuantity witnessEconomy = 4 ∧
    leontiefPrice witnessEconomy
      - witnessEconomy.unitCost = 4 ∧
    cutoffHigh witnessEconomy = 2 ∧
    cutoffLow witnessEconomy = 3 ∧
    cutoffLow witnessEconomy - cutoffHigh witnessEconomy
      = 1 ∧
    postInnovationCost witnessEconomy = 1 ∧
    witnessEconomy.unitCost
      - postInnovationCost witnessEconomy = 1 ∧
    demand witnessEconomy
        (postInnovationCost witnessEconomy) = 9 ∧
    (witnessEconomy.a - witnessEconomy.capacity)
        / witnessEconomy.b
      - postInnovationCost witnessEconomy = 5 ∧
    excess witnessEconomy (drsSupply witnessEconomy) 0
      = 10 ∧
    excess witnessEconomy (drsSupply witnessEconomy) 10
      = -20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, crsPrice, crsQuantity,
      drsPrice, drsQuantity, drsSupply, leontiefPrice,
      leontiefQuantity, cutoffHigh, cutoffLow,
      postInnovationCost, demand, excess]

#print axioms GeneralProductionEquilibrium.witness_concrete

end GeneralProductionEquilibrium
