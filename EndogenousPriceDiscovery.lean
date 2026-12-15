/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeOperatorEntryExit

/-!
# Endogenous price discovery (Stage 1388)

Roadmap 1367--1416, Milestone 15 (1387--1391), Stage 1388: price formation and
adjustment under decentralised supply and demand. The landed base already has entry
lowering a full-regime clearing price and possibly destroying incumbent viability
(`ComputeOperatorEntryExit.entry_lowers_price`,
`ComputeOperatorEntryExit.entry_can_cause_exit`, Stage 1157), dynamic operator market
clearing in which price cannot create capacity (Stage 1155, prose-cited), and Lyapunov
stability of continuous price adjustment under Walras' law and the weak axiom
(`TatonnementStability`, prose-cited). What no landed stage states is the scalar
discovery mechanism itself: how a price is formed from decentralised demand and supply
schedules with no central allocator, how excess demand or supply moves it, exactly when
that adjustment converges, overshoots or explodes, what bid--ask quotes and a
transaction wedge do to the discovered price, and where a capacity cap forces rationing
above the clearing price. Neighbouring Milestone 15 stages are prose-cited only, not
imported.

A `PriceMarket` has a demand intercept and slope (demand `A - b * p`), a supply base
and slope (supply `s0 + d * p`), an adjustment speed `kappa` for excess-demand price
revision, a buyer value and seller cost for the gains from trade, decentralised bid and
ask quotes, a capacity cap on traded quantity, and a per-unit transaction wedge between
the price buyers pay and the price sellers receive. No field is a price set by anyone:
every price below is derived from the schedules, the quotes or the revision rule.

**Results.**

* `clearing_existence_uniqueness`: at positive slopes the clearing price
  `(A - s0) / (b + d)` makes excess demand zero, demand and supply both equal the
  clearing quantity `(d * A + b * s0) / (b + d)`, and it is the unique price doing so.
  The clearing price is positive exactly when `s0 < A`; the clearing quantity is
  positive exactly when `0 < d * A + b * s0`. Formation is solving, not decree.
* `excess_sign_and_monotonicity`: demand falls strictly in price, supply rises
  strictly, excess demand falls strictly and factorises as `(b + d) * (p* - p)`:
  shortage exactly below the clearing price, surplus exactly above it. The sign of
  excess demand is a complete decentralised signal of which side of clearing the
  current price sits on.
* `comparative_statics_shifts`: a demand-intercept increase of `Delta` raises the
  clearing price by `Delta / (b + d)` and quantity by `d * Delta / (b + d)`; a
  supply-base increase (entry, capacity coming online) lowers the price by
  `Delta / (b + d)` and raises quantity by `b * Delta / (b + d)`. Price moves are
  shared between the two sides in proportion to the other side's slope.
* `tatonnement_dynamics`: one revision `p + kappa * excess p` scales the gap to the
  clearing price by exactly `1 - kappa * (b + d)`, and `n` revisions by its `n`-th
  power. For `0 < kappa * (b + d) < 1` the gap shrinks in absolute value with no
  overshoot; at `kappa * (b + d) = 1` clearing is reached in one step; between `1`
  and `2` the revision overshoots to the other side while still shrinking.
* `quotes_and_gains_split`: bid--ask spread and midpoint, the midpoint inside the
  quotes; buyer and seller surplus at any trade price sum to the gains `v - c`, both
  are non-negative exactly for prices between cost and value, such a price exists
  exactly when `c <= v`, and the value--cost midpoint splits the gains equally.
  Decentralised quotes discover a split of gains; they do not create the gains.
* `capacity_rationing`: traded quantity is the short side, shortage minus surplus is
  excess demand and at most one of them is positive; capped trade never exceeds
  capacity or demand; the rationing price `(A - cap) / b` makes demand exactly the
  capacity and sits above the clearing price by `(q* - cap) / b` when capacity binds.
  A binding cap is cleared by a higher price, not by the unconstrained price.
* `wedge_incidence`: with a per-unit wedge the seller price, buyer price and traded
  quantity are exact; quantity falls by `b * d * tau / (b + d)`, the buyer price rises
  by `d * tau / (b + d)` and the seller price falls by `b * tau / (b + d)` relative
  to the unwedged clearing price, and wedge revenue is `tau` times wedged quantity.
  Incidence is split by relative slopes, whoever is nominally charged.
* `endogenous_price_discovery` (headline, Milestone 15 package): unique clearing,
  the shortage/surplus sign signal, contracting no-overshoot adjustment, the gains
  split, the binding-capacity rationing premium and wedge incidence in one tuple --
  coordination by price signal alone, with no central allocator in the model.
* `adjustment_instability_NEGATIVE` (NEGATIVE): at `kappa * (b + d) = 2` revision
  flips the gap at unchanged magnitude and never reaches clearing from off it; above
  `2` the gap strictly grows; at `kappa = 0` the price never moves despite nonzero
  excess demand. Decentralised adjustment does not discover the clearing price at
  arbitrary speed -- too fast is as fatal as not adjusting at all.
* `clearing_not_viable_NEGATIVE` (NEGATIVE): positive slopes do not make clearing
  viable -- explicit markets clear at a positive price with negative quantity, and at
  a negative price with positive quantity. The algebra of clearing is not a viability
  theorem; positivity of price and quantity are separate conditions.
* `price_alone_not_quantity_NEGATIVE` (NEGATIVE): two explicit markets share the
  clearing price `20` with clearing quantities `80` and `40`. The discovered price
  alone does not pin down quantity, scale or gains; a price signal is not a complete
  description of the allocation it coordinates.
* `cited_price_discovery_legs`: landed legs cited whole --
  `ComputeOperatorEntryExit.entry_lowers_price`,
  `ComputeOperatorEntryExit.entry_can_cause_exit` (1157).
* `witness_concrete`: demand intercept `120`, slopes `2` and `3`, supply base `20`,
  adjustment speed `1 / 10`, value `50`, cost `30`, bid `38`, ask `42`, capacity `70`,
  wedge `5`: clearing price `20`, quantity `80`, excess `50` at price `10`, revision
  `10` to `15` to `35 / 2`, spread `4`, midpoint `40`, surpluses `10` and `10`,
  rationing price `25`, wedge seller price `18`, buyer price `23`, wedged quantity
  `74`, wedge revenue `370`.

**Supplied:** demand intercept and slope, supply base and slope, adjustment speed,
buyer value, seller cost, bid and ask quotes, capacity, transaction wedge, and the
linear schedule forms themselves.
**Derived:** the clearing price and quantity with uniqueness and positivity
thresholds, the excess-demand factorisation and sign signal, shift comparative
statics, the exact revision gap dynamics with its stability thresholds, spread and
midpoint, the gains split and its feasibility condition, short-side trade with
shortage/surplus decomposition, the rationing price and premium, wedge quantity and
incidence, and all three NEGATIVEs.

**Built on.** `ComputeOperatorEntryExit` (1157: entry lowering the full-regime price,
entry destroying incumbent viability), cited as proved there, not re-derived.
`DynamicOperatorMarketClearing` (1155: price cannot create capacity) and
`TatonnementStability` (continuous adjustment stability under Walras' law) are
prose-cited only, not imported; neighbouring Milestone 15 stages likewise.

**Status: PARTIAL.** The scalar linear market is complete as stated: one good, linear
schedules, one revision rule, quotes, a cap and a wedge. Not yet joined: many goods
with cross-price effects and a general existence theorem, nonlinear schedules and
income effects, strategic quote-setting and private information (1389), coalition
formation and entry as a game (1390), the planner-equivalence question (1391),
inventories and intertemporal arbitrage, nominal price-level determination (1380),
and any join to landed general equilibrium beyond citation.

**Not claimed.** No claim that decentralised adjustment reaches clearing in any real
market, at any speed, or from any starting price -- the NEGATIVE proves speeds at
which it provably does not in this class; no claim the clearing price is fair,
efficient or welfare-maximising beyond the gains-split accounting stated; no claim
quotes reflect value or cost; no number about any real economy, market or good.
-/

namespace EndogenousPriceDiscovery

noncomputable section

/-- A decentralised scalar market: linear demand and supply schedules, an
excess-demand price revision speed, value and cost behind the gains from trade,
bid and ask quotes, a capacity cap and a transaction wedge. Each field on its
own line with its own type. -/
structure PriceMarket where
  demandIntercept : ℝ
  demandSlope : ℝ
  supplyBase : ℝ
  supplySlope : ℝ
  adjustmentSpeed : ℝ
  buyerValue : ℝ
  sellerCost : ℝ
  bid : ℝ
  ask : ℝ
  capacity : ℝ
  wedge : ℝ

#print axioms EndogenousPriceDiscovery.PriceMarket

/-- Quantity demanded at price `p`: intercept less slope times price. -/
def demand (m : PriceMarket) (p : ℝ) : ℝ :=
  m.demandIntercept - m.demandSlope * p

#print axioms EndogenousPriceDiscovery.demand

/-- Quantity supplied at price `p`: base plus slope times price. -/
def supply (m : PriceMarket) (p : ℝ) : ℝ :=
  m.supplyBase + m.supplySlope * p

#print axioms EndogenousPriceDiscovery.supply

/-- Excess demand at price `p`: demand less supply. Positive is shortage,
negative is surplus. -/
def excess (m : PriceMarket) (p : ℝ) : ℝ :=
  demand m p - supply m p

#print axioms EndogenousPriceDiscovery.excess

/-- The clearing price formed by the two schedules. -/
noncomputable def clearingPrice (m : PriceMarket) : ℝ :=
  (m.demandIntercept - m.supplyBase) / (m.demandSlope + m.supplySlope)

#print axioms EndogenousPriceDiscovery.clearingPrice

/-- The clearing quantity formed by the two schedules. -/
noncomputable def clearingQty (m : PriceMarket) : ℝ :=
  (m.supplySlope * m.demandIntercept + m.demandSlope * m.supplyBase)
    / (m.demandSlope + m.supplySlope)

#print axioms EndogenousPriceDiscovery.clearingQty

/-- One decentralised price revision: move price by the adjustment speed
times current excess demand. No allocator sets the new price; the shortage
or surplus signal does. -/
def nextPrice (m : PriceMarket) (p : ℝ) : ℝ :=
  p + m.adjustmentSpeed * excess m p

#print axioms EndogenousPriceDiscovery.nextPrice

/-- Iterated price revision from a starting price. -/
def priceIter (m : PriceMarket) (p0 : ℝ) : ℕ → ℝ
  | 0 => p0
  | n + 1 => nextPrice m (priceIter m p0 n)

#print axioms EndogenousPriceDiscovery.priceIter

/-- Bid--ask spread of the decentralised quotes. -/
def spread (m : PriceMarket) : ℝ :=
  m.ask - m.bid

#print axioms EndogenousPriceDiscovery.spread

/-- Midpoint of the bid and ask quotes. -/
noncomputable def midpoint (m : PriceMarket) : ℝ :=
  (m.bid + m.ask) / 2

#print axioms EndogenousPriceDiscovery.midpoint

/-- Buyer surplus at trade price `p`: value less price. -/
def buyerSurplus (m : PriceMarket) (p : ℝ) : ℝ :=
  m.buyerValue - p

#print axioms EndogenousPriceDiscovery.buyerSurplus

/-- Seller surplus at trade price `p`: price less cost. -/
def sellerSurplus (m : PriceMarket) (p : ℝ) : ℝ :=
  p - m.sellerCost

#print axioms EndogenousPriceDiscovery.sellerSurplus

/-- Traded quantity at price `p`: the short side of the market. -/
def tradedQty (m : PriceMarket) (p : ℝ) : ℝ :=
  min (demand m p) (supply m p)

#print axioms EndogenousPriceDiscovery.tradedQty

/-- Shortage at price `p`: positive part of excess demand. -/
def shortage (m : PriceMarket) (p : ℝ) : ℝ :=
  max (excess m p) 0

#print axioms EndogenousPriceDiscovery.shortage

/-- Surplus quantity at price `p`: positive part of excess supply. -/
def surplusQty (m : PriceMarket) (p : ℝ) : ℝ :=
  max (-excess m p) 0

#print axioms EndogenousPriceDiscovery.surplusQty

/-- Traded quantity under the capacity cap: demand or capacity, whichever
is smaller. -/
def cappedTraded (m : PriceMarket) (p : ℝ) : ℝ :=
  min (demand m p) m.capacity

#print axioms EndogenousPriceDiscovery.cappedTraded

/-- The price rationing demand down to capacity. -/
noncomputable def rationingPrice (m : PriceMarket) : ℝ :=
  (m.demandIntercept - m.capacity) / m.demandSlope

#print axioms EndogenousPriceDiscovery.rationingPrice

/-- Seller-received price when buyers pay the wedge on top: demand at the
buyer price equals supply at this price. -/
noncomputable def wedgeSellerPrice (m : PriceMarket) : ℝ :=
  (m.demandIntercept - m.supplyBase - m.demandSlope * m.wedge)
    / (m.demandSlope + m.supplySlope)

#print axioms EndogenousPriceDiscovery.wedgeSellerPrice

/-- Buyer-paid price under the wedge: seller price plus wedge. -/
noncomputable def wedgeBuyerPrice (m : PriceMarket) : ℝ :=
  wedgeSellerPrice m + m.wedge

#print axioms EndogenousPriceDiscovery.wedgeBuyerPrice

/-- Quantity traded under the wedge: demand at the buyer price. -/
noncomputable def wedgeQty (m : PriceMarket) : ℝ :=
  demand m (wedgeBuyerPrice m)

#print axioms EndogenousPriceDiscovery.wedgeQty

/-- **Clearing existence, uniqueness and positivity thresholds.** At
positive slopes the formed price clears the market at the formed quantity,
no other price clears, and positivity of price and of quantity are exact
separate conditions on the schedules. -/
theorem clearing_existence_uniqueness (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) :
    excess m (clearingPrice m) = 0 ∧
    demand m (clearingPrice m) = clearingQty m ∧
    supply m (clearingPrice m) = clearingQty m ∧
    (∀ p : ℝ, excess m p = 0 → p = clearingPrice m) ∧
    (0 < clearingPrice m ↔ m.supplyBase < m.demandIntercept) ∧
    (0 < clearingQty m ↔
      0 < m.supplySlope * m.demandIntercept
        + m.demandSlope * m.supplyBase) := by
  have hS : (0 : ℝ) < m.demandSlope + m.supplySlope := by linarith
  have hS' : m.demandSlope + m.supplySlope ≠ 0 := ne_of_gt hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold excess demand supply clearingPrice
    field_simp
    ring
  · unfold demand clearingPrice clearingQty
    field_simp
    ring
  · unfold supply clearingPrice clearingQty
    field_simp
    ring
  · intro p hp
    unfold excess at hp
    unfold demand supply at hp
    unfold clearingPrice
    rw [eq_div_iff hS']
    linarith [hp]
  · unfold clearingPrice
    rw [div_pos_iff_of_pos_right hS]
    constructor <;> intro h <;> linarith
  · unfold clearingQty
    exact div_pos_iff_of_pos_right hS

#print axioms EndogenousPriceDiscovery.clearing_existence_uniqueness

/-- **The excess-demand sign signal.** Demand falls and supply rises
strictly in price; excess demand factorises through the gap to the clearing
price, so shortage holds exactly below clearing and surplus exactly above.
The sign of the decentralised signal locates the price. -/
theorem excess_sign_and_monotonicity (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) :
    (∀ p q : ℝ, p < q → demand m q < demand m p) ∧
    (∀ p q : ℝ, p < q → supply m p < supply m q) ∧
    (∀ p q : ℝ, p < q → excess m q < excess m p) ∧
    (∀ p : ℝ, excess m p
      = (m.demandSlope + m.supplySlope) * (clearingPrice m - p)) ∧
    (∀ p : ℝ, 0 < excess m p ↔ p < clearingPrice m) ∧
    (∀ p : ℝ, excess m p < 0 ↔ clearingPrice m < p) := by
  have hS : (0 : ℝ) < m.demandSlope + m.supplySlope := by linarith
  have hS' : m.demandSlope + m.supplySlope ≠ 0 := ne_of_gt hS
  have hfact : ∀ p : ℝ, excess m p
      = (m.demandSlope + m.supplySlope) * (clearingPrice m - p) := by
    intro p
    unfold excess demand supply clearingPrice
    field_simp
    ring
  refine ⟨?_, ?_, ?_, hfact, ?_, ?_⟩
  · intro p q hpq
    unfold demand
    nlinarith [mul_lt_mul_of_pos_left hpq hb]
  · intro p q hpq
    unfold supply
    nlinarith [mul_lt_mul_of_pos_left hpq hd]
  · intro p q hpq
    rw [hfact p, hfact q]
    nlinarith [mul_lt_mul_of_pos_left hpq hS]
  · intro p
    rw [hfact p, mul_pos_iff_of_pos_left hS]
    constructor <;> intro h <;> linarith
  · intro p
    rw [hfact p]
    constructor
    · intro h
      by_contra hle
      push_neg at hle
      have h1 : (0 : ℝ) ≤ (m.demandSlope + m.supplySlope)
          * (clearingPrice m - p) :=
        mul_nonneg (le_of_lt hS) (by linarith)
      linarith
    · intro h
      have h1 : (m.demandSlope + m.supplySlope) * (clearingPrice m - p) < 0 :=
        mul_neg_of_pos_of_neg hS (by linarith)
      exact h1

#print axioms EndogenousPriceDiscovery.excess_sign_and_monotonicity

/-- **Shift comparative statics.** A demand-intercept shift and a
supply-base shift (entry, new capacity) move the formed price and quantity
by exact amounts, shared between the sides in proportion to the other
side's slope. Entry lowers price in this scalar market as in Stage 1157. -/
theorem comparative_statics_shifts (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) (Δ : ℝ) :
    clearingPrice { m with demandIntercept := m.demandIntercept + Δ }
        - clearingPrice m
      = Δ / (m.demandSlope + m.supplySlope) ∧
    clearingQty { m with demandIntercept := m.demandIntercept + Δ }
        - clearingQty m
      = m.supplySlope * Δ / (m.demandSlope + m.supplySlope) ∧
    clearingPrice { m with supplyBase := m.supplyBase + Δ }
        - clearingPrice m
      = -(Δ / (m.demandSlope + m.supplySlope)) ∧
    clearingQty { m with supplyBase := m.supplyBase + Δ }
        - clearingQty m
      = m.demandSlope * Δ / (m.demandSlope + m.supplySlope) ∧
    (0 < Δ → clearingPrice m
      < clearingPrice { m with demandIntercept := m.demandIntercept + Δ }) ∧
    (0 < Δ → clearingPrice { m with supplyBase := m.supplyBase + Δ }
      < clearingPrice m) := by
  have hS : (0 : ℝ) < m.demandSlope + m.supplySlope := by linarith
  have hS' : m.demandSlope + m.supplySlope ≠ 0 := ne_of_gt hS
  have e1 : clearingPrice { m with demandIntercept := m.demandIntercept + Δ }
        - clearingPrice m
      = Δ / (m.demandSlope + m.supplySlope) := by
    unfold clearingPrice
    field_simp
    ring
  have e3 : clearingPrice { m with supplyBase := m.supplyBase + Δ }
        - clearingPrice m
      = -(Δ / (m.demandSlope + m.supplySlope)) := by
    unfold clearingPrice
    field_simp
    ring
  refine ⟨e1, ?_, e3, ?_, ?_, ?_⟩
  · unfold clearingQty
    field_simp
    ring
  · unfold clearingQty
    field_simp
    ring
  · intro hΔ
    have hpos : (0 : ℝ) < Δ / (m.demandSlope + m.supplySlope) :=
      div_pos hΔ hS
    have e1' : clearingPrice
          { m with demandIntercept := m.demandIntercept + Δ }
        - clearingPrice m
        = Δ / (m.demandSlope + m.supplySlope) := e1
    linarith [e1', hpos]
  · intro hΔ
    have hpos : (0 : ℝ) < Δ / (m.demandSlope + m.supplySlope) :=
      div_pos hΔ hS
    have e3' : clearingPrice
          { m with supplyBase := m.supplyBase + Δ }
        - clearingPrice m
        = -(Δ / (m.demandSlope + m.supplySlope)) := e3
    linarith [e3', hpos]

#print axioms EndogenousPriceDiscovery.comparative_statics_shifts

/-- **Tatonnement dynamics with exact stability thresholds.** One revision
scales the gap to clearing by `1 - kappa * (b + d)`; iteration raises that
factor to the number of revisions. Inside the unit band the gap shrinks,
below one it shrinks without overshoot, at one clearing is reached in a
single step, and between one and two revision overshoots while shrinking. -/
theorem tatonnement_dynamics (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) :
    (∀ p : ℝ, nextPrice m p - clearingPrice m
      = (1 - m.adjustmentSpeed * (m.demandSlope + m.supplySlope))
        * (p - clearingPrice m)) ∧
    (∀ (p0 : ℝ) (n : ℕ), priceIter m p0 n - clearingPrice m
      = (1 - m.adjustmentSpeed * (m.demandSlope + m.supplySlope)) ^ n
        * (p0 - clearingPrice m)) ∧
    (∀ p : ℝ, 0 < m.adjustmentSpeed * (m.demandSlope + m.supplySlope) →
      m.adjustmentSpeed * (m.demandSlope + m.supplySlope) < 1 →
      p ≠ clearingPrice m →
      |nextPrice m p - clearingPrice m| < |p - clearingPrice m| ∧
      (p < clearingPrice m → p < nextPrice m p ∧
        nextPrice m p < clearingPrice m) ∧
      (clearingPrice m < p → clearingPrice m < nextPrice m p ∧
        nextPrice m p < p)) ∧
    (∀ p : ℝ, m.adjustmentSpeed * (m.demandSlope + m.supplySlope) = 1 →
      nextPrice m p = clearingPrice m) ∧
    (∀ p : ℝ, 1 < m.adjustmentSpeed * (m.demandSlope + m.supplySlope) →
      m.adjustmentSpeed * (m.demandSlope + m.supplySlope) < 2 →
      p ≠ clearingPrice m →
      |nextPrice m p - clearingPrice m| < |p - clearingPrice m| ∧
      (p < clearingPrice m → clearingPrice m < nextPrice m p) ∧
      (clearingPrice m < p → nextPrice m p < clearingPrice m)) := by
  have hS : (0 : ℝ) < m.demandSlope + m.supplySlope := by linarith
  have hS' : m.demandSlope + m.supplySlope ≠ 0 := ne_of_gt hS
  have hstep : ∀ p : ℝ, nextPrice m p - clearingPrice m
      = (1 - m.adjustmentSpeed * (m.demandSlope + m.supplySlope))
        * (p - clearingPrice m) := by
    intro p
    unfold nextPrice excess demand supply clearingPrice
    field_simp
    ring
  refine ⟨hstep, ?_, ?_, ?_, ?_⟩
  · intro p0 n
    induction n with
    | zero =>
      simp [priceIter]
    | succ k ih =>
      have h1 : priceIter m p0 (k + 1) - clearingPrice m
          = (1 - m.adjustmentSpeed * (m.demandSlope + m.supplySlope))
            * (priceIter m p0 k - clearingPrice m) := by
        show nextPrice m (priceIter m p0 k) - clearingPrice m = _
        exact hstep (priceIter m p0 k)
      rw [h1, ih, pow_succ]
      ring
  · intro p hk0 hk1 hp
    have hgap : (0 : ℝ) < |p - clearingPrice m| :=
      abs_pos.mpr (sub_ne_zero.mpr hp)
    have hfac : (0 : ℝ) < 1 - m.adjustmentSpeed
        * (m.demandSlope + m.supplySlope) := by linarith
    have hfac1 : 1 - m.adjustmentSpeed
        * (m.demandSlope + m.supplySlope) < 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep p, abs_mul, abs_of_pos hfac]
      exact mul_lt_of_lt_one_left hgap hfac1
    · intro hlt
      have hprod : (0 : ℝ) < (1 - m.adjustmentSpeed
            * (m.demandSlope + m.supplySlope))
          * (clearingPrice m - p) :=
        mul_pos hfac (by linarith)
      have hprod2 : (1 - m.adjustmentSpeed
            * (m.demandSlope + m.supplySlope))
          * (clearingPrice m - p) < clearingPrice m - p :=
        mul_lt_of_lt_one_left (by linarith) hfac1
      have hnext := hstep p
      constructor <;> nlinarith [hnext, hprod, hprod2]
    · intro hlt
      have hprod : (0 : ℝ) < (1 - m.adjustmentSpeed
            * (m.demandSlope + m.supplySlope))
          * (p - clearingPrice m) :=
        mul_pos hfac (by linarith)
      have hprod2 : (1 - m.adjustmentSpeed
            * (m.demandSlope + m.supplySlope))
          * (p - clearingPrice m) < p - clearingPrice m :=
        mul_lt_of_lt_one_left (by linarith) hfac1
      have hnext := hstep p
      constructor <;> nlinarith [hnext, hprod, hprod2]
  · intro p hk
    have hnext := hstep p
    rw [hk] at hnext
    linarith [hnext]
  · intro p hk1 hk2 hp
    have hgap : (0 : ℝ) < |p - clearingPrice m| :=
      abs_pos.mpr (sub_ne_zero.mpr hp)
    have hfac : (1 - m.adjustmentSpeed
        * (m.demandSlope + m.supplySlope)) < 0 := by linarith
    have hfacabs : |1 - m.adjustmentSpeed
        * (m.demandSlope + m.supplySlope)| < 1 := by
      rw [abs_of_neg hfac]
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hstep p, abs_mul]
      exact mul_lt_of_lt_one_left hgap hfacabs
    · intro hlt
      have hprod : (1 - m.adjustmentSpeed
            * (m.demandSlope + m.supplySlope))
          * (p - clearingPrice m) > 0 :=
        mul_pos_of_neg_of_neg hfac (by linarith)
      have hnext := hstep p
      linarith [hnext, hprod]
    · intro hlt
      have hprod : (1 - m.adjustmentSpeed
            * (m.demandSlope + m.supplySlope))
          * (p - clearingPrice m) < 0 :=
        mul_neg_of_neg_of_pos hfac (by linarith)
      have hnext := hstep p
      linarith [hnext, hprod]

#print axioms EndogenousPriceDiscovery.tatonnement_dynamics

/-- **Quotes and the gains split.** The midpoint lies inside ordered
quotes; surpluses at any trade price exhaust the gains from trade; mutual
non-negative surplus holds exactly between cost and value, so a mutually
acceptable price exists exactly when cost does not exceed value; the
value--cost midpoint splits gains equally. -/
theorem quotes_and_gains_split (m : PriceMarket) :
    spread m = m.ask - m.bid ∧
    (m.bid ≤ m.ask → m.bid ≤ midpoint m ∧ midpoint m ≤ m.ask ∧
      0 ≤ spread m) ∧
    (∀ p : ℝ, buyerSurplus m p + sellerSurplus m p
      = m.buyerValue - m.sellerCost) ∧
    (∀ p : ℝ, 0 ≤ buyerSurplus m p ∧ 0 ≤ sellerSurplus m p ↔
      m.sellerCost ≤ p ∧ p ≤ m.buyerValue) ∧
    ((∃ p : ℝ, 0 ≤ buyerSurplus m p ∧ 0 ≤ sellerSurplus m p) ↔
      m.sellerCost ≤ m.buyerValue) ∧
    buyerSurplus m ((m.buyerValue + m.sellerCost) / 2)
      = (m.buyerValue - m.sellerCost) / 2 ∧
    sellerSurplus m ((m.buyerValue + m.sellerCost) / 2)
      = (m.buyerValue - m.sellerCost) / 2 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    unfold midpoint spread
    constructor
    · linarith
    constructor <;> linarith
  · intro p
    unfold buyerSurplus sellerSurplus
    ring
  · intro p
    unfold buyerSurplus sellerSurplus
    constructor
    · intro h
      constructor <;> linarith [h.1, h.2]
    · intro h
      constructor <;> linarith [h.1, h.2]
  · constructor
    · intro h
      obtain ⟨p, hp1, hp2⟩ := h
      unfold buyerSurplus at hp1
      unfold sellerSurplus at hp2
      linarith
    · intro h
      exact ⟨m.sellerCost,
        by show (0 : ℝ) ≤ m.buyerValue - m.sellerCost; linarith,
        by show (0 : ℝ) ≤ m.sellerCost - m.sellerCost; linarith⟩
  · unfold buyerSurplus
    ring
  · unfold sellerSurplus
    ring

#print axioms EndogenousPriceDiscovery.quotes_and_gains_split

/-- **Capacity and rationing.** Trade is the short side; shortage and
surplus decompose excess demand with at most one positive; capped trade
respects capacity and demand; the rationing price makes demand exactly
capacity and exceeds the clearing price by the exact premium when capacity
binds. Price rations what quantity cannot supply. -/
theorem capacity_rationing (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) :
    (∀ p : ℝ, tradedQty m p ≤ demand m p ∧ tradedQty m p ≤ supply m p) ∧
    (∀ p : ℝ, p < clearingPrice m → tradedQty m p = supply m p ∧
      shortage m p = excess m p ∧ 0 < shortage m p ∧ surplusQty m p = 0) ∧
    (∀ p : ℝ, clearingPrice m < p → tradedQty m p = demand m p ∧
      surplusQty m p = -excess m p ∧ 0 < surplusQty m p ∧
      shortage m p = 0) ∧
    (∀ p : ℝ, shortage m p - surplusQty m p = excess m p ∧
      shortage m p * surplusQty m p = 0) ∧
    (∀ p : ℝ, cappedTraded m p ≤ m.capacity ∧
      cappedTraded m p ≤ demand m p) ∧
    demand m (rationingPrice m) = m.capacity ∧
    rationingPrice m - clearingPrice m
      = (clearingQty m - m.capacity) / m.demandSlope ∧
    (m.capacity < clearingQty m → clearingPrice m < rationingPrice m) := by
  have hS : (0 : ℝ) < m.demandSlope + m.supplySlope := by linarith
  have hS' : m.demandSlope + m.supplySlope ≠ 0 := ne_of_gt hS
  have hb' : m.demandSlope ≠ 0 := ne_of_gt hb
  have hsign := (excess_sign_and_monotonicity m hb hd).2.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    unfold tradedQty
    exact ⟨min_le_left _ _, min_le_right _ _⟩
  · intro p hp
    have hex : 0 < excess m p := (hsign.1 p).mpr hp
    have hds : supply m p < demand m p := by
      unfold excess at hex
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold tradedQty
      exact min_eq_right (le_of_lt hds)
    · unfold shortage
      exact max_eq_left (le_of_lt hex)
    · unfold shortage
      rw [max_eq_left (le_of_lt hex)]
      exact hex
    · unfold surplusQty
      exact max_eq_right (by linarith)
  · intro p hp
    have hex : excess m p < 0 := (hsign.2 p).mpr hp
    have hds : demand m p < supply m p := by
      unfold excess at hex
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold tradedQty
      exact min_eq_left (le_of_lt hds)
    · unfold surplusQty
      exact max_eq_left (by linarith)
    · unfold surplusQty
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ -excess m p)]
      linarith
    · unfold shortage
      exact max_eq_right (le_of_lt hex)
  · intro p
    unfold shortage surplusQty
    rcases le_total (excess m p) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ -excess m p)]
      constructor <;> ring
    · rw [max_eq_left h, max_eq_right (by linarith : -excess m p ≤ 0)]
      constructor <;> ring
  · intro p
    unfold cappedTraded
    exact ⟨min_le_right _ _, min_le_left _ _⟩
  · unfold demand rationingPrice
    field_simp
    ring
  · unfold rationingPrice clearingPrice clearingQty
    field_simp
    ring
  · intro hcap
    have hprem : (0 : ℝ) < (clearingQty m - m.capacity) / m.demandSlope :=
      div_pos (by linarith) hb
    have hdiff : rationingPrice m - clearingPrice m
        = (clearingQty m - m.capacity) / m.demandSlope := by
      unfold rationingPrice clearingPrice clearingQty
      field_simp
      ring
    linarith [hdiff, hprem]

#print axioms EndogenousPriceDiscovery.capacity_rationing

/-- **Wedge incidence.** A per-unit transaction wedge splits the buyer and
seller prices by exactly the wedge, clears demand at the buyer price
against supply at the seller price, reduces quantity by an exact amount,
and splits incidence between buyer and seller in proportion to the other
side's slope, whoever is nominally charged. -/
theorem wedge_incidence (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) :
    wedgeBuyerPrice m - wedgeSellerPrice m = m.wedge ∧
    demand m (wedgeBuyerPrice m) = supply m (wedgeSellerPrice m) ∧
    wedgeQty m = clearingQty m
      - m.demandSlope * m.supplySlope * m.wedge
        / (m.demandSlope + m.supplySlope) ∧
    wedgeBuyerPrice m - clearingPrice m
      = m.supplySlope * m.wedge / (m.demandSlope + m.supplySlope) ∧
    clearingPrice m - wedgeSellerPrice m
      = m.demandSlope * m.wedge / (m.demandSlope + m.supplySlope) ∧
    (0 < m.wedge → wedgeQty m < clearingQty m ∧
      wedgeSellerPrice m < clearingPrice m ∧
      clearingPrice m < wedgeBuyerPrice m) ∧
    m.wedge * wedgeQty m = m.wedge * clearingQty m
      - m.wedge * (m.demandSlope * m.supplySlope * m.wedge
        / (m.demandSlope + m.supplySlope)) := by
  have hS : (0 : ℝ) < m.demandSlope + m.supplySlope := by linarith
  have hS' : m.demandSlope + m.supplySlope ≠ 0 := ne_of_gt hS
  have hqty : wedgeQty m = clearingQty m
      - m.demandSlope * m.supplySlope * m.wedge
        / (m.demandSlope + m.supplySlope) := by
    unfold wedgeQty demand wedgeBuyerPrice wedgeSellerPrice clearingQty
    field_simp
    ring
  have hbuy : wedgeBuyerPrice m - clearingPrice m
      = m.supplySlope * m.wedge / (m.demandSlope + m.supplySlope) := by
    unfold wedgeBuyerPrice wedgeSellerPrice clearingPrice
    field_simp
    ring
  have hsell : clearingPrice m - wedgeSellerPrice m
      = m.demandSlope * m.wedge / (m.demandSlope + m.supplySlope) := by
    unfold wedgeSellerPrice clearingPrice
    field_simp
    ring
  refine ⟨?_, ?_, hqty, hbuy, hsell, ?_, ?_⟩
  · unfold wedgeBuyerPrice
    ring
  · unfold demand supply wedgeBuyerPrice wedgeSellerPrice
    field_simp
    ring
  · intro htau
    have h1 : (0 : ℝ) < m.demandSlope * m.supplySlope * m.wedge
        / (m.demandSlope + m.supplySlope) :=
      div_pos (by positivity) hS
    have h2 : (0 : ℝ) < m.supplySlope * m.wedge
        / (m.demandSlope + m.supplySlope) :=
      div_pos (mul_pos hd htau) hS
    have h3 : (0 : ℝ) < m.demandSlope * m.wedge
        / (m.demandSlope + m.supplySlope) :=
      div_pos (mul_pos hb htau) hS
    refine ⟨by linarith [hqty, h1], by linarith [hsell, h3],
      by linarith [hbuy, h2]⟩
  · rw [hqty]
    ring

#print axioms EndogenousPriceDiscovery.wedge_incidence

/-- **Headline: endogenous price discovery.** Under positive slopes,
contracting adjustment, a binding capacity, a positive wedge, ordered
quotes and non-negative gains: a unique clearing price formed by the
schedules, the shortage/surplus sign signal locating any price, revision
shrinking the gap without overshoot, surpluses exhausting the gains, a
rationing premium above clearing, and wedge incidence split by slopes.
Coordination is by the price signal; no central allocator appears. -/
theorem endogenous_price_discovery (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope)
    (hk0 : 0 < m.adjustmentSpeed * (m.demandSlope + m.supplySlope))
    (hk1 : m.adjustmentSpeed * (m.demandSlope + m.supplySlope) < 1)
    (hcap : m.capacity < clearingQty m) (htau : 0 < m.wedge)
    (hquote : m.bid ≤ m.ask) (hgain : m.sellerCost ≤ m.buyerValue)
    (p : ℝ) (hp : p ≠ clearingPrice m) :
    excess m (clearingPrice m) = 0 ∧
    (∀ q : ℝ, excess m q = 0 → q = clearingPrice m) ∧
    (0 < excess m p ↔ p < clearingPrice m) ∧
    |nextPrice m p - clearingPrice m| < |p - clearingPrice m| ∧
    buyerSurplus m (midpoint m) + sellerSurplus m (midpoint m)
      = m.buyerValue - m.sellerCost ∧
    m.bid ≤ midpoint m ∧ midpoint m ≤ m.ask ∧
    clearingPrice m < rationingPrice m ∧
    demand m (rationingPrice m) = m.capacity ∧
    wedgeQty m < clearingQty m ∧
    wedgeSellerPrice m < clearingPrice m ∧
    clearingPrice m < wedgeBuyerPrice m ∧
    (∃ q : ℝ, 0 ≤ buyerSurplus m q ∧ 0 ≤ sellerSurplus m q) := by
  have hclear := clearing_existence_uniqueness m hb hd
  have hsign := excess_sign_and_monotonicity m hb hd
  have hdyn := tatonnement_dynamics m hb hd
  have hquotes := quotes_and_gains_split m
  have hcapr := capacity_rationing m hb hd
  have hwedge := wedge_incidence m hb hd
  exact ⟨hclear.1, hclear.2.2.2.1, hsign.2.2.2.2.1 p,
    (hdyn.2.2.1 p hk0 hk1 hp).1, hquotes.2.2.1 (midpoint m),
    (hquotes.2.1 hquote).1, (hquotes.2.1 hquote).2.1,
    hcapr.2.2.2.2.2.2.2 hcap, hcapr.2.2.2.2.2.1,
    (hwedge.2.2.2.2.2.1 htau).1, (hwedge.2.2.2.2.2.1 htau).2.1,
    (hwedge.2.2.2.2.2.1 htau).2.2, hquotes.2.2.2.2.1.mpr hgain⟩

#print axioms EndogenousPriceDiscovery.endogenous_price_discovery

/-- **NEGATIVE: adjustment speed can destroy discovery.** At twice the
critical speed revision flips the gap at unchanged magnitude and never
reaches clearing from off it; above that speed the gap strictly grows; at
zero speed the price never moves despite nonzero excess demand.
Decentralised adjustment is not self-stabilising at arbitrary speed. -/
theorem adjustment_instability_NEGATIVE (m : PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope) (p : ℝ)
    (hp : p ≠ clearingPrice m) :
    (m.adjustmentSpeed * (m.demandSlope + m.supplySlope) = 2 →
      nextPrice m p - clearingPrice m = -(p - clearingPrice m) ∧
      |nextPrice m p - clearingPrice m| = |p - clearingPrice m| ∧
      nextPrice m p ≠ clearingPrice m) ∧
    (2 < m.adjustmentSpeed * (m.demandSlope + m.supplySlope) →
      |p - clearingPrice m| < |nextPrice m p - clearingPrice m|) ∧
    (m.adjustmentSpeed = 0 → nextPrice m p = p ∧ excess m p ≠ 0) := by
  have hdyn := (tatonnement_dynamics m hb hd).1 p
  have hgap : p - clearingPrice m ≠ 0 := sub_ne_zero.mpr hp
  refine ⟨?_, ?_, ?_⟩
  · intro hk
    rw [hk] at hdyn
    refine ⟨by linear_combination hdyn, ?_, ?_⟩
    · have h1 : nextPrice m p - clearingPrice m
          = -(p - clearingPrice m) := by linear_combination hdyn
      rw [h1, abs_neg]
    · intro hcontra
      rw [hcontra] at hdyn
      simp at hdyn
      rcases hdyn with h | h
      · norm_num at h
      · exact hgap h
  · intro hk
    have hfac : (1 : ℝ) < |1 - m.adjustmentSpeed
        * (m.demandSlope + m.supplySlope)| := by
      have hneg : 1 - m.adjustmentSpeed
          * (m.demandSlope + m.supplySlope) < 0 := by linarith
      rw [abs_of_neg hneg]
      linarith
    have hgappos : (0 : ℝ) < |p - clearingPrice m| := abs_pos.mpr hgap
    rw [hdyn, abs_mul]
    calc |p - clearingPrice m|
        = 1 * |p - clearingPrice m| := by ring
      _ < |1 - m.adjustmentSpeed * (m.demandSlope + m.supplySlope)|
          * |p - clearingPrice m| :=
        mul_lt_mul_of_pos_right hfac hgappos
  · intro hk
    constructor
    · unfold nextPrice
      rw [hk]
      simp
    · have hsign := (excess_sign_and_monotonicity m hb hd).2.2.2.1 p
      intro hex
      rw [hex] at hsign
      have hS : (0 : ℝ) < m.demandSlope + m.supplySlope := by linarith
      have hprod : (m.demandSlope + m.supplySlope)
          * (clearingPrice m - p) = 0 := hsign.symm
      rcases mul_eq_zero.mp hprod with h | h
      · linarith
      · exact hp (by linarith [h])

#print axioms EndogenousPriceDiscovery.adjustment_instability_NEGATIVE

/-- A market clearing at a positive price with negative quantity. -/
noncomputable def nonviableQtyMarket : PriceMarket where
  demandIntercept := 10
  demandSlope := 1
  supplyBase := -100
  supplySlope := 1
  adjustmentSpeed := 1 / 10
  buyerValue := 50
  sellerCost := 30
  bid := 38
  ask := 42
  capacity := 70
  wedge := 5

#print axioms EndogenousPriceDiscovery.nonviableQtyMarket

/-- A market clearing at a negative price with positive quantity. -/
noncomputable def nonviablePriceMarket : PriceMarket where
  demandIntercept := 0
  demandSlope := 1
  supplyBase := 10
  supplySlope := 1
  adjustmentSpeed := 1 / 10
  buyerValue := 50
  sellerCost := 30
  bid := 38
  ask := 42
  capacity := 70
  wedge := 5

#print axioms EndogenousPriceDiscovery.nonviablePriceMarket

/-- **NEGATIVE: clearing is not viability.** Positive slopes alone do not
deliver a viable trade: one explicit market clears at price `55` with
quantity `-45`, another at price `-5` with quantity `5`. Positivity of the
formed price and of the formed quantity are separate conditions, and
neither follows from the clearing algebra. -/
theorem clearing_not_viable_NEGATIVE :
    0 < nonviableQtyMarket.demandSlope ∧
    0 < nonviableQtyMarket.supplySlope ∧
    clearingPrice nonviableQtyMarket = 55 ∧
    clearingQty nonviableQtyMarket = -45 ∧
    excess nonviableQtyMarket (clearingPrice nonviableQtyMarket) = 0 ∧
    0 < nonviablePriceMarket.demandSlope ∧
    0 < nonviablePriceMarket.supplySlope ∧
    clearingPrice nonviablePriceMarket = -5 ∧
    clearingQty nonviablePriceMarket = 5 ∧
    excess nonviablePriceMarket (clearingPrice nonviablePriceMarket) = 0 := by
  refine ⟨by norm_num [nonviableQtyMarket], by norm_num [nonviableQtyMarket],
    ?_, ?_, ?_, by norm_num [nonviablePriceMarket],
    by norm_num [nonviablePriceMarket], ?_, ?_, ?_⟩ <;>
    norm_num [clearingPrice, clearingQty, excess, demand, supply,
      nonviableQtyMarket, nonviablePriceMarket]

#print axioms EndogenousPriceDiscovery.clearing_not_viable_NEGATIVE

/-- The witness market: intercept `120`, slopes `2` and `3`, supply base
`20`, adjustment speed `1 / 10`, value `50`, cost `30`, bid `38`, ask `42`,
capacity `70`, wedge `5`. -/
noncomputable def witnessMarket : PriceMarket where
  demandIntercept := 120
  demandSlope := 2
  supplyBase := 20
  supplySlope := 3
  adjustmentSpeed := 1 / 10
  buyerValue := 50
  sellerCost := 30
  bid := 38
  ask := 42
  capacity := 70
  wedge := 5

#print axioms EndogenousPriceDiscovery.witnessMarket

/-- A smaller market clearing at the same price as the witness. -/
noncomputable def samePriceMarket : PriceMarket where
  demandIntercept := 60
  demandSlope := 1
  supplyBase := 0
  supplySlope := 2
  adjustmentSpeed := 1 / 10
  buyerValue := 25
  sellerCost := 10
  bid := 18
  ask := 22
  capacity := 70
  wedge := 5

#print axioms EndogenousPriceDiscovery.samePriceMarket

/-- **NEGATIVE: the price alone is not the allocation.** The witness market
and the smaller market both clear at price `20`, with quantities `80` and
`40` and different gains from trade. A discovered price coordinates trade
without describing its scale; reading quantity or welfare off price alone
is unsound in this class. -/
theorem price_alone_not_quantity_NEGATIVE :
    clearingPrice witnessMarket = 20 ∧
    clearingPrice samePriceMarket = 20 ∧
    clearingQty witnessMarket = 80 ∧
    clearingQty samePriceMarket = 40 ∧
    clearingQty witnessMarket ≠ clearingQty samePriceMarket ∧
    witnessMarket.buyerValue - witnessMarket.sellerCost = 20 ∧
    samePriceMarket.buyerValue - samePriceMarket.sellerCost = 15 ∧
    demand witnessMarket 20 = 80 ∧
    demand samePriceMarket 20 = 40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [clearingPrice, clearingQty, demand, witnessMarket,
      samePriceMarket]

#print axioms EndogenousPriceDiscovery.price_alone_not_quantity_NEGATIVE

/-- **Cited landed legs.** Entry lowering the full-regime price and entry
destroying incumbent viability (Stage 1157), cited whole as proved there.
The supply-base comparative static above is the scalar counterpart of the
first leg; nothing here re-derives either. -/
theorem cited_price_discovery_legs :
    (∀ (M s capj : ℝ), 0 < M → 0 < s → 0 < capj →
      M / (s + capj) < M / s) ∧
    (∃ M s capj ci capi thresh : ℝ,
      0 < M ∧ 0 < s ∧ 0 < capj ∧
      thresh ≤ (M / s - ci) * capi ∧
      (M / (s + capj) - ci) * capi < thresh) := by
  refine ⟨?_, ComputeOperatorEntryExit.entry_can_cause_exit⟩
  intro M s capj hM hs hcap
  exact ComputeOperatorEntryExit.entry_lowers_price (M := M) hM hs hcap

#print axioms EndogenousPriceDiscovery.cited_price_discovery_legs

/-- **Non-vacuity witness.** Every headline quantity at explicit numbers:
clearing price `20` and quantity `80`, shortage `50` at price `10` revised
to `15` then `35 / 2`, surplus at price `30`, spread `4` and midpoint `40`
with surpluses `10` each, rationing price `25` for capacity `70`, wedge
prices `18` and `23` with quantity `74` and revenue `370`, and the headline
hypotheses discharged in the statement. -/
theorem witness_concrete :
    clearingPrice witnessMarket = 20 ∧
    clearingQty witnessMarket = 80 ∧
    demand witnessMarket 20 = 80 ∧
    supply witnessMarket 20 = 80 ∧
    excess witnessMarket 20 = 0 ∧
    excess witnessMarket 10 = 50 ∧
    excess witnessMarket 30 = -50 ∧
    nextPrice witnessMarket 10 = 15 ∧
    priceIter witnessMarket 10 2 = 35 / 2 ∧
    tradedQty witnessMarket 10 = 50 ∧
    shortage witnessMarket 10 = 50 ∧
    surplusQty witnessMarket 30 = 50 ∧
    spread witnessMarket = 4 ∧
    midpoint witnessMarket = 40 ∧
    buyerSurplus witnessMarket 40 = 10 ∧
    sellerSurplus witnessMarket 40 = 10 ∧
    rationingPrice witnessMarket = 25 ∧
    demand witnessMarket (rationingPrice witnessMarket) = 70 ∧
    wedgeSellerPrice witnessMarket = 18 ∧
    wedgeBuyerPrice witnessMarket = 23 ∧
    wedgeQty witnessMarket = 74 ∧
    witnessMarket.wedge * wedgeQty witnessMarket = 370 ∧
    cappedTraded witnessMarket 20 = 70 ∧
    0 < witnessMarket.demandSlope ∧
    0 < witnessMarket.supplySlope ∧
    0 < witnessMarket.adjustmentSpeed
      * (witnessMarket.demandSlope + witnessMarket.supplySlope) ∧
    witnessMarket.adjustmentSpeed
      * (witnessMarket.demandSlope + witnessMarket.supplySlope) < 1 ∧
    witnessMarket.capacity < clearingQty witnessMarket ∧
    0 < witnessMarket.wedge ∧
    witnessMarket.sellerCost ≤ witnessMarket.buyerValue := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [clearingPrice, clearingQty, demand, supply, excess, nextPrice,
      priceIter, tradedQty, shortage, surplusQty, spread, midpoint,
      buyerSurplus, sellerSurplus, rationingPrice, wedgeSellerPrice,
      wedgeBuyerPrice, wedgeQty, cappedTraded, witnessMarket]

#print axioms EndogenousPriceDiscovery.witness_concrete

end

end EndogenousPriceDiscovery
