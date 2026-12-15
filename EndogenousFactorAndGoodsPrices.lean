/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import NetworkPrices
import JointGoodsLabourComputeClearing
import JointComputeFactorChoice
import ComputeAugmentedProduction
import FirmOptimalComputeDemand

/-!
# Endogenous factor and goods prices (Stage 1348)

The base pins the compute price at unit cost `unitCost q a`
(Stage 1136, Stage 1174 `JointClearing.price_cost`), and the
Stage 1320 draft forms the scalar compute price, wage and rent
from supply against demand in slack and binding regimes — but
in both, the input price vector `q` (energy, hardware, cooling,
network) is supplied. Stage 1120 derives a goods price vector
for a production network, with the owners' return set by
patience and the wage set by a numeraire basket, but never feeds
that vector into the compute economy. This stage joins them:
the inputs are goods of an input-producing network, their prices
are derived, and the derived vector is what the factor and
compute markets clear at.

**Results.**

* `VectorPriceClearing`: one date in which the input price
  vector `q` satisfies the network price equations at return
  `π` and network wage `wnet`, the basket `d` costs one at `q`,
  and goods, labour and compute clear jointly (Stage 1174
  `JointClearing`) at that same `q`. No price is a supplied
  consistency clause; `q` is constrained by the price equations
  and the basket, not chosen.
* `input_price_lower_bound`, `input_price_pos`: every input
  price covers its direct labour bill, `wnet * l j ≤ q j`, and
  is strictly positive wherever direct labour is used and the
  network wage is positive. Energy and hardware prices are
  positive because labour is embodied in them, not by fiat.
* `unit_cost_decomposition`: the unit cost of compute splits
  as marked-up intermediate inputs plus direct labour,
  `unitCost q a = (1 + π) * ∑ j, vecMul q Anet j * a j
    + wnet * ∑ j, l j * a j`.
* `unit_cost_pos`: if some used input embodies direct labour,
  the derived unit cost is strictly positive. This discharges
  the positive-unit-cost hypothesis that Stage 1174's
  `existence_conditional` and the Stage 1320 draft's
  `endogenous_clearing_exists` both take as supplied.
* `wage_net_pos`: the numeraire wage is strictly positive —
  the basket costs one at prices that are the wage times
  labour values (Stage 1120 `prices_scale`), and the basket
  has positive labour value.
* `derived_vector_prices` (headline): from primitives alone —
  network technology `Anet`, labour requirements `l`, basket
  `d`, patience `β`, compute primitives `A, α, γ, K, L` and
  input requirements `a` — there exist a unique network wage
  and input price vector, and wage, rent, compute price,
  quantity, split and household spending clearing goods, labour
  and compute at those input prices, with Euler exhaustion,
  spending at compute's Euler share, and positive factor
  prices. The return is `π = 1 / β - 1` (Stage 1120
  `network_prices`); the compute price is the derived unit
  cost, the slack leg. The binding-capacity regime at this
  same derived `q` is the Stage 1320 draft's, composed through
  `unit_cost_pos`, not restated here.
* `vector_clearing_identities`: any `VectorPriceClearing`
  carries the Stage 1174 identities at the derived vector.
* `unit_cost_lower_bound`, `unit_cost_mono_requirements`,
  `unit_cost_mono_prices`: derived unit cost covers the direct
  labour bill `wnet * ∑ j, l j * a j` and is monotone in both
  requirements and input prices, so dearer energy or hardware
  cannot cheapen compute at fixed proportions.
* `wage_net_eq_inv_basket_value`, `relative_price_cross`: the
  network wage is explicitly the reciprocal of the basket's
  labour value, prices are the wage times labour values, and
  relative input prices `q j / q k` equal relative labour
  values — the wage moves the level, never the relatives.
* `input_price_eq_at_patience`: at `π = 1 / β - 1` the markup
  factor is exactly `1 / β`, so patience alone sets the gross
  return embodied in every input price.
* `vector_clearing_factor_prices`: factor wage and rent are
  Stage 1167's `wageC` and `rentC` at the clearing quantity,
  with Euler shares `(1 - α - γ) * Y` and `α * Y`, non-negative
  split and positive output.
* `DerivedPricePackage` / `derived_package_exists`: the
  headline joined at one package — network wage, input price
  vector, factor wage, rent, compute price, quantity, split
  and spending in a single structure with its clearing and
  positivity fields, so downstream stages take one tuple.

**NEGATIVE.**

* `negative_no_labour_no_price`: with no direct labour
  anywhere, the only network price vector is zero and unit
  cost collapses to zero. Input prices have no anchor without
  embodied labour; a positive compute price cannot be formed
  from intermediate inputs alone.
* `negative_numeraire_scaling`: doubling the basket halves
  the network wage and every input price, technology and
  labour requirements unchanged. The price level is
  numeraire-relative, so the network wage cannot equal a
  fixed factor wage `wageC` under every numeraire: wage
  consistency between the network and the factor market pins
  the basket, it is not automatic. That pinning is not
  claimed here.
* `negative_no_clearing_without_labour`: with no direct
  labour anywhere there is no `VectorPriceClearing` at all —
  the basket cannot cost one at the zero price vector. The
  labour anchor is necessary, not a normalisation.
* `negative_wage_consistency_not_numeraire_invariant`: if the
  network wage equals some fixed wage `W` at basket `d`, it
  cannot also equal `W` at the doubled basket. Wage
  consistency, if imposed, selects exactly one basket scale.

**Non-vacuity witness.** `witness_derived_prices` and
`witness_derived_package`: two goods,
`Anet ≡ 1 / 8`, `l ≡ d ≡ a ≡ 1`, `β = 1 / 2` so `π = 1`,
compute primitives `A = 2`, `α = 1 / 4`, `γ = 1 / 2`,
`K = L = 1`. The derived network wage is `1 / 4`, every input
price is `1 / 2`, unit cost and compute price are `1`, with
positive quantity, wage and rent. Every hypothesis, including
productivity and positive basket labour value, is discharged
at these values.

**Built on.** Stage 1120 (`network_prices`, `labour_values`,
`prices_scale`, `prices_unique`, `Prices`, `M`), Stage 1174
(`JointClearing`, `joint_clearing_consistent`,
`existence_conditional`), Stage 1136 (`unitCost`), Stage 1167
(`Y`, `wageC`, `rentC`, `prices_pos`), Stage 1169 (`Cstar`,
`cstar_pos`), Stage 1167 `factor_shares` and `output_pos`,
Stage 1079/876 through Stage 1120
(`SelfReproduction.vecMul`, `SelfReproduction.Productive`).
The Stage 1320 draft is composed with, not imported: it takes
`q` and positive unit cost as supplied and forms the scalar
price in both regimes; this stage derives `q` and the
positivity it needs.

**Status: PARTIAL.** Supplied: network technology and labour
requirements, the numeraire basket, patience, compute
primitives and factor quantities, input requirements `a`, and
productivity of the marked-up network. Derived: the return,
the network wage, the whole input price vector and its
uniqueness, unit cost and its decomposition and positivity,
the compute price in the slack regime, factor wage and rent,
quantity, split and spending. Not derived: equality of the
network wage with the factor wage (the NEGATIVE above shows
it is a numeraire pin, still open), the binding-capacity
regime at derived `q` (Stage 1320 draft, pending integration
order), operator capacities, heterogeneous operator costs,
chosen labour, rent distribution, dynamics.

**Not claimed.** That the basket is chosen by households, that
relative prices equal any market outcome with substitution
between inputs (requirements `a` are fixed proportions), or
any number about a real economy. Draft, not yet compiled; CI
is the first compiler.
-/

noncomputable section

namespace EndogenousFactorAndGoodsPrices

open Finset

variable {G : Type*} [Fintype G]

/-- One date with derived input prices. The vector `q` satisfies
the Stage 1120 network price equations at return `π` and network
wage `wnet`, the basket `d` costs one at `q`, and goods, labour
and compute clear jointly (Stage 1174) at that same `q` and
requirements `a`. Each field carries its own type on its own
line. -/
structure VectorPriceClearing (Anet : G → G → ℝ) (π wnet : ℝ)
    (l d q a : G → ℝ) (A α γ K L C w r p cons invG Mh : ℝ) : Prop where
  q_nonneg : ∀ j : G, 0 ≤ q j
  input_prices : NetworkPrices.Prices Anet π wnet l q
  basket_unit : (∑ g : G, q g * d g) = 1
  joint_clearing : JointGoodsLabourComputeClearing.JointClearing
    (κ := G) A α γ K L C w r p cons invG Mh q a

#print axioms EndogenousFactorAndGoodsPrices.VectorPriceClearing

/-- Intermediate-input values are non-negative at non-negative
prices and technology. -/
theorem vecMul_nonneg (Anet : G → G → ℝ) (q : G → ℝ)
    (hAnet : ∀ g j : G, 0 ≤ Anet g j) (hq : ∀ j : G, 0 ≤ q j)
    (j : G) :
    0 ≤ SelfReproduction.vecMul q Anet j :=
  Finset.sum_nonneg fun g _ => mul_nonneg (hq g) (hAnet g j)

#print axioms EndogenousFactorAndGoodsPrices.vecMul_nonneg

/-- **Every input price covers its direct labour bill.** The
intermediate-input term of the price equation is non-negative,
so `wnet * l j ≤ q j` for every good, energy included. -/
theorem input_price_lower_bound (Anet : G → G → ℝ) (π wnet : ℝ)
    (l q : G → ℝ) (hAnet : ∀ g j : G, 0 ≤ Anet g j)
    (hπ : -1 ≤ π) (hq : ∀ j : G, 0 ≤ q j)
    (hprices : NetworkPrices.Prices Anet π wnet l q) (j : G) :
    wnet * l j ≤ q j := by
  have hterm : 0 ≤ (1 + π) * SelfReproduction.vecMul q Anet j :=
    mul_nonneg (by linarith) (vecMul_nonneg Anet q hAnet hq j)
  have h := hprices j
  linarith

#print axioms EndogenousFactorAndGoodsPrices.input_price_lower_bound

/-- **Input prices are positive where labour is embodied.** -/
theorem input_price_pos (Anet : G → G → ℝ) (π wnet : ℝ)
    (l q : G → ℝ) (hAnet : ∀ g j : G, 0 ≤ Anet g j)
    (hπ : -1 ≤ π) (hq : ∀ j : G, 0 ≤ q j)
    (hprices : NetworkPrices.Prices Anet π wnet l q)
    (hwnet : 0 < wnet) (j : G) (hlj : 0 < l j) :
    0 < q j :=
  lt_of_lt_of_le (mul_pos hwnet hlj)
    (input_price_lower_bound Anet π wnet l q hAnet hπ hq hprices j)

#print axioms EndogenousFactorAndGoodsPrices.input_price_pos

/-- **Unit cost decomposes over the derived vector.** The input
bill per unit of compute is marked-up intermediate inputs plus
the direct labour bill at the network wage. -/
theorem unit_cost_decomposition (Anet : G → G → ℝ) (π wnet : ℝ)
    (l q a : G → ℝ)
    (hprices : NetworkPrices.Prices Anet π wnet l q) :
    JointComputeFactorChoice.unitCost q a
      = (1 + π) * (∑ j : G, SelfReproduction.vecMul q Anet j * a j)
        + wnet * (∑ j : G, l j * a j) := by
  have hterm : ∀ j : G, q j * a j
      = (1 + π) * (SelfReproduction.vecMul q Anet j * a j)
        + wnet * (l j * a j) := fun j => by
    rw [hprices j]; ring
  unfold JointComputeFactorChoice.unitCost
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

#print axioms EndogenousFactorAndGoodsPrices.unit_cost_decomposition

/-- **Derived unit cost is positive.** If some used input
embodies direct labour and the network wage is positive, the
unit cost of the derived price vector is strictly positive —
the hypothesis Stage 1174 and the Stage 1320 draft supply. -/
theorem unit_cost_pos (Anet : G → G → ℝ) (π wnet : ℝ)
    (l q a : G → ℝ) (hAnet : ∀ g j : G, 0 ≤ Anet g j)
    (hπ : -1 ≤ π) (hq : ∀ j : G, 0 ≤ q j)
    (hprices : NetworkPrices.Prices Anet π wnet l q)
    (hwnet : 0 < wnet) (ha : ∀ j : G, 0 ≤ a j)
    (hused : ∃ j0 : G, 0 < a j0 ∧ 0 < l j0) :
    0 < JointComputeFactorChoice.unitCost q a := by
  obtain ⟨j0, haj0, hlj0⟩ := hused
  unfold JointComputeFactorChoice.unitCost
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hq j) (ha j))
    ⟨j0, Finset.mem_univ j0, ?_⟩
  exact mul_pos
    (input_price_pos Anet π wnet l q hAnet hπ hq hprices hwnet j0
      hlj0) haj0

#print axioms EndogenousFactorAndGoodsPrices.unit_cost_pos

/-- **Unit cost covers the direct labour bill.** From the
decomposition, the marked-up intermediate term is
non-negative, so `wnet * ∑ j, l j * a j ≤ unitCost q a`:
compute cannot be cheaper than the direct labour embodied in
its inputs, priced at the network wage. -/
theorem unit_cost_lower_bound (Anet : G → G → ℝ) (π wnet : ℝ)
    (l q a : G → ℝ) (hAnet : ∀ g j : G, 0 ≤ Anet g j)
    (hπ : -1 ≤ π) (hq : ∀ j : G, 0 ≤ q j)
    (ha : ∀ j : G, 0 ≤ a j)
    (hprices : NetworkPrices.Prices Anet π wnet l q) :
    wnet * (∑ j : G, l j * a j)
      ≤ JointComputeFactorChoice.unitCost q a := by
  rw [unit_cost_decomposition Anet π wnet l q a hprices]
  have hterm : 0 ≤ (1 + π)
      * (∑ j : G, SelfReproduction.vecMul q Anet j * a j) :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ =>
      mul_nonneg (vecMul_nonneg Anet q hAnet hq j) (ha j))
  linarith

#print axioms EndogenousFactorAndGoodsPrices.unit_cost_lower_bound

/-- **Unit cost is monotone in requirements.** At fixed
non-negative input prices, requiring weakly more of every
input cannot lower the unit cost of compute. -/
theorem unit_cost_mono_requirements (q a a' : G → ℝ)
    (hq : ∀ j : G, 0 ≤ q j) (hle : ∀ j : G, a j ≤ a' j) :
    JointComputeFactorChoice.unitCost q a
      ≤ JointComputeFactorChoice.unitCost q a' := by
  unfold JointComputeFactorChoice.unitCost
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hle j) (hq j)

#print axioms EndogenousFactorAndGoodsPrices.unit_cost_mono_requirements

/-- **Unit cost is monotone in input prices.** At fixed
non-negative requirements, a componentwise dearer derived
price vector — dearer energy, hardware or cooling — cannot
cheapen compute. -/
theorem unit_cost_mono_prices (q q' a : G → ℝ)
    (ha : ∀ j : G, 0 ≤ a j) (hle : ∀ j : G, q j ≤ q' j) :
    JointComputeFactorChoice.unitCost q a
      ≤ JointComputeFactorChoice.unitCost q' a := by
  unfold JointComputeFactorChoice.unitCost
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (hle j) (ha j)

#print axioms EndogenousFactorAndGoodsPrices.unit_cost_mono_prices

/-- **The numeraire wage is positive.** Prices are the wage
times labour values (Stage 1120 `prices_scale`); the basket
costs one and has positive labour value, so the wage cannot
be non-positive. -/
theorem wage_net_pos (Anet : G → G → ℝ) (π wnet : ℝ)
    (l d q : G → ℝ) (hAnet : ∀ g j : G, 0 ≤ Anet g j)
    (hπ : 0 ≤ π)
    (hP : SelfReproduction.Productive (NetworkPrices.M π Anet))
    (hl : ∀ j : G, 0 ≤ l j)
    (hv : ∀ p₁ : G → ℝ, NetworkPrices.Prices Anet π 1 l p₁ →
      0 < ∑ g : G, p₁ g * d g)
    (hprices : NetworkPrices.Prices Anet π wnet l q)
    (hbasket : (∑ g : G, q g * d g) = 1) :
    0 < wnet := by
  obtain ⟨p₁, -, hp₁⟩ := NetworkPrices.labour_values (A := Anet)
    (π := π) (l := l) hAnet hπ hP hl
  have hscale : q = fun j : G => wnet * p₁ j :=
    NetworkPrices.prices_scale (A := Anet) (π := π) (w := wnet)
      (l := l) (p := q) (p₁ := p₁) hAnet (by linarith) hP hp₁
      hprices
  have hS : 0 < ∑ g : G, p₁ g * d g := hv p₁ hp₁
  have hprod : wnet * (∑ g : G, p₁ g * d g) = 1 := by
    rw [← hbasket, hscale, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  by_contra hle
  push_neg at hle
  have hnonpos : wnet * (∑ g : G, p₁ g * d g) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle hS.le
  linarith

#print axioms EndogenousFactorAndGoodsPrices.wage_net_pos

/-- **The network wage is the reciprocal basket labour
value.** There are labour-value prices `p₁` (Stage 1120
`labour_values`) with `q = wnet • p₁` pointwise (Stage 1120
`prices_scale`) and `wnet = 1 / ∑ g, p₁ g * d g`: the wage is
not merely positive, it is pinned in closed form by the
basket's embodied labour. -/
theorem wage_net_eq_inv_basket_value (Anet : G → G → ℝ)
    (π wnet : ℝ) (l d q : G → ℝ)
    (hAnet : ∀ g j : G, 0 ≤ Anet g j) (hπ : 0 ≤ π)
    (hP : SelfReproduction.Productive (NetworkPrices.M π Anet))
    (hl : ∀ j : G, 0 ≤ l j)
    (hv : ∀ p₁ : G → ℝ, NetworkPrices.Prices Anet π 1 l p₁ →
      0 < ∑ g : G, p₁ g * d g)
    (hprices : NetworkPrices.Prices Anet π wnet l q)
    (hbasket : (∑ g : G, q g * d g) = 1) :
    ∃ p₁ : G → ℝ, NetworkPrices.Prices Anet π 1 l p₁ ∧
      (∀ j : G, 0 ≤ p₁ j) ∧ q = (fun j : G => wnet * p₁ j) ∧
      wnet = 1 / (∑ g : G, p₁ g * d g) := by
  obtain ⟨p₁, hp₁0, hp₁⟩ := NetworkPrices.labour_values
    (A := Anet) (π := π) (l := l) hAnet hπ hP hl
  have hscale : q = fun j : G => wnet * p₁ j :=
    NetworkPrices.prices_scale (A := Anet) (π := π) (w := wnet)
      (l := l) (p := q) (p₁ := p₁) hAnet (by linarith) hP hp₁
      hprices
  have hS : 0 < ∑ g : G, p₁ g * d g := hv p₁ hp₁
  have hprod : wnet * (∑ g : G, p₁ g * d g) = 1 := by
    rw [← hbasket, hscale, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  refine ⟨p₁, hp₁, hp₁0, hscale, ?_⟩
  field_simp
  linarith [hprod]

#print axioms EndogenousFactorAndGoodsPrices.wage_net_eq_inv_basket_value

/-- **Relative input prices are relative labour values.** For
any two goods, `q j * p₁ k = q k * p₁ j` where `p₁` are
labour-value prices: the numeraire wage scales the whole
vector and leaves every relative price — energy against
hardware, say — exactly at its labour-value ratio. -/
theorem relative_price_cross (Anet : G → G → ℝ) (π wnet : ℝ)
    (l q p₁ : G → ℝ) (hAnet : ∀ g j : G, 0 ≤ Anet g j)
    (hπ : -1 ≤ π)
    (hP : SelfReproduction.Productive (NetworkPrices.M π Anet))
    (hp₁ : NetworkPrices.Prices Anet π 1 l p₁)
    (hprices : NetworkPrices.Prices Anet π wnet l q)
    (j k : G) :
    q j * p₁ k = q k * p₁ j := by
  have hscale : q = fun j : G => wnet * p₁ j :=
    NetworkPrices.prices_scale (A := Anet) (π := π) (w := wnet)
      (l := l) (p := q) (p₁ := p₁) hAnet hπ hP hp₁ hprices
  rw [hscale]
  show (wnet * p₁ j) * p₁ k = (wnet * p₁ k) * p₁ j
  ring

#print axioms EndogenousFactorAndGoodsPrices.relative_price_cross

/-- **Patience sets the gross markup.** At the derived return
`π = 1 / β - 1` the price equation reads
`q j = (1 / β) * vecMul q Anet j + wnet * l j`: the gross
return embodied in every input price is exactly the inverse
of patience, no separate markup parameter. Here `β` is
patience only; the compute exponent `γ` of Stage 1167 is a
different object and no curvature parameter appears. -/
theorem input_price_eq_at_patience (Anet : G → G → ℝ)
    (β wnet : ℝ) (l q : G → ℝ) (hβ : 0 < β)
    (hprices : NetworkPrices.Prices Anet (1 / β - 1) wnet l q)
    (j : G) :
    q j = (1 / β) * SelfReproduction.vecMul q Anet j
      + wnet * l j := by
  have h := hprices j
  have hmarkup : (1 : ℝ) + (1 / β - 1) = 1 / β := by ring
  rw [hmarkup] at h
  exact h

#print axioms EndogenousFactorAndGoodsPrices.input_price_eq_at_patience

/-- **NEGATIVE: no labour, no price.** With no direct labour
anywhere the only network price vector is zero (Stage 1120
`prices_unique` against the zero vector), and unit cost
collapses. Intermediate inputs alone anchor no price level. -/
theorem negative_no_labour_no_price (Anet : G → G → ℝ)
    (π wnet : ℝ) (l q a : G → ℝ)
    (hAnet : ∀ g j : G, 0 ≤ Anet g j) (hπ : -1 ≤ π)
    (hP : SelfReproduction.Productive (NetworkPrices.M π Anet))
    (hl0 : ∀ j : G, l j = 0)
    (hprices : NetworkPrices.Prices Anet π wnet l q) :
    q = (fun _ : G => 0) ∧
      JointComputeFactorChoice.unitCost q a = 0 := by
  have hz : NetworkPrices.Prices Anet π wnet l (fun _ : G => 0) := by
    intro j
    show (0 : ℝ) = (1 + π)
        * SelfReproduction.vecMul (fun _ : G => 0) Anet j
        + wnet * l j
    rw [hl0 j]
    simp [SelfReproduction.vecMul]
  have hq0 : q = (fun _ : G => 0) :=
    NetworkPrices.prices_unique (A := Anet) (π := π) (w := wnet)
      (l := l) (p := q) (q := fun _ : G => 0) hAnet hπ hP hprices hz
  refine ⟨hq0, ?_⟩
  rw [hq0]
  unfold JointComputeFactorChoice.unitCost
  simp

#print axioms EndogenousFactorAndGoodsPrices.negative_no_labour_no_price

/-- **NEGATIVE: the price level is numeraire-relative.**
Doubling the basket halves the network wage and every input
price at unchanged technology and labour requirements. So the
network wage equals a fixed factor wage for at most one
numeraire scale; wage consistency is a pin on the basket, not
an identity the price equations deliver. -/
theorem negative_numeraire_scaling (Anet : G → G → ℝ)
    (π wnet : ℝ) (l d q : G → ℝ) (hq : ∀ j : G, 0 ≤ q j)
    (hprices : NetworkPrices.Prices Anet π wnet l q)
    (hbasket : (∑ g : G, q g * d g) = 1) (hwnet : 0 < wnet) :
    ∃ w' : ℝ, ∃ q' : G → ℝ,
      NetworkPrices.Prices Anet π w' l q' ∧
        (∑ g : G, q' g * (2 * d g)) = 1 ∧
        (∀ j : G, 0 ≤ q' j) ∧ w' = wnet / 2 ∧ w' ≠ wnet := by
  refine ⟨wnet / 2, fun j : G => q j / 2, ?_, ?_,
    fun j => by have h := hq j; linarith, rfl, by
      intro hcon; linarith⟩
  · intro j
    have e : SelfReproduction.vecMul (fun j : G => q j / 2) Anet j
        = SelfReproduction.vecMul q Anet j / 2 := by
      unfold SelfReproduction.vecMul
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun g _ => by ring
    show q j / 2 = (1 + π)
        * SelfReproduction.vecMul (fun j : G => q j / 2) Anet j
        + (wnet / 2) * l j
    rw [e]
    have h := hprices j
    linear_combination h / 2
  · have e : (∑ g : G, (q g / 2) * (2 * d g))
        = ∑ g : G, q g * d g :=
      Finset.sum_congr rfl fun g _ => by ring
    rw [e, hbasket]

#print axioms EndogenousFactorAndGoodsPrices.negative_numeraire_scaling

/-- **NEGATIVE: no clearing without labour.** With no direct
labour anywhere there is no `VectorPriceClearing` at all, for
any basket and any compute primitives: the only price vector
is zero, so the basket cannot cost one. Embodied labour is
the anchor of the whole derived price system, and removing
it does not leave a rescaled system — it leaves none. -/
theorem negative_no_clearing_without_labour (Anet : G → G → ℝ)
    (π wnet : ℝ) (l d q a : G → ℝ)
    (A α γ K L C w r p cons invG Mh : ℝ)
    (hAnet : ∀ g j : G, 0 ≤ Anet g j) (hπ : -1 ≤ π)
    (hP : SelfReproduction.Productive (NetworkPrices.M π Anet))
    (hl0 : ∀ j : G, l j = 0) :
    ¬ VectorPriceClearing Anet π wnet l d q a A α γ K L C w r p
      cons invG Mh := by
  intro h
  have hq0 : q = (fun _ : G => 0) :=
    (negative_no_labour_no_price Anet π wnet l q a hAnet hπ hP
      hl0 h.input_prices).1
  have hb : (∑ g : G, q g * d g) = 1 := h.basket_unit
  rw [hq0] at hb
  simp at hb

#print axioms EndogenousFactorAndGoodsPrices.negative_no_clearing_without_labour

/-- **NEGATIVE: wage consistency is not numeraire-invariant.**
If the network wage at basket `d` equals a fixed wage `W`
(for instance the factor wage `wageC` at the clearing
quantity) and is positive, then at the doubled basket the
network wage is a different number, so it cannot also equal
`W`. Imposing `wnet = wageC` therefore pins the basket scale
given the quantity; it is a genuine extra equation, and this
stage does not claim to solve it. -/
theorem negative_wage_consistency_not_numeraire_invariant
    (Anet : G → G → ℝ) (π wnet W : ℝ) (l d q : G → ℝ)
    (hq : ∀ j : G, 0 ≤ q j)
    (hprices : NetworkPrices.Prices Anet π wnet l q)
    (hbasket : (∑ g : G, q g * d g) = 1) (hwnet : 0 < wnet)
    (hW : wnet = W) :
    ∃ w' : ℝ, ∃ q' : G → ℝ,
      NetworkPrices.Prices Anet π w' l q' ∧
        (∑ g : G, q' g * (2 * d g)) = 1 ∧ w' ≠ W := by
  obtain ⟨w', q', hprices', hbasket', -, hw'eq, hw'ne⟩ :=
    negative_numeraire_scaling Anet π wnet l d q hq hprices
      hbasket hwnet
  have hw'W : w' ≠ W := by
    rw [hW] at hw'ne
    exact hw'ne
  exact ⟨w', q', hprices', hbasket', hw'W⟩

#print axioms EndogenousFactorAndGoodsPrices.negative_wage_consistency_not_numeraire_invariant

/-- **Identities at the derived vector.** Any
`VectorPriceClearing` has positive compute price equal to the
derived unit cost, Euler exhaustion, spending at compute's
Euler share, the split dividing factor incomes, and positive
factor wage and rent — Stage 1174's identities, at prices
this stage derives rather than supplies. -/
theorem vector_clearing_identities (Anet : G → G → ℝ)
    (π wnet : ℝ) (l d q a : G → ℝ)
    (A α γ K L C w r p cons invG Mh : ℝ)
    (hAnet : ∀ g j : G, 0 ≤ Anet g j) (hπ : -1 ≤ π)
    (hwnet : 0 < wnet) (ha : ∀ j : G, 0 ≤ a j)
    (hused : ∃ j0 : G, 0 < a j0 ∧ 0 < l j0)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hαγ : α + γ < 1)
    (hK : 0 < K) (hL : 0 < L)
    (h : VectorPriceClearing Anet π wnet l d q a A α γ K L C w r
      p cons invG Mh) :
    p = JointComputeFactorChoice.unitCost q a ∧ 0 < p ∧ 0 < C ∧
      w * L + r * K + p * C
        = ComputeAugmentedProduction.Y A α γ K L C ∧
      Mh = γ * ComputeAugmentedProduction.Y A α γ K L C ∧
      cons + invG = w * L + r * K ∧ 0 < w ∧ 0 < r := by
  have huc : 0 < JointComputeFactorChoice.unitCost q a :=
    unit_cost_pos Anet π wnet l q a hAnet hπ h.q_nonneg
      h.input_prices hwnet ha hused
  have hp : 0 < p := by
    rw [h.joint_clearing.price_cost]; exact huc
  have hC : 0 < C := by
    rw [h.joint_clearing.firm_optimal]
    exact FirmOptimalComputeDemand.cstar_pos A α γ K L p hA hK hL
      hγ hp
  have hid := JointGoodsLabourComputeClearing.
    joint_clearing_consistent (κ := G) A α γ K L C w r p cons
    invG Mh q a hA hK hL hγ (by linarith) hp h.joint_clearing
  have hprices := ComputeAugmentedProduction.prices_pos A α γ K L
    C hα hγ hαγ hA hK hL hC
  refine ⟨h.joint_clearing.price_cost, hp, hC, hid.1, hid.2.2.1,
    hid.2.2.2.1, ?_, ?_⟩
  · rw [h.joint_clearing.labour]; exact hprices.2.1
  · rw [h.joint_clearing.capital]; exact hprices.1

#print axioms EndogenousFactorAndGoodsPrices.vector_clearing_identities

/-- **Factor prices and shares at the derived vector.** The
factor wage is Stage 1167's `wageC` and the rent is `rentC`,
both at the clearing quantity, earning Euler shares
`(1 - α - γ) * Y` and `α * Y` (Stage 1167 `factor_shares`);
output is positive and the consumption/investment split is
non-negative. The network wage `wnet` is a separate derived
object: equality with `wageC` is the open numeraire pin of
the NEGATIVE above, not asserted here. -/
theorem vector_clearing_factor_prices (Anet : G → G → ℝ)
    (π wnet : ℝ) (l d q a : G → ℝ)
    (A α γ K L C w r p cons invG Mh : ℝ)
    (hAnet : ∀ g j : G, 0 ≤ Anet g j) (hπ : -1 ≤ π)
    (hwnet : 0 < wnet) (ha : ∀ j : G, 0 ≤ a j)
    (hused : ∃ j0 : G, 0 < a j0 ∧ 0 < l j0)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hαγ : α + γ < 1)
    (hK : 0 < K) (hL : 0 < L)
    (h : VectorPriceClearing Anet π wnet l d q a A α γ K L C w r
      p cons invG Mh) :
    w = ComputeAugmentedProduction.wageC A α γ K L C ∧
      r = ComputeAugmentedProduction.rentC A α γ K L C ∧
      w * L = (1 - α - γ)
        * ComputeAugmentedProduction.Y A α γ K L C ∧
      r * K = α * ComputeAugmentedProduction.Y A α γ K L C ∧
      0 < ComputeAugmentedProduction.Y A α γ K L C ∧
      0 ≤ cons ∧ 0 ≤ invG := by
  have hid := vector_clearing_identities Anet π wnet l d q a A α
    γ K L C w r p cons invG Mh hAnet hπ hwnet ha hused hA hα hγ
    hαγ hK hL h
  have hC : 0 < C := hid.2.2.1
  have hshares := ComputeAugmentedProduction.factor_shares A α γ
    K L C hK hL hC
  refine ⟨h.joint_clearing.labour, h.joint_clearing.capital, ?_,
    ?_, ComputeAugmentedProduction.output_pos A α γ K L C hA hK
      hL hC, h.joint_clearing.goods.cons_nonneg,
    h.joint_clearing.goods.invG_nonneg⟩
  · rw [h.joint_clearing.labour]
    exact hshares.2.1
  · rw [h.joint_clearing.capital]
    exact hshares.1

#print axioms EndogenousFactorAndGoodsPrices.vector_clearing_factor_prices

/-- **Headline: factor and goods prices derived from
primitives.** Given network technology, labour requirements, a
numeraire basket of positive labour value, patience `β` with
the marked-up network productive, compute primitives and input
requirements with some used input embodying direct labour,
there exist a network wage and input price vector — unique for
the basket — and wage, rent, compute price, quantity, split
and household spending clearing goods, labour and compute at
those derived input prices. The return is `1 / β - 1`; the
compute price is the derived unit cost. No input price, wage,
rent or spending level is supplied. -/
theorem derived_vector_prices (Anet : G → G → ℝ) (l d a : G → ℝ)
    (β A α γ K L : ℝ)
    (hAnet : ∀ g j : G, 0 ≤ Anet g j)
    (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hP : SelfReproduction.Productive
      (NetworkPrices.M (1 / β - 1) Anet))
    (hl : ∀ j : G, 0 ≤ l j)
    (hv : ∀ p₁ : G → ℝ,
      NetworkPrices.Prices Anet (1 / β - 1) 1 l p₁ →
        0 < ∑ g : G, p₁ g * d g)
    (ha : ∀ j : G, 0 ≤ a j)
    (hused : ∃ j0 : G, 0 < a j0 ∧ 0 < l j0)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hαγ : α + γ < 1)
    (hK : 0 < K) (hL : 0 < L) :
    ∃ wnet : ℝ, ∃ q : G → ℝ, ∃ w r p C cons invG Mh : ℝ,
      VectorPriceClearing Anet (1 / β - 1) wnet l d q a A α γ K L
          C w r p cons invG Mh ∧
        0 < wnet ∧
        0 < JointComputeFactorChoice.unitCost q a ∧
        p = JointComputeFactorChoice.unitCost q a ∧
        0 < C ∧ 0 < w ∧ 0 < r ∧
        w * L + r * K + p * C
          = ComputeAugmentedProduction.Y A α γ K L C ∧
        Mh = γ * ComputeAugmentedProduction.Y A α γ K L C ∧
        cons + invG = w * L + r * K ∧
        (∀ wnet' : ℝ, ∀ q' : G → ℝ, (∀ j : G, 0 ≤ q' j) →
          NetworkPrices.Prices Anet (1 / β - 1) wnet' l q' →
          (∑ g : G, q' g * d g) = 1 → wnet' = wnet ∧ q' = q) := by
  have hπ : 0 ≤ 1 / β - 1 := by
    have h1 : (1 : ℝ) ≤ 1 / β := by
      rw [le_div_iff₀ hβ]; linarith
    linarith
  obtain ⟨-, wp, hwp, huniq⟩ := NetworkPrices.network_prices
    (A := Anet) (β := β) (l := l) (d := d) (W0 := 1) hAnet hβ hβ1
    hP hl one_pos hv
  obtain ⟨wnet, q⟩ := wp
  dsimp only at hwp
  obtain ⟨hq, hprices, hbasket⟩ := hwp
  have hwnet : 0 < wnet :=
    wage_net_pos Anet (1 / β - 1) wnet l d q hAnet hπ hP hl hv
      hprices hbasket
  have huc : 0 < JointComputeFactorChoice.unitCost q a :=
    unit_cost_pos Anet (1 / β - 1) wnet l q a hAnet (by linarith)
      hq hprices hwnet ha hused
  obtain ⟨w, r, p, C, cons, invG, hjoint, hC, -⟩ :=
    JointGoodsLabourComputeClearing.existence_conditional
      (κ := G) A α γ K L
      (γ * ComputeAugmentedProduction.Y A α γ K L
        (FirmOptimalComputeDemand.Cstar A α γ K L
          (JointComputeFactorChoice.unitCost q a))) q a hA hK hL hγ
      (by linarith) huc rfl
  have hclear : VectorPriceClearing Anet (1 / β - 1) wnet l d q a
      A α γ K L C w r p cons invG
      (γ * ComputeAugmentedProduction.Y A α γ K L
        (FirmOptimalComputeDemand.Cstar A α γ K L
          (JointComputeFactorChoice.unitCost q a))) :=
    ⟨hq, hprices, hbasket, hjoint⟩
  have hid := vector_clearing_identities Anet (1 / β - 1) wnet l d
    q a A α γ K L C w r p cons invG _ hAnet (by linarith) hwnet ha
    hused hA hα hγ hαγ hK hL hclear
  refine ⟨wnet, q, w, r, p, C, cons, invG, _, hclear, hwnet, huc,
    hid.1, hid.2.2.1, hid.2.2.2.2.2.2.1, hid.2.2.2.2.2.2.2,
    hid.2.2.2.1, hid.2.2.2.2.1, hid.2.2.2.2.2.1, ?_⟩
  intro wnet' q' hq' hprices' hbasket'
  have hpair : (wnet', q') = (wnet, q) :=
    huniq (wnet', q') ⟨hq', hprices', hbasket'⟩
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

#print axioms EndogenousFactorAndGoodsPrices.derived_vector_prices

/-- The headline at one package: every derived price and
quantity of `derived_vector_prices` in a single structure, so
a downstream stage — in particular the Stage 1320 draft's
binding regime, once integrated — takes one tuple rather
than re-supplying prices. Each field carries its own type on
its own line. -/
structure DerivedPricePackage (Anet : G → G → ℝ) (l d a : G → ℝ)
    (β A α γ K L : ℝ) where
  wnet : ℝ
  q : G → ℝ
  w : ℝ
  r : ℝ
  p : ℝ
  C : ℝ
  cons : ℝ
  invG : ℝ
  Mh : ℝ
  clearing : VectorPriceClearing Anet (1 / β - 1) wnet l d q a
    A α γ K L C w r p cons invG Mh
  wnet_pos : 0 < wnet
  unit_cost_positive : 0 < JointComputeFactorChoice.unitCost q a
  price_eq_unit_cost : p = JointComputeFactorChoice.unitCost q a
  quantity_pos : 0 < C
  wage_pos : 0 < w
  rent_pos : 0 < r
  euler : w * L + r * K + p * C
    = ComputeAugmentedProduction.Y A α γ K L C
  spending_share : Mh
    = γ * ComputeAugmentedProduction.Y A α γ K L C
  split : cons + invG = w * L + r * K
  prices_unique : ∀ wnet' : ℝ, ∀ q' : G → ℝ,
    (∀ j : G, 0 ≤ q' j) →
    NetworkPrices.Prices Anet (1 / β - 1) wnet' l q' →
    ((∑ g : G, q' g * d g) = 1 → wnet' = wnet ∧ q' = q)

#print axioms EndogenousFactorAndGoodsPrices.DerivedPricePackage

/-- **Headline package exists.** Under exactly the hypotheses
of `derived_vector_prices`, the derived prices and quantities
exist as one `DerivedPricePackage`. Nothing further is
supplied and nothing further is claimed: this is the same
slack-regime content, packaged. -/
theorem derived_package_exists (Anet : G → G → ℝ) (l d a : G → ℝ)
    (β A α γ K L : ℝ)
    (hAnet : ∀ g j : G, 0 ≤ Anet g j)
    (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hP : SelfReproduction.Productive
      (NetworkPrices.M (1 / β - 1) Anet))
    (hl : ∀ j : G, 0 ≤ l j)
    (hv : ∀ p₁ : G → ℝ,
      NetworkPrices.Prices Anet (1 / β - 1) 1 l p₁ →
        0 < ∑ g : G, p₁ g * d g)
    (ha : ∀ j : G, 0 ≤ a j)
    (hused : ∃ j0 : G, 0 < a j0 ∧ 0 < l j0)
    (hA : 0 < A) (hα : 0 < α) (hγ : 0 < γ) (hαγ : α + γ < 1)
    (hK : 0 < K) (hL : 0 < L) :
    Nonempty (DerivedPricePackage Anet l d a β A α γ K L) := by
  obtain ⟨wnet, q, w, r, p, C, cons, invG, Mh, hclear, hwnet,
    huc, hp, hC, hw, hr, heuler, hspend, hsplit, huniq⟩ :=
    derived_vector_prices Anet l d a β A α γ K L hAnet hβ hβ1 hP
      hl hv ha hused hA hα hγ hαγ hK hL
  exact ⟨⟨wnet, q, w, r, p, C, cons, invG, Mh, hclear, hwnet, huc,
    hp, hC, hw, hr, heuler, hspend, hsplit, huniq⟩⟩

#print axioms EndogenousFactorAndGoodsPrices.derived_package_exists

/-- **Non-vacuity witness.** Two goods at `Anet ≡ 1 / 8`,
`l ≡ d ≡ a ≡ 1`, patience `β = 1 / 2` so the return is `1`,
compute primitives `A = 2`, `α = 1 / 4`, `γ = 1 / 2`,
`K = L = 1`. The derived network wage is `1 / 4`, every input
price is `1 / 2`, and the compute price — the derived unit
cost — is `1`, with positive quantity, wage and rent. Every
hypothesis of the headline is discharged at these values. -/
theorem witness_derived_prices :
    ∃ wnet : ℝ, ∃ q : Fin 2 → ℝ, ∃ w r p C cons invG Mh : ℝ,
      VectorPriceClearing (fun _ _ : Fin 2 => 1 / 8) (1 / (1 / 2) - 1)
          wnet (fun _ : Fin 2 => 1) (fun _ : Fin 2 => 1) q
          (fun _ : Fin 2 => 1) 2 (1 / 4) (1 / 2) 1 1 C w r p cons
          invG Mh ∧
        wnet = 1 / 4 ∧ q = (fun _ : Fin 2 => 1 / 2) ∧ p = 1 ∧
        0 < C ∧ 0 < w ∧ 0 < r := by
  have hP : SelfReproduction.Productive
      (NetworkPrices.M (1 / (1 / 2 : ℝ) - 1)
        (fun _ _ : Fin 2 => 1 / 8)) := by
    refine ⟨fun _ : Fin 2 => 1, fun g => one_pos, fun g => ?_⟩
    show SelfReproduction.mulVec
        (NetworkPrices.M (1 / (1 / 2 : ℝ) - 1)
          (fun _ _ : Fin 2 => 1 / 8)) (fun _ : Fin 2 => 1) g < 1
    norm_num [SelfReproduction.mulVec, NetworkPrices.M,
      Fin.sum_univ_two]
  have hv : ∀ p₁ : Fin 2 → ℝ,
      NetworkPrices.Prices (fun _ _ : Fin 2 => 1 / 8)
          (1 / (1 / 2 : ℝ) - 1) 1 (fun _ : Fin 2 => 1) p₁ →
        0 < ∑ g : Fin 2, p₁ g * (fun _ : Fin 2 => (1 : ℝ)) g := by
    intro p₁ hp₁
    have h0 := hp₁ 0
    have h1 := hp₁ 1
    unfold NetworkPrices.Prices SelfReproduction.vecMul at h0 h1
    simp [Fin.sum_univ_two] at h0 h1
    rw [Fin.sum_univ_two]
    simp only [mul_one]
    linarith
  obtain ⟨wnet, q, w, r, p, C, cons, invG, Mh, hclear, -, -, hp,
    hC, hw, hr, -, -, -, huniq⟩ := derived_vector_prices
    (fun _ _ : Fin 2 => 1 / 8) (fun _ : Fin 2 => 1)
    (fun _ : Fin 2 => 1) (fun _ : Fin 2 => 1) (1 / 2) 2 (1 / 4)
    (1 / 2) 1 1 (fun g j => by norm_num) (by norm_num)
    (by norm_num) hP (fun j => by norm_num) hv
    (fun j => by norm_num) ⟨0, one_pos, one_pos⟩ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
  have hvals : (1 / 4 : ℝ) = wnet ∧ (fun _ : Fin 2 => (1 / 2 : ℝ))
      = q := by
    refine huniq (1 / 4) (fun _ : Fin 2 => 1 / 2)
      (fun j => by norm_num) ?_ ?_
    · intro j
      show (1 / 2 : ℝ) = (1 + (1 / (1 / 2 : ℝ) - 1))
          * SelfReproduction.vecMul (fun _ : Fin 2 => 1 / 2)
            (fun _ _ : Fin 2 => 1 / 8) j + (1 / 4) * 1
      norm_num [SelfReproduction.vecMul, Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_two]
  refine ⟨wnet, q, w, r, p, C, cons, invG, Mh, hclear,
    hvals.1.symm, hvals.2.symm, ?_, hC, hw, hr⟩
  rw [hp, ← hvals.2]
  unfold JointComputeFactorChoice.unitCost
  norm_num [Fin.sum_univ_two]

#print axioms EndogenousFactorAndGoodsPrices.witness_derived_prices

/-- **Package witness.** The same concrete economy as
`witness_derived_prices`, packaged: a `DerivedPricePackage`
exists at two goods, `Anet ≡ 1 / 8`, `l ≡ d ≡ a ≡ 1`,
`β = 1 / 2`, `A = 2`, `α = 1 / 4`, `γ = 1 / 2`, `K = L = 1`,
with network wage `1 / 4`, input prices `1 / 2` and compute
price `1`. The package form is therefore non-vacuous, not
only the existential form. -/
theorem witness_derived_package :
    ∃ pkg : DerivedPricePackage (fun _ _ : Fin 2 => 1 / 8)
        (fun _ : Fin 2 => 1) (fun _ : Fin 2 => 1)
        (fun _ : Fin 2 => 1) (1 / 2) 2 (1 / 4) (1 / 2) 1 1,
      pkg.wnet = 1 / 4 ∧ pkg.q = (fun _ : Fin 2 => 1 / 2) ∧
        pkg.p = 1 ∧ 0 < pkg.C ∧ 0 < pkg.w ∧ 0 < pkg.r := by
  obtain ⟨wnet, q, w, r, p, C, cons, invG, Mh, hclear, hwnet,
    hq, hp, hC, hw, hr⟩ := witness_derived_prices
  have huc : 0 < JointComputeFactorChoice.unitCost q
      (fun _ : Fin 2 => 1) := by
    rw [← hclear.joint_clearing.price_cost, hp]
    norm_num
  have hid := vector_clearing_identities (fun _ _ : Fin 2 => 1 / 8)
    (1 / (1 / 2 : ℝ) - 1) wnet (fun _ : Fin 2 => 1)
    (fun _ : Fin 2 => 1) q (fun _ : Fin 2 => 1) 2 (1 / 4) (1 / 2)
    1 1 C w r p cons invG Mh (fun g j => by norm_num)
    (by norm_num) (by rw [hwnet]; norm_num)
    (fun j => by norm_num) ⟨0, one_pos, one_pos⟩ (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
    hclear
  refine ⟨⟨wnet, q, w, r, p, C, cons, invG, Mh, hclear,
    by rw [hwnet]; norm_num, huc,
    hclear.joint_clearing.price_cost, hC, hw, hr, hid.2.2.2.1,
    hid.2.2.2.2.1, hid.2.2.2.2.2.1, ?_⟩, hwnet, hq, hp, hC, hw,
    hr⟩
  intro wnet' q' hq' hprices' hbasket'
  have hP : SelfReproduction.Productive
      (NetworkPrices.M (1 / (1 / 2 : ℝ) - 1)
        (fun _ _ : Fin 2 => 1 / 8)) := by
    refine ⟨fun _ : Fin 2 => 1, fun g => one_pos, fun g => ?_⟩
    show SelfReproduction.mulVec
        (NetworkPrices.M (1 / (1 / 2 : ℝ) - 1)
          (fun _ _ : Fin 2 => 1 / 8)) (fun _ : Fin 2 => 1) g < 1
    norm_num [SelfReproduction.mulVec, NetworkPrices.M,
      Fin.sum_univ_two]
  have hscale : q' = fun j : Fin 2 => wnet' * (2 : ℝ) := by
    have hp₁ : NetworkPrices.Prices (fun _ _ : Fin 2 => 1 / 8)
        (1 / (1 / 2 : ℝ) - 1) 1 (fun _ : Fin 2 => 1)
        (fun _ : Fin 2 => 2) := by
      intro j
      show (2 : ℝ) = (1 + (1 / (1 / 2 : ℝ) - 1))
          * SelfReproduction.vecMul (fun _ : Fin 2 => 2)
            (fun _ _ : Fin 2 => 1 / 8) j + 1 * 1
      norm_num [SelfReproduction.vecMul, Fin.sum_univ_two]
    have h := NetworkPrices.prices_scale
      (A := fun _ _ : Fin 2 => (1 / 8 : ℝ))
      (π := 1 / (1 / 2 : ℝ) - 1) (w := wnet')
      (l := fun _ : Fin 2 => 1) (p := q')
      (p₁ := fun _ : Fin 2 => 2) (fun g j => by norm_num)
      (by norm_num) hP hp₁ hprices'
    rw [h]
    funext j
    ring
  have hw' : wnet' = 1 / 4 := by
    have hb : (∑ g : Fin 2, q' g * (1 : ℝ)) = 1 := hbasket'
    rw [hscale, Fin.sum_univ_two] at hb
    simp only [mul_one] at hb
    linarith
  refine ⟨hw'.trans hwnet.symm, ?_⟩
  rw [hscale, hw', hq]
  funext j
  norm_num

#print axioms EndogenousFactorAndGoodsPrices.witness_derived_package

end EndogenousFactorAndGoodsPrices

end
