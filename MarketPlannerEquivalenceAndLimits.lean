/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SecondWelfare
import EfficientIsOwnership

/-!
# Market--planner equivalence and its limits (Stage 1391)

Roadmap 1367--1416, Milestone 15 (1387--1391), Stage 1391, the milestone
capstone: when decentralised markets reproduce efficient allocations and when
institutional constraints prevent that. The landed base already separates a
convex open aggregate better set from an efficient aggregate by a nonzero
supporting price vector (`SecondWelfare.supporting_prices_of_separation`,
Stage 237) and shows that, for homothetic utility with a strict
supergradient, an efficient allocation is a division of ownership of the
aggregate endowment (`EfficientIsOwnership.efficient_is_ownership`,
Stage 268). Neighbouring stages built decentralised implementation (1387),
price discovery (1388), incentive-compatible allocation (1389) and coalition
stability with market entry (1390). No landed stage states the two welfare
directions in one place together with the institutional wedges that break
them: externalities not priced, lump-sum transfers capped, price caps
binding, and fixed costs that no linear price supports. This stage builds
that join.

Three layers. The general layer is a finite exchange economy: finitely many
households, finitely many goods, utilities, endowments, prices. A weighted
planner optimum with strictly positive weights is Pareto efficient; a market
allocation that is budget-feasible and such that every weakly preferred
bundle costs at least the endowment value and every strictly preferred
bundle costs more is Pareto efficient (first welfare direction); and an
allocation supported by prices -- every strictly preferred bundle costs
more than the allocation itself -- is decentralised by incomes equal to the
value of the allocation, with transfers against endowment values summing to
zero under exact feasibility (second welfare direction). The restricted
layer is one quadratic market: benefit intercept `a`, cost intercept `c`,
externality `e` per unit, institutional wedge `tau` between buyer and seller
price, a price cap, and a two-household transfer problem with incomes,
planner consumption and a transfer cap. The third layer is a fixed-cost
example where the planner optimum exists and no linear price supports it.

**Results.**

* `weighted_planner_pareto`: a planner allocation maximising a weighted sum
  of utilities with every weight strictly positive, over any feasible set,
  is Pareto efficient. Positive weights are the hypothesis that does the
  work; the NEGATIVE layer shows what caps and wedges do instead.
* `first_welfare`: budget feasibility plus the two cost conditions on
  weakly and strictly preferred bundles, with non-negative prices and
  aggregate feasibility of any rival allocation, imply no rival Pareto
  dominates the market allocation. Markets reproduce an efficient
  allocation exactly under these stated conditions, no more.
* `second_welfare_decentralisation`: price support decentralises the
  allocation at incomes equal to its value: each household's allocation is
  budget-exact and optimal in its budget, and the transfers against
  endowment values sum to zero when aggregate consumption equals aggregate
  endowment good by good. Efficiency is implementable by prices plus
  transfers, and the transfer is named, not assumed away.
* `planner_market_equivalence`: in the quadratic market the buyer price
  minus the seller price is exactly the wedge, demand and supply equations
  hold at the market quantity, market and planner quantities agree exactly
  when the wedge equals the externality, and the welfare loss against the
  planner quantity is exactly `(e - tau) ^ 2 / 4`, zero exactly at
  `tau = e` and strictly positive otherwise.
* `externality_and_pigou`: with a positive externality and no wedge the
  market overproduces by `e / 2` and loses `e ^ 2 / 4`; a wedge equal to
  the externality (the Pigouvian case) restores the planner quantity
  exactly; a wedge above the externality underproduces by
  `(tau - e) / 2`. The sign of the quantity error is the sign of
  `e - tau`, with no other cases.
* `wedge_comparative_statics`: raising the wedge strictly lowers quantity,
  raises the buyer price and lowers the seller price, each by half the
  wedge change; the welfare loss is symmetric around the Pigouvian wedge,
  so over- and under-correction by the same amount cost the same.
* `transfer_implementation`: with planner consumption and incomes both
  exhausting total output, the second household's required transfer is the
  negative of the first's; implementation under a transfer cap holds
  exactly when the absolute required transfer is at most the cap; with a
  zero cap it holds exactly when planner consumption already equals
  income. Redistribution is a quantity with a bound, not a free operation.
* `price_cap_limit`: at a capped price, demand minus supply is
  `a + c - 2 * priceCap`, strictly positive exactly when the cap is below
  the undistorted price `(a + c) / 2`; a binding cap creates a shortage of
  exactly that size and the traded quantity is the supply side.
* `market_planner_equivalence_and_limits` (headline): the general first
  and second welfare directions, quantity equivalence exactly at
  `tau = e` with the quadratic loss, transfer implementation exactly
  inside the cap, and shortage exactly under a binding price cap --
  joining decentralised implementation (1387), price discovery (1388),
  incentive-compatible allocation (1389) and coalition stability (1390)
  by theme, neighbouring stages prose-cited only, not imported.
* `unpriced_externality_NEGATIVE` (NEGATIVE): a positive externality with
  no wedge breaks market--planner equivalence in every such market, not
  only in the witness: quantity strictly above the planner quantity and
  strictly positive welfare loss. The universal that decentralised
  quantity equals planner quantity is false.
* `transfer_cap_NEGATIVE` (NEGATIVE): the witness planner allocation
  requires a transfer of `3` against a cap of `1`, so it is not
  implementable by prices plus capped transfers even though it is
  efficient and supported; the universal that every supported efficient
  allocation is implementable under any cap is false.
* `fixed_cost_no_support_NEGATIVE` (NEGATIVE): with a fixed cost the
  planner optimum is quantity `2` with welfare `1`, strictly above
  shutdown, yet no price both induces demand `2` and leaves the firm
  non-negative profit: demand `2` forces price `2`, where profit is `-1`.
  Non-convexity breaks linear price support itself, not only its size.
* `cited_welfare_legs`: landed legs cited whole -- supporting prices from
  separation of the aggregate better set (Stage 237), and efficient
  allocations as ownership divisions under homothetic utility
  (Stage 268).
* `witness_concrete`: benefit intercept `10`, cost intercept `2`,
  externality `2`, wedge `0`, price cap `5`, total output `12`, incomes
  `4` and `8`, planner consumption `7` and `5`, transfer cap `1`:
  planner quantity `3`, market quantity `4`, welfare loss `1`, buyer and
  seller price `6`, shortage at the cap `2`, required transfer `3` above
  the cap; the Pigouvian variant with wedge `2` has quantity `3`, buyer
  price `7`, seller price `5`, loss `0`; the undistorted variant with no
  externality and no wedge has quantity `4` and loss `0`.

**Supplied:** utilities, feasible set and planner weights in the general
layer; prices, endowments and the cost conditions on preferred bundles;
benefit and cost intercepts, externality, wedge, price cap, total output,
incomes, planner consumption and transfer cap in the restricted layer; the
fixed-cost benefit and cost numbers. **Derived:** Pareto efficiency of
positive-weight planner optima, both welfare directions with the transfer
accounting, the quantity error and quadratic welfare loss, the Pigouvian
restoration and over-correction signs, wedge comparative statics, the
transfer-cap implementation boundary, the price-cap shortage, and all
three NEGATIVEs.

**Built on.** `SecondWelfare` (237), `EfficientIsOwnership` (268), cited
as proved there, not re-derived. Neighbouring Milestone 15 stages
1387--1390 are prose-cited only, not imported.

**Status: PARTIAL.** The general welfare directions are complete as stated
for finite exchange economies under the supplied cost conditions on
preferred bundles; the restricted layer is complete for the quadratic
one-market class and the two-household transfer problem. Not yet joined:
deriving the cost conditions from continuity, convexity and local
non-satiation of preferences rather than supplying them; production sets
and firm ownership inside the general layer; incomplete markets and
missing contingent claims as a wedge; asymmetric information and moral
hazard wedges (1389); market power and markup wedges from strategic firms;
public goods and free-riding (1397); dynamic planner--market equivalence
along paths rather than at one allocation; the supporting-price
non-negativity and transfer construction from separation inside this
module rather than cited; join to landed GE existence.

**Not claimed.** Market allocations are not claimed efficient without the
stated conditions -- the NEGATIVEs prove they need not be; planner
allocations are not claimed implementable without the transfers the
theorem names; the Pigouvian wedge is an accounting identity in this
quadratic class, not a policy recommendation for any real externality;
welfare loss is measured in the model's surplus units, not in any real
currency; no number about any real economy, market or institution.
-/

namespace MarketPlannerEquivalenceAndLimits

noncomputable section

open scoped BigOperators

/-- One allocation Pareto dominates another when every household is
weakly better off and at least one is strictly better off. -/
def ParetoDominates {ι S : Type*} (u : ι → (S → ℝ) → ℝ)
    (x y : ι → S → ℝ) : Prop :=
  (∀ i : ι, u i (x i) ≤ u i (y i)) ∧
    ∃ i : ι, u i (x i) < u i (y i)

#print axioms MarketPlannerEquivalenceAndLimits.ParetoDominates

/-- An allocation is Pareto efficient in a feasible set when it is
feasible and no feasible allocation Pareto dominates it. -/
def ParetoEfficient {ι S : Type*} (u : ι → (S → ℝ) → ℝ)
    (F : Set (ι → S → ℝ)) (x : ι → S → ℝ) : Prop :=
  x ∈ F ∧ ∀ y : ι → S → ℝ, y ∈ F → ¬ ParetoDominates u x y

#print axioms MarketPlannerEquivalenceAndLimits.ParetoEfficient

/-- The value of a bundle at prices `p`: the price-weighted sum over
goods. -/
def value {S : Type*} [Fintype S] (p z : S → ℝ) : ℝ :=
  ∑ s, p s * z s

#print axioms MarketPlannerEquivalenceAndLimits.value

/-- The restricted quadratic market with its institutional
constraints. Each field on its own line with its own type. -/
structure PlannerMarket where
  benefitIntercept : ℝ
  costIntercept : ℝ
  externality : ℝ
  wedge : ℝ
  priceCap : ℝ
  totalOutput : ℝ
  income1 : ℝ
  income2 : ℝ
  planner1 : ℝ
  planner2 : ℝ
  transferCap : ℝ

#print axioms MarketPlannerEquivalenceAndLimits.PlannerMarket

/-- Private surplus at quantity `q`: benefit
`a * q - q ^ 2 / 2` minus cost `c * q + q ^ 2 / 2`. -/
def privateSurplus (m : PlannerMarket) (q : ℝ) : ℝ :=
  (m.benefitIntercept - m.costIntercept) * q - q ^ 2

#print axioms MarketPlannerEquivalenceAndLimits.privateSurplus

/-- Social welfare at quantity `q`: private surplus minus the
externality `e * q`. -/
def socialWelfare (m : PlannerMarket) (q : ℝ) : ℝ :=
  (m.benefitIntercept - m.costIntercept - m.externality) * q - q ^ 2

#print axioms MarketPlannerEquivalenceAndLimits.socialWelfare

/-- Planner quantity: marginal social benefit equals marginal cost,
`a - q - e = c + q`. -/
def plannerQuantity (m : PlannerMarket) : ℝ :=
  (m.benefitIntercept - m.costIntercept - m.externality) / 2

#print axioms MarketPlannerEquivalenceAndLimits.plannerQuantity

/-- Market quantity under the wedge: buyer price minus seller price
equals the wedge, `a - q - (c + q) = tau`. -/
def marketQuantity (m : PlannerMarket) : ℝ :=
  (m.benefitIntercept - m.costIntercept - m.wedge) / 2

#print axioms MarketPlannerEquivalenceAndLimits.marketQuantity

/-- Buyer price at the market quantity: marginal benefit
`a - q`. -/
def buyerPrice (m : PlannerMarket) : ℝ :=
  (m.benefitIntercept + m.costIntercept + m.wedge) / 2

#print axioms MarketPlannerEquivalenceAndLimits.buyerPrice

/-- Seller price at the market quantity: marginal cost `c + q`. -/
def sellerPrice (m : PlannerMarket) : ℝ :=
  (m.benefitIntercept + m.costIntercept - m.wedge) / 2

#print axioms MarketPlannerEquivalenceAndLimits.sellerPrice

/-- Welfare loss of the market quantity against the planner
quantity, in surplus units. -/
def welfareLoss (m : PlannerMarket) : ℝ :=
  socialWelfare m (plannerQuantity m) -
    socialWelfare m (marketQuantity m)

#print axioms MarketPlannerEquivalenceAndLimits.welfareLoss

/-- Demand at a price `p` in the undistorted market: `a - p`. -/
def demandAt (m : PlannerMarket) (p : ℝ) : ℝ :=
  m.benefitIntercept - p

#print axioms MarketPlannerEquivalenceAndLimits.demandAt

/-- Supply at a price `p` in the undistorted market: `p - c`. -/
def supplyAt (m : PlannerMarket) (p : ℝ) : ℝ :=
  p - m.costIntercept

#print axioms MarketPlannerEquivalenceAndLimits.supplyAt

/-- Required transfer to the first household: planner consumption
minus income, at unit price. -/
def requiredTransfer (m : PlannerMarket) : ℝ :=
  m.planner1 - m.income1

#print axioms MarketPlannerEquivalenceAndLimits.requiredTransfer

/-- The planner allocation is implementable under the transfer cap
when planner consumption and incomes exhaust total output and the
absolute required transfer is at most the cap. -/
def Implementable (m : PlannerMarket) : Prop :=
  m.planner1 + m.planner2 = m.totalOutput ∧
    m.income1 + m.income2 = m.totalOutput ∧
    |requiredTransfer m| ≤ m.transferCap

#print axioms MarketPlannerEquivalenceAndLimits.Implementable

/-- Fixed-cost welfare: benefit `4 * q - q ^ 2 / 2` minus cost
`3 + q ^ 2 / 2` when producing, zero at shutdown. -/
def fixedCostWelfare (q : ℝ) : ℝ :=
  if q = 0 then 0 else 4 * q - q ^ 2 - 3

#print axioms MarketPlannerEquivalenceAndLimits.fixedCostWelfare

/-- Fixed-cost firm profit at price `p` and quantity `q`: revenue
minus `3 + q ^ 2 / 2` when producing, zero at shutdown. -/
def fixedCostProfit (p q : ℝ) : ℝ :=
  if q = 0 then 0 else p * q - (3 + q ^ 2 / 2)

#print axioms MarketPlannerEquivalenceAndLimits.fixedCostProfit

/-- Witness market: benefit intercept `10`, cost intercept `2`,
externality `2`, no wedge, price cap `5`, total output `12`, incomes
`4` and `8`, planner consumption `7` and `5`, transfer cap `1`. -/
def witnessMarket : PlannerMarket where
  benefitIntercept := 10
  costIntercept := 2
  externality := 2
  wedge := 0
  priceCap := 5
  totalOutput := 12
  income1 := 4
  income2 := 8
  planner1 := 7
  planner2 := 5
  transferCap := 1

#print axioms MarketPlannerEquivalenceAndLimits.witnessMarket

/-- Pigouvian variant of the witness: wedge equal to the
externality, `2`. -/
def pigouMarket : PlannerMarket where
  benefitIntercept := 10
  costIntercept := 2
  externality := 2
  wedge := 2
  priceCap := 5
  totalOutput := 12
  income1 := 4
  income2 := 8
  planner1 := 7
  planner2 := 5
  transferCap := 1

#print axioms MarketPlannerEquivalenceAndLimits.pigouMarket

/-- Undistorted variant: no externality and no wedge. -/
def undistortedMarket : PlannerMarket where
  benefitIntercept := 10
  costIntercept := 2
  externality := 0
  wedge := 0
  priceCap := 6
  totalOutput := 12
  income1 := 7
  income2 := 5
  planner1 := 7
  planner2 := 5
  transferCap := 0

#print axioms MarketPlannerEquivalenceAndLimits.undistortedMarket

/-- **Positive-weight planner optima are Pareto efficient.** If an
allocation maximises the weighted sum of utilities over a feasible
set and every weight is strictly positive, no feasible allocation
Pareto dominates it: domination would strictly raise the weighted
sum, term by term. -/
theorem weighted_planner_pareto {ι S : Type*} [Fintype ι]
    (u : ι → (S → ℝ) → ℝ) (F : Set (ι → S → ℝ))
    (w : ι → ℝ) (hw : ∀ i : ι, 0 < w i)
    (x : ι → S → ℝ) (hxF : x ∈ F)
    (hmax : ∀ y : ι → S → ℝ, y ∈ F →
      ∑ i, w i * u i (x i) ≥ ∑ i, w i * u i (y i)) :
    ParetoEfficient u F x := by
  refine ⟨hxF, ?_⟩
  intro y hyF hdom
  obtain ⟨hweak, i0, hstrict⟩ := hdom
  have hlt : ∑ i, w i * u i (x i) < ∑ i, w i * u i (y i) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_left (hweak i) (hw i).le
    · exact ⟨i0, Finset.mem_univ i0,
        mul_lt_mul_of_pos_left hstrict (hw i0)⟩
  have hge := hmax y hyF
  linarith

#print axioms MarketPlannerEquivalenceAndLimits.weighted_planner_pareto

/-- **First welfare direction.** With non-negative prices, if every
household's allocation is budget-feasible against its endowment,
every weakly preferred bundle costs at least the endowment value and
every strictly preferred bundle costs strictly more, then no
aggregate-feasible rival allocation Pareto dominates the market
allocation: the rival's total value would exceed the endowment
value, while aggregate feasibility at non-negative prices bounds it
by the endowment value. -/
theorem first_welfare {ι S : Type*} [Fintype ι] [Fintype S]
    (u : ι → (S → ℝ) → ℝ) (p : S → ℝ) (hp : ∀ s : S, 0 ≤ p s)
    (ω x : ι → S → ℝ)
    (hbudget : ∀ i : ι, value p (x i) ≤ value p (ω i))
    (hweak : ∀ (i : ι) (z : S → ℝ), u i (x i) ≤ u i z →
      value p (ω i) ≤ value p z)
    (hstrict : ∀ (i : ι) (z : S → ℝ), u i (x i) < u i z →
      value p (ω i) < value p z)
    (y : ι → S → ℝ)
    (hfeas : ∀ s : S, ∑ i, y i s ≤ ∑ i, ω i s) :
    ¬ ParetoDominates u x y ∧
      (∑ i, value p (x i) ≤ ∑ i, value p (ω i)) ∧
      (∑ i, value p (y i) ≤ ∑ i, value p (ω i)) ∧
      (ParetoDominates u x y →
        ∑ i, value p (ω i) < ∑ i, value p (y i)) := by
  have hswap : ∀ z : ι → S → ℝ,
      ∑ i, value p (z i) = ∑ s, p s * ∑ i, z i s := by
    intro z
    unfold value
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum ..).symm)
  have hvalue : ∑ i, value p (y i) ≤ ∑ i, value p (ω i) := by
    rw [hswap y, hswap ω]
    exact Finset.sum_le_sum (fun s _ =>
      mul_le_mul_of_nonneg_left (hfeas s) (hp s))
  have hdom_value : ParetoDominates u x y →
      ∑ i, value p (ω i) < ∑ i, value p (y i) := by
    intro hdom
    obtain ⟨hweaky, i0, hstricty⟩ := hdom
    apply Finset.sum_lt_sum
    · intro i _
      exact hweak i (y i) (hweaky i)
    · exact ⟨i0, Finset.mem_univ i0, hstrict i0 (y i0) hstricty⟩
  refine ⟨fun hdom => by
    have hlt := hdom_value hdom
    linarith, Finset.sum_le_sum (fun i _ => hbudget i),
    hvalue, hdom_value⟩

#print axioms MarketPlannerEquivalenceAndLimits.first_welfare

/-- **Second welfare direction: support decentralises.** If every
strictly preferred bundle costs strictly more than the allocation
itself, then incomes equal to the value of the allocation make each
household's allocation budget-exact and optimal in its budget; and
under exact aggregate feasibility the transfers against endowment
values sum to zero. Efficiency is implementable by prices plus
exactly these transfers. -/
theorem second_welfare_decentralisation {ι S : Type*}
    [Fintype ι] [Fintype S]
    (u : ι → (S → ℝ) → ℝ) (p : S → ℝ) (ω x : ι → S → ℝ)
    (hsupport : ∀ (i : ι) (z : S → ℝ), u i (x i) < u i z →
      value p (x i) < value p z)
    (hfeas : ∀ s : S, ∑ i, x i s = ∑ i, ω i s) :
    (∀ (i : ι) (z : S → ℝ), value p z ≤ value p (x i) →
      u i z ≤ u i (x i)) ∧
    (∑ i, (value p (x i) - value p (ω i)) = 0) ∧
    (∑ i, value p (x i) = ∑ i, value p (ω i)) := by
  have hswap : ∀ z : ι → S → ℝ,
      ∑ i, value p (z i) = ∑ s, p s * ∑ i, z i s := by
    intro z
    unfold value
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum ..).symm)
  have htotal : ∑ i, value p (x i) = ∑ i, value p (ω i) := by
    rw [hswap x, hswap ω]
    exact Finset.sum_congr rfl (fun s _ => by rw [hfeas s])
  refine ⟨?_, ?_, htotal⟩
  · intro i z hz
    by_contra hnot
    push Not at hnot
    have hlt := hsupport i z hnot
    linarith
  · rw [Finset.sum_sub_distrib, htotal, sub_self]

#print axioms MarketPlannerEquivalenceAndLimits.second_welfare_decentralisation

/-- **Planner--market equivalence in the quadratic market.** Buyer
price minus seller price is the wedge; demand and supply equations
hold at the market quantity; market quantity minus planner quantity
is `(e - tau) / 2`, so the quantities agree exactly when the wedge
equals the externality; social welfare is maximised at the planner
quantity with the exact quadratic gap; and the welfare loss is
`(e - tau) ^ 2 / 4`, zero exactly at `tau = e`, strictly positive
otherwise. -/
theorem planner_market_equivalence {m : PlannerMarket} :
    (buyerPrice m - sellerPrice m = m.wedge) ∧
    (m.benefitIntercept - marketQuantity m = buyerPrice m) ∧
    (m.costIntercept + marketQuantity m = sellerPrice m) ∧
    (marketQuantity m - plannerQuantity m
      = (m.externality - m.wedge) / 2) ∧
    (marketQuantity m = plannerQuantity m ↔
      m.wedge = m.externality) ∧
    (∀ q : ℝ, socialWelfare m (plannerQuantity m)
        - socialWelfare m q = (q - plannerQuantity m) ^ 2) ∧
    (∀ q : ℝ, socialWelfare m q
        ≤ socialWelfare m (plannerQuantity m)) ∧
    (welfareLoss m = (m.externality - m.wedge) ^ 2 / 4) ∧
    (welfareLoss m = 0 ↔ m.wedge = m.externality) ∧
    (0 < welfareLoss m ↔ m.wedge ≠ m.externality) ∧
    (0 ≤ welfareLoss m) ∧
    (privateSurplus m (marketQuantity m)
      = socialWelfare m (marketQuantity m)
        + m.externality * marketQuantity m) := by
  unfold welfareLoss socialWelfare privateSurplus buyerPrice
    sellerPrice marketQuantity plannerQuantity
  refine ⟨by ring, by ring, by ring, by ring,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    fun q => by ring, fun q => by
      have hsq : 0 ≤ (q - (m.benefitIntercept - m.costIntercept
          - m.externality) / 2) ^ 2 := sq_nonneg _
      nlinarith [hsq],
    by ring, ⟨fun h => by
      have hsq : (m.externality - m.wedge) ^ 2 = 0 := by linarith
      have h0 : m.externality - m.wedge = 0 :=
        pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0) |>.mp hsq
      linarith, fun h => by rw [← h]; ring⟩,
    ⟨fun h hEq => by rw [hEq] at h; norm_num at h, fun hne => by
      have hpos : 0 < (m.externality - m.wedge) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
      linarith⟩,
    by nlinarith [sq_nonneg (m.externality - m.wedge)], by ring⟩

#print axioms MarketPlannerEquivalenceAndLimits.planner_market_equivalence

/-- **Externality, Pigouvian correction, over-correction.** A
positive externality with no wedge overproduces by `e / 2` with
loss `e ^ 2 / 4`; a wedge equal to the externality restores the
planner quantity with zero loss; a wedge above the externality
underproduces by `(tau - e) / 2` with strictly positive loss. The
sign of the quantity error is exactly the sign of `e - tau`. -/
theorem externality_and_pigou {m : PlannerMarket} :
    (0 < m.externality → m.wedge = 0 →
      plannerQuantity m < marketQuantity m ∧
      marketQuantity m - plannerQuantity m = m.externality / 2 ∧
      welfareLoss m = m.externality ^ 2 / 4 ∧
      0 < welfareLoss m) ∧
    (m.wedge = m.externality →
      marketQuantity m = plannerQuantity m ∧ welfareLoss m = 0) ∧
    (m.externality < m.wedge →
      marketQuantity m < plannerQuantity m ∧
      plannerQuantity m - marketQuantity m
        = (m.wedge - m.externality) / 2 ∧
      0 < welfareLoss m) ∧
    (plannerQuantity m < marketQuantity m ↔
      m.wedge < m.externality) ∧
    (marketQuantity m < plannerQuantity m ↔
      m.externality < m.wedge) := by
  unfold welfareLoss socialWelfare marketQuantity plannerQuantity
  refine ⟨fun he htau => ⟨by linarith, by linarith, by
      rw [htau]; ring, by
      rw [htau]
      have hpos : 0 < m.externality ^ 2 := sq_pos_of_pos he
      linarith⟩,
    fun h => ⟨by linarith, by rw [← h]; ring⟩,
    fun h => ⟨by linarith, by linarith, by
      have hpos : 0 < (m.externality - m.wedge) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt h))
      linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

#print axioms MarketPlannerEquivalenceAndLimits.externality_and_pigou

/-- **Wedge comparative statics.** Between two markets differing
only in the wedge, a strictly larger wedge strictly lowers quantity
by half the wedge increase, raises the buyer price and lowers the
seller price by the same half; and the welfare loss is symmetric
around the Pigouvian wedge: over- and under-correction by the same
amount `d` both lose `d ^ 2 / 4`. -/
theorem wedge_comparative_statics {m n : PlannerMarket}
    (ha : n.benefitIntercept = m.benefitIntercept)
    (hc : n.costIntercept = m.costIntercept)
    (_he : n.externality = m.externality) :
    (m.wedge < n.wedge → marketQuantity n < marketQuantity m ∧
      marketQuantity m - marketQuantity n
        = (n.wedge - m.wedge) / 2 ∧
      buyerPrice m < buyerPrice n ∧
      buyerPrice n - buyerPrice m = (n.wedge - m.wedge) / 2 ∧
      sellerPrice n < sellerPrice m ∧
      sellerPrice m - sellerPrice n = (n.wedge - m.wedge) / 2) ∧
    (∀ d : ℝ, m.wedge = m.externality + d →
      welfareLoss m = d ^ 2 / 4) ∧
    (∀ d : ℝ, m.wedge = m.externality - d →
      welfareLoss m = d ^ 2 / 4) := by
  have hloss := (planner_market_equivalence (m := m)).2.2.2.2.2.2.2.1
  unfold marketQuantity buyerPrice sellerPrice
  refine ⟨fun h => by
    rw [ha, hc]
    refine ⟨by linarith, by ring, by linarith, by ring,
      by linarith, by ring⟩,
    fun d hd => by rw [hloss, hd]; ring,
    fun d hd => by rw [hloss, hd]; ring⟩

#print axioms MarketPlannerEquivalenceAndLimits.wedge_comparative_statics

/-- **Transfer implementation boundary.** When planner consumption
and incomes both exhaust total output, the second household's
required transfer is the negative of the first's, so transfers are
budget-balanced; implementation holds exactly under the three
stated conditions, with a zero cap exactly when planner consumption
already equals income, and a cap at least the absolute required
transfer always suffices given the two exhaustion conditions. -/
theorem transfer_implementation {m : PlannerMarket} :
    (m.planner1 + m.planner2 = m.totalOutput →
      m.income1 + m.income2 = m.totalOutput →
      (m.planner2 - m.income2) = -requiredTransfer m ∧
      requiredTransfer m + (m.planner2 - m.income2) = 0) ∧
    (Implementable m ↔
      m.planner1 + m.planner2 = m.totalOutput ∧
      m.income1 + m.income2 = m.totalOutput ∧
      |requiredTransfer m| ≤ m.transferCap) ∧
    (m.planner1 + m.planner2 = m.totalOutput →
      m.income1 + m.income2 = m.totalOutput →
      m.transferCap = 0 →
      (Implementable m ↔ m.planner1 = m.income1)) ∧
    (m.planner1 + m.planner2 = m.totalOutput →
      m.income1 + m.income2 = m.totalOutput →
      |requiredTransfer m| ≤ m.transferCap →
      Implementable m) ∧
    (requiredTransfer m = m.planner1 - m.income1) := by
  unfold Implementable requiredTransfer
  refine ⟨fun hp hi => ⟨by linarith, by linarith⟩, Iff.rfl,
    fun hp hi hcap => ⟨fun h => by
      have habs := h.2.2
      rw [hcap] at habs
      have h0 : m.planner1 - m.income1 = 0 :=
        abs_nonpos_iff.mp habs
      linarith, fun h => ⟨hp, hi, by rw [hcap, h]; simp⟩⟩,
    fun hp hi hcap => ⟨hp, hi, hcap⟩, rfl⟩

#print axioms MarketPlannerEquivalenceAndLimits.transfer_implementation

/-- **Price-cap shortage.** In the undistorted market, demand minus
supply at the capped price is `a + c - 2 * priceCap`, strictly
positive exactly when the cap is below the undistorted price
`(a + c) / 2`, zero exactly at it, and the traded quantity under a
binding cap is the supply side, strictly below demand. -/
theorem price_cap_limit {m : PlannerMarket} :
    (demandAt m m.priceCap - supplyAt m m.priceCap
      = m.benefitIntercept + m.costIntercept
        - 2 * m.priceCap) ∧
    (supplyAt m m.priceCap < demandAt m m.priceCap ↔
      m.priceCap
        < (m.benefitIntercept + m.costIntercept) / 2) ∧
    (demandAt m m.priceCap = supplyAt m m.priceCap ↔
      m.priceCap
        = (m.benefitIntercept + m.costIntercept) / 2) ∧
    (m.priceCap < (m.benefitIntercept + m.costIntercept) / 2 →
      0 < demandAt m m.priceCap - supplyAt m m.priceCap ∧
      supplyAt m m.priceCap < demandAt m m.priceCap) ∧
    (demandAt m ((m.benefitIntercept + m.costIntercept) / 2)
      = (m.benefitIntercept - m.costIntercept) / 2) ∧
    (supplyAt m ((m.benefitIntercept + m.costIntercept) / 2)
      = (m.benefitIntercept - m.costIntercept) / 2) := by
  unfold demandAt supplyAt
  refine ⟨by ring, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    fun h => ⟨by linarith, by linarith⟩, by ring, by ring⟩

#print axioms MarketPlannerEquivalenceAndLimits.price_cap_limit

/-- **NEGATIVE: an unpriced externality breaks equivalence.** In
every market with a positive externality and no wedge, the market
quantity strictly exceeds the planner quantity with strictly
positive welfare loss; the universal that decentralised quantity
always equals planner quantity, and the universal that welfare loss
is always zero, are both false, witnessed by the witness market
with quantity `4` against planner quantity `3` and loss `1`. -/
theorem unpriced_externality_NEGATIVE :
    (∀ m : PlannerMarket, 0 < m.externality → m.wedge = 0 →
      plannerQuantity m < marketQuantity m ∧
      0 < welfareLoss m) ∧
    ¬ (∀ m : PlannerMarket,
      marketQuantity m = plannerQuantity m) ∧
    ¬ (∀ m : PlannerMarket, welfareLoss m = 0) ∧
    plannerQuantity witnessMarket = 3 ∧
    marketQuantity witnessMarket = 4 ∧
    welfareLoss witnessMarket = 1 := by
  refine ⟨fun m he htau => by
    have h := (externality_and_pigou (m := m)).1 he htau
    exact ⟨h.1, h.2.2.2⟩, ?_, ?_,
    by norm_num [plannerQuantity, witnessMarket],
    by norm_num [marketQuantity, witnessMarket],
    by norm_num [welfareLoss, socialWelfare, plannerQuantity,
      marketQuantity, witnessMarket]⟩
  · intro h
    have hEq := h witnessMarket
    norm_num [plannerQuantity, marketQuantity, witnessMarket] at hEq
  · intro h
    have hEq := h witnessMarket
    norm_num [welfareLoss, socialWelfare, plannerQuantity,
      marketQuantity, witnessMarket] at hEq

#print axioms MarketPlannerEquivalenceAndLimits.unpriced_externality_NEGATIVE

/-- **NEGATIVE: a transfer cap blocks implementation.** The witness
planner allocation exhausts total output and incomes exhaust total
output, yet the required transfer `3` exceeds the cap `1`, so the
allocation is not implementable by prices plus capped transfers;
the universal that exhaustion alone implies implementability under
any cap is false. Efficiency plus price support does not remove
the redistribution requirement. -/
theorem transfer_cap_NEGATIVE :
    witnessMarket.planner1 + witnessMarket.planner2
      = witnessMarket.totalOutput ∧
    witnessMarket.income1 + witnessMarket.income2
      = witnessMarket.totalOutput ∧
    requiredTransfer witnessMarket = 3 ∧
    witnessMarket.transferCap = 1 ∧
    ¬ Implementable witnessMarket ∧
    ¬ (∀ m : PlannerMarket,
      m.planner1 + m.planner2 = m.totalOutput →
      m.income1 + m.income2 = m.totalOutput →
      Implementable m) := by
  refine ⟨by norm_num [witnessMarket],
    by norm_num [witnessMarket],
    by norm_num [requiredTransfer, witnessMarket],
    by norm_num [witnessMarket], ?_, ?_⟩
  · norm_num [Implementable, requiredTransfer, witnessMarket]
  · intro h
    exact (by norm_num [Implementable, requiredTransfer,
      witnessMarket] :
      ¬ Implementable witnessMarket)
      (h witnessMarket (by norm_num [witnessMarket])
        (by norm_num [witnessMarket]))

#print axioms MarketPlannerEquivalenceAndLimits.transfer_cap_NEGATIVE

/-- **NEGATIVE: fixed costs break linear price support.** The
fixed-cost planner optimum is quantity `2` with welfare `1`,
strictly above shutdown welfare `0`, and every quantity has welfare
at most `1`; yet no price both induces demand `2` -- demand
`4 - p = 2` forces `p = 2` -- and leaves the firm non-negative
profit at quantity `2`, where profit at price `2` is `-1`. The
planner optimum exists and is not supportable by any linear price
with firm participation. -/
theorem fixed_cost_no_support_NEGATIVE :
    fixedCostWelfare 2 = 1 ∧
    fixedCostWelfare 0 = 0 ∧
    (∀ q : ℝ, fixedCostWelfare q ≤ 1) ∧
    (∀ q : ℝ, q ≠ 2 → fixedCostWelfare q < 1 ∨ q = 0) ∧
    fixedCostProfit 2 2 = -1 ∧
    fixedCostProfit 2 0 = 0 ∧
    (∀ p : ℝ, ¬ (4 - p = 2 ∧ 0 ≤ fixedCostProfit p 2)) ∧
    ¬ (∃ p : ℝ, 4 - p = 2 ∧ 0 ≤ fixedCostProfit p 2) := by
  refine ⟨by norm_num [fixedCostWelfare],
    by norm_num [fixedCostWelfare], ?_, ?_,
    by norm_num [fixedCostProfit],
    by norm_num [fixedCostProfit], ?_, ?_⟩
  · intro q
    unfold fixedCostWelfare
    split_ifs with hq
    · norm_num
    · have hsq : 0 ≤ (q - 2) ^ 2 := sq_nonneg _
      nlinarith [hsq]
  · intro q hq
    by_cases h0 : q = 0
    · exact Or.inr h0
    · left
      unfold fixedCostWelfare
      rw [ite_eq_right h0]
      have hsq : 0 < (q - 2) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hq)
      nlinarith [hsq]
  · intro p h
    obtain ⟨hdem, hprof⟩ := h
    have hp : p = 2 := by linarith
    rw [hp] at hprof
    norm_num [fixedCostProfit] at hprof
  · rintro ⟨p, hdem, hprof⟩
    have hp : p = 2 := by linarith
    rw [hp] at hprof
    norm_num [fixedCostProfit] at hprof

#print axioms MarketPlannerEquivalenceAndLimits.fixed_cost_no_support_NEGATIVE

/-- **Headline package: market--planner equivalence and limits.**
Positive-weight planner optima are Pareto efficient; market
allocations satisfying the budget and preferred-bundle cost
conditions are not Pareto dominated; price-supported allocations
decentralise at their own value with budget-balanced transfers;
in the quadratic market equivalence holds exactly at wedge equal
to externality with quadratic loss `(e - tau) ^ 2 / 4`; transfer
implementation holds exactly inside the cap; and a price cap below
the undistorted price creates a strict shortage. This joins
decentralised implementation of Stage 1387, price discovery of
Stage 1388, incentive-compatible allocation of Stage 1389 and
coalition stability of Stage 1390 by theme -- neighbouring stages
prose-cited only, not imported. -/
theorem market_planner_equivalence_and_limits
    {ι S : Type*} [Fintype ι] [Fintype S] {m : PlannerMarket}
    (u : ι → (S → ℝ) → ℝ) (F : Set (ι → S → ℝ))
    (w : ι → ℝ) (hw : ∀ i : ι, 0 < w i)
    (x : ι → S → ℝ) (hxF : x ∈ F)
    (hmax : ∀ y : ι → S → ℝ, y ∈ F →
      ∑ i, w i * u i (x i) ≥ ∑ i, w i * u i (y i))
    (p : S → ℝ) (hp : ∀ s : S, 0 ≤ p s) (ω : ι → S → ℝ)
    (hbudget : ∀ i : ι, value p (x i) ≤ value p (ω i))
    (hweak : ∀ (i : ι) (z : S → ℝ), u i (x i) ≤ u i z →
      value p (ω i) ≤ value p z)
    (hstrict : ∀ (i : ι) (z : S → ℝ), u i (x i) < u i z →
      value p (ω i) < value p z)
    (hsupport : ∀ (i : ι) (z : S → ℝ), u i (x i) < u i z →
      value p (x i) < value p z)
    (hfeasEq : ∀ s : S, ∑ i, x i s = ∑ i, ω i s) :
    ParetoEfficient u F x ∧
    (∀ y : ι → S → ℝ,
      (∀ s : S, ∑ i, y i s ≤ ∑ i, ω i s) →
      ¬ ParetoDominates u x y) ∧
    (∀ (i : ι) (z : S → ℝ), value p z ≤ value p (x i) →
      u i z ≤ u i (x i)) ∧
    (∑ i, (value p (x i) - value p (ω i)) = 0) ∧
    (marketQuantity m = plannerQuantity m ↔
      m.wedge = m.externality) ∧
    (welfareLoss m = (m.externality - m.wedge) ^ 2 / 4) ∧
    (0 < welfareLoss m ↔ m.wedge ≠ m.externality) ∧
    (Implementable m ↔
      m.planner1 + m.planner2 = m.totalOutput ∧
      m.income1 + m.income2 = m.totalOutput ∧
      |requiredTransfer m| ≤ m.transferCap) ∧
    (supplyAt m m.priceCap < demandAt m m.priceCap ↔
      m.priceCap
        < (m.benefitIntercept + m.costIntercept) / 2) := by
  have hplanner := weighted_planner_pareto (u := u) (F := F)
    (w := w) hw x hxF hmax
  have hsecond := second_welfare_decentralisation (u := u)
    (p := p) (ω := ω) (x := x) hsupport hfeasEq
  have heq := planner_market_equivalence (m := m)
  have htransfer := transfer_implementation (m := m)
  have hcap := price_cap_limit (m := m)
  refine ⟨hplanner, fun y hy => (first_welfare (u := u) (p := p)
      hp ω x hbudget hweak hstrict y hy).1,
    hsecond.1, hsecond.2.1, heq.2.2.2.2.1,
    heq.2.2.2.2.2.2.2.1, heq.2.2.2.2.2.2.2.2.2.1,
    htransfer.2.1, hcap.2.1⟩

#print axioms MarketPlannerEquivalenceAndLimits.market_planner_equivalence_and_limits

/-- **Landed legs, cited whole.** Supporting prices exist from
separation of a convex open aggregate better set from an efficient
aggregate outside it (Stage 237); and under homothetic utility with
a strict supergradient, an efficient allocation is a division of
ownership of the aggregate endowment, with positive shares summing
to one (Stage 268). -/
theorem cited_welfare_legs {ι S : Type*} [Fintype ι] [Fintype S]
    [Nonempty S]
    (B : Set (S → ℝ)) (hBconv : Convex ℝ B) (hBopen : IsOpen B)
    (hBne : B.Nonempty) (Ω : S → ℝ) (hΩ : Ω ∉ B)
    (π Y : S → ℝ) (u m h : ℝ → ℝ) (x : ι → S → ℝ)
    (hπ : ∀ s : S, 0 < π s) (hY : ∀ s : S, 0 < Y s)
    (hx : ∀ (i : ι) (s : S), 0 < x i s)
    (hsum : ∀ s : S, ∑ i, x i s = Y s)
    (hm : ∀ y : ℝ, 0 < y → 0 < m y)
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → a ≠ b →
      u a < u b + m b * (a - b))
    (hhom : ∀ w y : ℝ, 0 < w → 0 < y → m (w * y) = h w * m y)
    (hh : ∀ w : ℝ, 0 < w → 0 ≤ h w)
    (heff : ∀ x' : ι → S → ℝ, (∀ (i : ι) (s : S), 0 < x' i s) →
      (∀ s : S, ∑ i, x' i s ≤ Y s) →
      (∀ i : ι, ∑ s, π s * u (x i s)
        ≤ ∑ s, π s * u (x' i s)) →
      ∀ k : ι, ¬ ∑ s, π s * u (x k s)
        < ∑ s, π s * u (x' k s)) :
    (∃ p : S → ℝ, (∃ s : S, p s ≠ 0) ∧
      ∀ g : S → ℝ, g ∈ B →
        ∑ s, p s * Ω s ≤ ∑ s, p s * g s) ∧
    (∃ w : ι → ℝ, (∀ i : ι, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ (i : ι) (s : S), x i s = w i * Y s) := by
  exact ⟨SecondWelfare.supporting_prices_of_separation
      (B := B) (hBconv := hBconv) (hBopen := hBopen)
      (hBne := hBne) (Ω := Ω) (hΩ := hΩ),
    EfficientIsOwnership.efficient_is_ownership
      (π := π) (Y := Y) (u := u) (m := m) (h := h) (x := x)
      hπ hY hx hsum hm hsg hhom hh heff⟩

#print axioms MarketPlannerEquivalenceAndLimits.cited_welfare_legs

/-- **Non-vacuity witness.** Every headline quantity at the witness
numbers: planner quantity `3`, market quantity `4`, loss `1`,
prices `6`, shortage `2` at the cap, required transfer `3` above
the cap `1`; the Pigouvian variant restores quantity `3` with loss
`0`; the undistorted variant has quantity `4`, loss `0` and is
implementable at a zero cap; the fixed-cost optimum is `2` with
welfare `1` and unsupported profit `-1`. -/
theorem witness_concrete :
    plannerQuantity witnessMarket = 3 ∧
    marketQuantity witnessMarket = 4 ∧
    plannerQuantity witnessMarket
      < marketQuantity witnessMarket ∧
    marketQuantity witnessMarket
        - plannerQuantity witnessMarket = 1 ∧
    welfareLoss witnessMarket = 1 ∧
    0 < welfareLoss witnessMarket ∧
    buyerPrice witnessMarket = 6 ∧
    sellerPrice witnessMarket = 6 ∧
    buyerPrice witnessMarket - sellerPrice witnessMarket = 0 ∧
    socialWelfare witnessMarket (plannerQuantity witnessMarket)
      = 9 ∧
    socialWelfare witnessMarket (marketQuantity witnessMarket)
      = 8 ∧
    privateSurplus witnessMarket (marketQuantity witnessMarket)
      = 16 ∧
    demandAt witnessMarket witnessMarket.priceCap = 5 ∧
    supplyAt witnessMarket witnessMarket.priceCap = 3 ∧
    demandAt witnessMarket witnessMarket.priceCap
        - supplyAt witnessMarket witnessMarket.priceCap = 2 ∧
    requiredTransfer witnessMarket = 3 ∧
    ¬ Implementable witnessMarket ∧
    plannerQuantity pigouMarket = 3 ∧
    marketQuantity pigouMarket = 3 ∧
    welfareLoss pigouMarket = 0 ∧
    buyerPrice pigouMarket = 7 ∧
    sellerPrice pigouMarket = 5 ∧
    buyerPrice pigouMarket - sellerPrice pigouMarket = 2 ∧
    plannerQuantity undistortedMarket = 4 ∧
    marketQuantity undistortedMarket = 4 ∧
    welfareLoss undistortedMarket = 0 ∧
    buyerPrice undistortedMarket = 6 ∧
    sellerPrice undistortedMarket = 6 ∧
    requiredTransfer undistortedMarket = 0 ∧
    Implementable undistortedMarket ∧
    demandAt undistortedMarket undistortedMarket.priceCap = 4 ∧
    supplyAt undistortedMarket undistortedMarket.priceCap = 4 ∧
    fixedCostWelfare 2 = 1 ∧
    fixedCostWelfare 0 = 0 ∧
    fixedCostProfit 2 2 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessMarket, pigouMarket, undistortedMarket,
      plannerQuantity, marketQuantity, welfareLoss, socialWelfare,
      privateSurplus, buyerPrice, sellerPrice, demandAt, supplyAt,
      requiredTransfer, Implementable, fixedCostWelfare,
      fixedCostProfit]

#print axioms MarketPlannerEquivalenceAndLimits.witness_concrete

end

/-- **Headline witness.** Two households and one good.
Utility is the bundle amount. Each allocation and endowment
is one unit. Price is one. Every welfare hypothesis in
`market_planner_equivalence_and_limits` holds. The planner
allocation is Pareto efficient. Supported bundles are
optimal in budget. Transfers sum to zero. In `pigouMarket`
the wedge equals the externality. Market and planner
quantities agree. Welfare loss is zero. Composition with
imported supporting prices is in `cited_welfare_legs`.
PARTIAL. OPEN derivation: supporting prices from convexity
and local nonsatiation inside this module. -/
theorem headline_witness :
    ParetoEfficient
        (fun (_ : Fin 2) (z : Unit → ℝ) => z ())
        {y : Fin 2 → Unit → ℝ | ∀ i, y i () ≤ 1}
        (fun _ _ => 1) ∧
    (∀ (i : Fin 2) (z : Unit → ℝ),
      value (fun _ : Unit => (1 : ℝ)) z
          ≤ value (fun _ : Unit => (1 : ℝ))
              ((fun _ _ => (1 : ℝ)) i) →
      z () ≤ 1) ∧
    marketQuantity pigouMarket = plannerQuantity pigouMarket ∧
    welfareLoss pigouMarket = 0 := by
  have h := market_planner_equivalence_and_limits
    (m := pigouMarket)
    (fun (_ : Fin 2) (z : Unit → ℝ) => z ())
    {y : Fin 2 → Unit → ℝ | ∀ i, y i () ≤ 1}
    (fun _ : Fin 2 => 1) (by intro i; norm_num)
    (fun _ _ => 1) (by intro i; norm_num)
    (by
      intro y hy
      simp only [Fin.sum_univ_two]
      have h0 := hy 0
      have h1 := hy 1
      norm_num at h0 h1 ⊢
      linarith)
    (fun _ : Unit => 1) (by intro s; norm_num)
    (fun _ _ => 1)
    (by intro i; simp [value])
    (by intro i z hz; simp [value] at hz ⊢; exact hz)
    (by intro i z hz; simp [value] at hz ⊢; exact hz)
    (by intro i z hz; simp [value] at hz ⊢; exact hz)
    (by intro s; simp)
  refine ⟨h.1, ?_, h.2.2.2.2.1.mpr (by norm_num [pigouMarket]),
    ?_⟩
  · intro i z hz
    have hsupp := h.2.2.1 i z hz
    exact hsupp
  · rw [h.2.2.2.2.2.1]
    norm_num [pigouMarket]

#print axioms MarketPlannerEquivalenceAndLimits.headline_witness

/-- **NEGATIVE.** Drop the supporting price hypothesis.
At price zero a strictly preferred bundle is affordable.
Budget optimality fails. -/
theorem headline_NEGATIVE :
    ¬ ∀ (i : Fin 2) (z : Unit → ℝ),
      value (fun _ : Unit => (0 : ℝ)) z
          ≤ value (fun _ : Unit => (0 : ℝ))
              ((fun _ _ => (1 : ℝ)) i) →
      z () ≤ 1 := by
  intro h
  have h2 := h 0 (fun _ => 2) (by simp [value])
  norm_num at h2

#print axioms MarketPlannerEquivalenceAndLimits.headline_NEGATIVE

end MarketPlannerEquivalenceAndLimits
