/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeCapacityRationing
import TiedBottleneckRentAllocation
import ComputeNetworkShockPropagation

/-!
# Network clearing and bottlenecks (Stage 1350)

Stages 1159, 1160 and 1203 each clear one side of a supply chain
and leave the join open. Stage 1159 (`ComputeCapacityRationing`)
rations a given capacity among priority classes but takes the
capacity as supplied. Stage 1160
(`TiedBottleneckRentAllocation`) pins total bottleneck rent and
shows the split among tied inputs is not pinned, in an aggregate
unit-requirement model. Stage 1203
(`ComputeNetworkShockPropagation`) propagates demand, cost and
capacity shocks through an input-output network but has no rents
and no rationing. This stage joins the three on a serial supply
chain: nodes `J`, node `j` supplying `requirement j` units of its
input per unit of final output against `capacity j`, final demand
split into priority classes, and spending `spending` chasing the
output the chain can actually deliver.

A `Clearing` is a final output feasible at every node and maximal
subject to that, a price exhausting spending, node rents that are
nonnegative, sum (requirement-weighted) to the price, and are
zero at every slack node, and a Stage 1159 priority allocation of
the output among the demand classes. The bottleneck therefore
decides how much is served, priority decides who is served, and
rent accrues only where capacity binds.

**Results.**

* `clearing_output_unique`: clearing pins the output (maximality
  both ways), the price (spending over the pinned output), and
  the allocation class by class (Stage 1159
  `priority_alloc_unique`). What clearing does not pin is the
  rent split; see the NEGATIVE below.
* `clearing_total_rent`: total node rent
  `∑ j, rent j * capacity j` is exactly spending, and each
  node's rent payment `rent j * capacity j` lies between zero
  and spending. This is Stage 1160
  `tied_rent_total_pinned` in chain form: rent is paid only at
  binding nodes, where capacity equals requirement times output,
  so the requirement-weighted rent sum collapses to price times
  output. The aggregate statement and the dispatch rent
  accounting identity are also cited whole in
  `cited_propagation_and_local`.
* `clearing_shortfall`: total class shortfall is total demand
  minus output, floored at zero, and shortfall is concentrated
  below the first short class (Stage 1159
  `shortfall_conservation`, cited). The chain determines the
  size of the shortfall through its bottleneck; the priority
  rule only distributes it.
* `clearing_exists_of_binding`: if a positive output is feasible
  at every node, maximal, and binds at some node with positive
  requirement, a clearing exists at that output and price
  `spending / output`, with rent concentrated on the binding
  node and the water-filling allocation of Stage 1159. Existence
  is by formula, no compactness and no duality.
* `capacity_drop_propagates`: a capacity loss at a binding node
  propagates to final output at rate one over the requirement —
  output falls by at least the capacity loss divided by
  `requirement k` — and, when demand already exceeds output,
  total class shortfall rises by at least the same amount. A
  local capacity loss is a downstream rationing loss, quantified.
  The matrix form of propagation (Stage 1203
  `propagation_multiplier`: gross output responds node by node
  by at least the direct shock) is cited in
  `cited_propagation_and_local`.
* `rent_split_not_pinned_NEGATIVE` (NEGATIVE): with two tied binding
  nodes there are clearings with identical output, price and
  allocation giving all rent to either node, and every convex
  combination of the two rent vectors also clears. Clearing
  determines total bottleneck rent and nothing about its division
  between tied node owners; a rent-allocation rule is an
  institutional choice, not an equilibrium implication (Stage
  1160 `tied_split_not_pinned`, here in chain form). The same
  cited bundle carries Stage 1203
  `local_viability_not_system_viability`: every node solvent on
  its own does not imply zero system shortfall — local clearing
  is not network clearing.
* `witness_two_node`: non-vacuity at two tied nodes. Capacities
  `2, 4`, requirements `1, 2`, so both nodes bind at output `2`;
  spending `6`, price `3`; two demand classes of `3 / 2` each,
  served `3 / 2` and `1 / 2`, total shortfall `1`; total rent
  `6` under either split, rents `(3, 0)` against `(0, 3 / 2)`;
  halving the second node's capacity to `2` caps output at `1`
  and at least doubles total shortfall to `2`.

**Supplied:** the chain itself — node capacities and requirements,
spending, priority order and class demands — and, in
`clearing_exists_of_binding`, a positive maximal feasible output
binding at a named node; in the cited matrix leg, the network matrix
and its productivity. **Derived:** uniqueness of output, price and
allocation, total rent pinned at spending, exact shortfall and its
concentration, existence of a clearing at a binding bottleneck,
quantified propagation of a binding node's capacity loss into output
and shortfall, and the tied-split NEGATIVE.

**Built on.** Stage 1159 (`ComputeCapacityRationing`:
`PriorityAlloc`, `waterfill`, `priority_alloc_exists`,
`priority_alloc_unique`, `shortfall`, `cumDemand`,
`shortfall_conservation`), Stage 1160
(`TiedBottleneckRentAllocation`: `tied_rent_total_pinned`,
`rent_accounting_identity`, `ShadowPrices`, `capacityRent`, and
the tied-split NEGATIVE restated in chain form), Stage 1203
(`ComputeNetworkShockPropagation`: `Serves`, `nodeShortfall`,
`propagation_multiplier`,
`local_viability_not_system_viability`). Every cited statement
is used as proved there, not re-derived.

**Status: PARTIAL.** The join is proved for a serial Leontief
chain: fixed requirement per node, one final output, priority
rationing at the final stage, rent only at binding nodes. The
general-network gap named in the map remains: clearing with
rent allocation on a general input-output matrix (Stage 1203's
`A`, with cycles and intermediate demand at every node) is not
proved here — the matrix propagation leg is cited beside the
chain clearing, not merged into it. General shadow-price
existence for heterogeneous dispatch remains conditional on
Stage 1160's named `ShadowPriceExistence` interface.

**Not claimed.** No rent-allocation rule for tied nodes, and no
claim that ownership of tied capacity is decided by clearing.
No substitution between node inputs, no endogenous network
formation, no capacity choice, no fairness floor in the priority
rule, and no welfare ranking of rationing rules. The priority
order, class demands, requirements and capacities are supplied,
not derived. No number about a real supply chain.
-/

namespace NetworkClearingAndBottlenecks

open scoped BigOperators

/-- A serial supply chain: node `j` supplies `requirement j`
units of its input per unit of final output against
`capacity j`; `spending` chases final output, whose demand is
split into `classes` priority classes with demands `demand`.
Each field on its own line with its own type. -/
structure SupplyChain (J : Type*) [Fintype J] where
  capacity : J → ℝ
  requirement : J → ℝ
  spending : ℝ
  classes : ℕ
  demand : ℕ → ℝ

#print axioms NetworkClearingAndBottlenecks.SupplyChain

/-- Clearing of the chain: output feasible at every node and
maximal subject to feasibility, price exhausting spending,
nonnegative node rents summing requirement-weighted to the
price and vanishing at slack nodes, and a Stage 1159 priority
allocation of the output among the demand classes. Each field
on its own line with its own type. -/
structure Clearing (J : Type*) [Fintype J]
    (chain : SupplyChain J) where
  output : ℝ
  price : ℝ
  rent : J → ℝ
  allocation : ℕ → ℝ
  output_pos : 0 < output
  price_pos : 0 < price
  feasible : ∀ j : J,
    chain.requirement j * output ≤ chain.capacity j
  maximal : ∀ Q : ℝ,
    (∀ j : J, chain.requirement j * Q ≤ chain.capacity j) →
      Q ≤ output
  demand_eq : price * output = chain.spending
  zero_profit : ∑ j : J, rent j * chain.requirement j = price
  rent_nonneg : ∀ j : J, 0 ≤ rent j
  slack_rent_zero : ∀ j : J,
    chain.requirement j * output < chain.capacity j →
      rent j = 0
  rationing : ComputeCapacityRationing.PriorityAlloc
    chain.classes chain.demand output allocation

#print axioms NetworkClearingAndBottlenecks.Clearing

/-- **Clearing pins output, price and allocation.** Two
clearings of the same chain have the same output by maximality
both ways, the same price since price times the pinned output
is spending, and the same allocation on every class present by
Stage 1159 `priority_alloc_unique`. Only the rent split is left
free, and the NEGATIVE below shows it really is free. -/
theorem clearing_output_unique {J : Type*} [Fintype J]
    {chain : SupplyChain J} {E : Clearing J chain} {F : Clearing J chain}
    (hd : ∀ i : ℕ, 0 ≤ chain.demand i) :
    E.output = F.output ∧ E.price = F.price ∧
    ∀ i : ℕ, i < chain.classes →
      E.allocation i = F.allocation i := by
  have houtput : E.output = F.output :=
    le_antisymm (F.maximal E.output E.feasible)
      (E.maximal F.output F.feasible)
  have hprice : E.price = F.price := by
    have h1 : E.price * E.output = F.price * E.output := by
      rw [E.demand_eq, ← F.demand_eq, houtput]
    exact mul_right_cancel₀ E.output_pos.ne' h1
  refine ⟨houtput, hprice, fun i hi => ?_⟩
  rw [ComputeCapacityRationing.priority_alloc_unique
      (n := chain.classes) (d := chain.demand)
      (C := E.output) (y := E.allocation) hd E.rationing hi,
    ComputeCapacityRationing.priority_alloc_unique
      (n := chain.classes) (d := chain.demand)
      (C := F.output) (y := F.allocation) hd F.rationing hi,
    houtput]

#print axioms NetworkClearingAndBottlenecks.clearing_output_unique

/-- **Total bottleneck rent is pinned at spending.** Rent is
paid only at binding nodes, where capacity equals requirement
times output, so total rent collapses to output times the
requirement-weighted rent sum, which is price times output,
which is spending. Each node's rent payment
`rent j * capacity j` lies in `[0, spending]`
when capacities are nonnegative. Chain form of Stage 1160
`tied_rent_total_pinned`. -/
theorem clearing_total_rent {J : Type*} [Fintype J]
    {chain : SupplyChain J} {E : Clearing J chain}
    (hcap : ∀ j : J, 0 ≤ chain.capacity j) :
    ∑ j : J, E.rent j * chain.capacity j = chain.spending ∧
    ∀ j : J, 0 ≤ E.rent j * chain.capacity j ∧
      E.rent j * chain.capacity j ≤ chain.spending := by
  have hterm : ∀ j : J, E.rent j * chain.capacity j
      = E.output * (E.rent j * chain.requirement j) := by
    intro j
    by_cases hj : E.rent j = 0
    · rw [hj]; ring
    · have hbind : chain.requirement j * E.output
          = chain.capacity j := by
        rcases lt_or_eq_of_le (E.feasible j) with h | h
        · exact absurd (E.slack_rent_zero j h) hj
        · exact h
      rw [← hbind]; ring
  have htotal : ∑ j : J, E.rent j * chain.capacity j
      = chain.spending := by
    rw [Finset.sum_congr rfl
        (fun j _ => hterm j), ← Finset.mul_sum,
      E.zero_profit]
    rw [mul_comm]
    exact E.demand_eq
  refine ⟨htotal, fun j => ⟨mul_nonneg (E.rent_nonneg j)
      (hcap j), ?_⟩⟩
  have hle : E.rent j * chain.capacity j
      ≤ ∑ i : J, E.rent i * chain.capacity i :=
    Finset.single_le_sum
      (f := fun i : J => E.rent i * chain.capacity i)
      (fun i _ => mul_nonneg (E.rent_nonneg i) (hcap i))
      (Finset.mem_univ j)
  rw [htotal] at hle
  exact hle

#print axioms NetworkClearingAndBottlenecks.clearing_total_rent

/-- **Shortfall is set by the bottleneck, distributed by
priority.** Total class shortfall is total demand minus output
floored at zero, and every class below a short class bears its
full demand. Stage 1159 `shortfall_conservation` applied at
the clearing output: the chain fixes how much demand goes
unserved, the priority rule only decides whose. -/
theorem clearing_shortfall {J : Type*} [Fintype J]
    {chain : SupplyChain J} {E : Clearing J chain}
    (hd : ∀ i : ℕ, 0 ≤ chain.demand i) :
    ∑ i ∈ Finset.range chain.classes,
        ComputeCapacityRationing.shortfall chain.demand
          E.allocation i
      = max (ComputeCapacityRationing.cumDemand chain.demand
            chain.classes - E.output) 0 ∧
    ∀ i j : ℕ, i < j → E.allocation i < chain.demand i →
      ComputeCapacityRationing.shortfall chain.demand
          E.allocation j
        = chain.demand j := by
  obtain ⟨hb, htot, -, hwork⟩ := E.rationing
  have hcons := ComputeCapacityRationing.shortfall_conservation
    (n := chain.classes) (d := chain.demand)
    (y := E.allocation) (C := E.output) hd hb htot hwork
  exact ⟨hcons.1, fun i j hij hshort =>
    hcons.2 E.rationing i j hij hshort⟩

#print axioms NetworkClearingAndBottlenecks.clearing_shortfall

/-- **Existence at a binding bottleneck, by formula.** A
positive output feasible at every node, maximal, and binding
at a node `k` with positive requirement clears at price
`spending / output`, rent concentrated on `k`, and the Stage
1159 water-filling allocation. No compactness, no duality:
the binding node is exhibited, not extracted. -/
theorem clearing_exists_of_binding {J : Type*} [Fintype J]
    [DecidableEq J] {chain : SupplyChain J} {Q₀ : ℝ} {k : J}
    (hQ₀ : 0 < Q₀) (hM : 0 < chain.spending)
    (hfeas : ∀ j : J,
      chain.requirement j * Q₀ ≤ chain.capacity j)
    (hmax : ∀ Q : ℝ,
      (∀ j : J, chain.requirement j * Q ≤ chain.capacity j) →
        Q ≤ Q₀)
    (hbind : chain.requirement k * Q₀ = chain.capacity k)
    (hreqk : 0 < chain.requirement k)
    (hd : ∀ i : ℕ, 0 ≤ chain.demand i) :
    ∃ E : Clearing J chain, E.output = Q₀ ∧
      E.price = chain.spending / Q₀ ∧
      E.allocation = ComputeCapacityRationing.waterfill
        chain.demand Q₀ ∧
      E.rent = Function.update (0 : J → ℝ) k
        ((chain.spending / Q₀) / chain.requirement k) := by
  classical
  refine ⟨⟨Q₀, chain.spending / Q₀,
    Function.update (0 : J → ℝ) k
      ((chain.spending / Q₀) / chain.requirement k),
    ComputeCapacityRationing.waterfill chain.demand Q₀,
    hQ₀, div_pos hM hQ₀, hfeas, hmax,
    div_mul_cancel₀ chain.spending hQ₀.ne', ?_, ?_, ?_,
    ComputeCapacityRationing.priority_alloc_exists
      (n := chain.classes) (d := chain.demand) (C := Q₀)
      hd hQ₀.le⟩, rfl, rfl, rfl, rfl⟩
  · rw [Fintype.sum_eq_single k
      (fun j hj => by
        rw [Function.update_of_ne hj]
        simp)]
    rw [Function.update_self]
    exact div_mul_cancel₀ _ hreqk.ne'
  · intro j
    rw [Function.update_apply]
    split_ifs with hj
    · exact div_nonneg (div_pos hM hQ₀).le hreqk.le
    · exact le_rfl
  · intro j hj
    by_cases hjk : j = k
    · subst hjk
      rw [hbind] at hj
      exact absurd hj (lt_irrefl _)
    · rw [Function.update_of_ne hjk]
      rfl

#print axioms NetworkClearingAndBottlenecks.clearing_exists_of_binding

/-- **A binding node's capacity loss propagates downstream.**
If node `k` binds at the clearing output and its capacity
falls to `cap'`, every output feasible against the reduced
capacity is at most the clearing output minus the loss divided
by `requirement k`. When total demand already exceeds output,
total class shortfall under any priority allocation of the
reduced output rises by at least that same amount: the local
loss reappears, quantified, as unserved final demand. -/
theorem capacity_drop_propagates {J : Type*} [Fintype J]
    {chain : SupplyChain J} {E : Clearing J chain} {k : J}
    {cap' Q' : ℝ} {allocation' : ℕ → ℝ}
    (hd : ∀ i : ℕ, 0 ≤ chain.demand i)
    (hbind : chain.requirement k * E.output
      = chain.capacity k)
    (hreqk : 0 < chain.requirement k)
    (hcap' : cap' ≤ chain.capacity k)
    (hfeas' : chain.requirement k * Q' ≤ cap')
    (halloc' : ComputeCapacityRationing.PriorityAlloc
      chain.classes chain.demand Q' allocation')
    (hdemand : E.output ≤
      ComputeCapacityRationing.cumDemand chain.demand
        chain.classes) :
    Q' ≤ E.output
        - (chain.capacity k - cap') / chain.requirement k ∧
    ∑ i ∈ Finset.range chain.classes,
        ComputeCapacityRationing.shortfall chain.demand
          E.allocation i
        + (chain.capacity k - cap') / chain.requirement k
      ≤ ∑ i ∈ Finset.range chain.classes,
          ComputeCapacityRationing.shortfall chain.demand
            allocation' i := by
  have hdrop : (chain.capacity k - cap')
        / chain.requirement k
      ≤ E.output - Q' := by
    rw [div_le_iff₀ hreqk]
    have hexpand : (E.output - Q') * chain.requirement k
        = chain.capacity k
          - chain.requirement k * Q' := by
      rw [← hbind]; ring
    rw [hexpand]
    linarith
  have hQ' : Q' ≤ E.output := by
    have hnonneg : 0 ≤ (chain.capacity k - cap')
        / chain.requirement k :=
      div_nonneg (by linarith) hreqk.le
    linarith
  refine ⟨by linarith, ?_⟩
  obtain ⟨hb', htot', -, hwork'⟩ := halloc'
  have hcons' := (ComputeCapacityRationing.shortfall_conservation
    (n := chain.classes) (d := chain.demand)
    (y := allocation') (C := Q') hd hb' htot' hwork').1
  have hcons := (clearing_shortfall (J := J) (chain := chain) (E := E) hd).1
  rw [hcons', hcons,
    max_eq_left (by linarith :
      (0 : ℝ) ≤ ComputeCapacityRationing.cumDemand
          chain.demand chain.classes - Q'),
    max_eq_left (by linarith :
      (0 : ℝ) ≤ ComputeCapacityRationing.cumDemand
          chain.demand chain.classes - E.output)]
  linarith

#print axioms NetworkClearingAndBottlenecks.capacity_drop_propagates

/-- **NEGATIVE: the tied rent split is not pinned, and local
clearing is not network clearing.** Two tied binding nodes
allow clearings with identical output, price and allocation
giving all rent to either node, total rent spending under
both, and every convex combination of the rent vectors also
clears at the same output, price and allocation. Clearing
determines total bottleneck rent and nothing about its
division between tied owners; the split is an institutional
assignment. Chain form of Stage 1160 `tied_split_not_pinned`;
the companion boundary, that node-by-node solvency does not
imply zero system shortfall, is cited from Stage 1203 in
`cited_propagation_and_local`. -/
theorem rent_split_not_pinned_NEGATIVE {J : Type*} [Fintype J]
    [DecidableEq J] {chain : SupplyChain J} {Q₀ : ℝ}
    {k₁ k₂ : J}
    (hQ₀ : 0 < Q₀) (hM : 0 < chain.spending)
    (hcap : ∀ j : J, 0 ≤ chain.capacity j)
    (hfeas : ∀ j : J,
      chain.requirement j * Q₀ ≤ chain.capacity j)
    (hmax : ∀ Q : ℝ,
      (∀ j : J, chain.requirement j * Q ≤ chain.capacity j) →
        Q ≤ Q₀)
    (hbind₁ : chain.requirement k₁ * Q₀ = chain.capacity k₁)
    (hbind₂ : chain.requirement k₂ * Q₀ = chain.capacity k₂)
    (hreq₁ : 0 < chain.requirement k₁)
    (hreq₂ : 0 < chain.requirement k₂)
    (hne : k₁ ≠ k₂)
    (hd : ∀ i : ℕ, 0 ≤ chain.demand i) :
    ∃ (E₁ : Clearing J chain) (E₂ : Clearing J chain),
      E₁.output = E₂.output ∧ E₁.price = E₂.price ∧
      E₁.allocation = E₂.allocation ∧ E₁.rent ≠ E₂.rent ∧
      ∑ j : J, E₁.rent j * chain.capacity j
        = chain.spending ∧
      ∑ j : J, E₂.rent j * chain.capacity j
        = chain.spending ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ∃ E : Clearing J chain, E.output = E₁.output ∧
          E.price = E₁.price ∧
          E.allocation = E₁.allocation ∧
          ∀ j : J, E.rent j
            = t * E₁.rent j + (1 - t) * E₂.rent j := by
  obtain ⟨E₁, hout₁, hprice₁, halloc₁, hrent₁⟩ :=
    clearing_exists_of_binding (J := J) (chain := chain)
      (Q₀ := Q₀) (k := k₁) hQ₀ hM hfeas hmax hbind₁ hreq₁ hd
  obtain ⟨E₂, hout₂, hprice₂, halloc₂, hrent₂⟩ :=
    clearing_exists_of_binding (J := J) (chain := chain)
      (Q₀ := Q₀) (k := k₂) hQ₀ hM hfeas hmax hbind₂ hreq₂ hd
  have hrent_ne : E₁.rent ≠ E₂.rent := by
    intro hEq
    have h1 : E₁.rent k₁
        = (chain.spending / Q₀) / chain.requirement k₁ := by
      rw [hrent₁, Function.update_self]
    have h2 : E₂.rent k₁ = 0 := by
      rw [hrent₂, Function.update_of_ne hne]
      rfl
    rw [hEq, h2] at h1
    have hpos : 0 < (chain.spending / Q₀)
        / chain.requirement k₁ :=
      div_pos (div_pos hM hQ₀) hreq₁
    linarith
  refine ⟨E₁, E₂, by rw [hout₁, hout₂],
    by rw [hprice₁, hprice₂], by rw [halloc₁, halloc₂],
    hrent_ne, (clearing_total_rent (J := J) (chain := chain) (E := E₁) hcap).1,
    (clearing_total_rent (J := J) (chain := chain) (E := E₂) hcap).1, fun t ht0 ht1 => ?_⟩
  refine ⟨⟨E₁.output, E₁.price,
    fun j : J => t * E₁.rent j + (1 - t) * E₂.rent j,
    E₁.allocation, E₁.output_pos, E₁.price_pos, E₁.feasible,
    E₁.maximal, E₁.demand_eq, ?_, ?_, ?_, E₁.rationing⟩,
    rfl, rfl, rfl, fun j => rfl⟩
  · have hsum : ∑ j : J,
        (t * E₁.rent j + (1 - t) * E₂.rent j)
          * chain.requirement j
        = t * ∑ j : J, E₁.rent j * chain.requirement j
          + (1 - t)
            * ∑ j : J, E₂.rent j * chain.requirement j := by
      rw [Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum, E₁.zero_profit, E₂.zero_profit,
      show E₂.price = E₁.price from by
        rw [hprice₁, hprice₂]]
    ring
  · intro j
    exact add_nonneg (mul_nonneg ht0 (E₁.rent_nonneg j))
      (mul_nonneg (by linarith) (E₂.rent_nonneg j))
  · intro j hj
    rw [E₁.slack_rent_zero j hj]
    have hj₂ : chain.requirement j * E₂.output
        < chain.capacity j := by
      rw [hout₂, ← hout₁]
      exact hj
    rw [E₂.slack_rent_zero j hj₂]
    ring

#print axioms NetworkClearingAndBottlenecks.rent_split_not_pinned_NEGATIVE

/-- **The cited legs, whole.** Stage 1203 propagation on the
general network: a nonnegative final-demand shock raises gross
output at every node by at least the direct shock, total
response at least total shock, with equality exactly when the
induced input requirement vanishes, and no network means no
amplification. Stage 1203 NEGATIVE: node-by-node law solvency
does not imply zero system shortfall — local viability is not
network viability. Stage 1160 in aggregate: total tied rent is
spending, each input's rent payment in `[0, M]`, shares
summing to one.
Stage 1160 rent accounting: threshold revenue splits exactly
into dispatch cost, shared-input shadow rent and operator
capacity rent. These are cited as proved in their stages; the
chain clearing above is the join, and merging the matrix leg
into the clearing is the remaining general-network gap. -/
theorem cited_propagation_and_local :
    (∀ {J : Type*} [Fintype J] {A : J → J → ℝ}
        {f : J → ℝ} {Δf : J → ℝ} {x : J → ℝ} {x' : J → ℝ},
      (∀ g j : J, 0 ≤ A g j) →
      SelfReproduction.Productive A →
      (∀ j : J, 0 ≤ Δf j) →
      ComputeNetworkShockPropagation.Serves A f x →
      ComputeNetworkShockPropagation.Serves A
          (fun j : J => f j + Δf j) x' →
      (∀ j : J, Δf j ≤ x' j - x j) ∧
      (∑ j : J, Δf j ≤ ∑ j : J, (x' j - x j)) ∧
      (∑ j : J, Δf j
        ≤ ComputeNetworkShockPropagation.nodeShortfall
            x' x) ∧
      ((∑ j : J, Δf j = ∑ j : J, (x' j - x j)) ↔
        ∀ j : J, SelfReproduction.mulVec A
            (fun k : J => x' k - x k) j = 0) ∧
      ((∀ g j : J, A g j = 0) →
        ∀ j : J, x' j - x j = Δf j)) ∧
    (¬ ∀ (μ : Unit → ℝ) (cash : Unit → Unit → ℝ)
        (cap M : Unit → ℝ),
      (∀ j : Unit,
        StochasticComputeSolvency.LawSolvent μ (cash j)) →
      StochasticComputeDispatch.shortfallMass μ cap M = 0) ∧
    (∀ {ι : Type*} [Fintype ι] {X : ι → ℝ}
        {M : ℝ} {p : ℝ} {Q : ℝ} {Q₀ : ℝ} {w : ι → ℝ},
      0 < M → 0 < Q₀ → (∀ k : ι, Q₀ ≤ X k) →
      (∃ k : ι, X k = Q₀) →
      GridCapacityInvestment.ShortRun X M p Q w →
      ∑ k : ι, w k * X k = M ∧
      (∀ k : ι, 0 ≤ w k * X k ∧ w k * X k ≤ M) ∧
      ∑ k : ι, (w k * X k) / M = 1) ∧
    (∀ {J : Type*} {ι : Type*} [Fintype J] [Fintype ι]
        {c : J → ℝ} {cap : J → ℝ} {a : J → ι → ℝ} {X : ι → ℝ}
        {D : ℝ} {x : J → ℝ} {μ : ι → ℝ} {lam : ℝ},
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x →
      TiedBottleneckRentAllocation.ShadowPrices c cap a X x
          μ lam →
      lam * D = CostBasedComputeDispatch.dispatchCost c x
          + ∑ k : ι, μ k * X k
          + ∑ j : J, TiedBottleneckRentAllocation.capacityRent
              c a μ lam j * cap j ∧
      ∑ k : ι, μ k * X k
        ≤ lam * D
          - CostBasedComputeDispatch.dispatchCost c x ∧
      (∑ k : ι, μ k * X k
          = lam * D
            - CostBasedComputeDispatch.dispatchCost c x ↔
        ∀ j : J, TiedBottleneckRentAllocation.capacityRent
            c a μ lam j * cap j = 0)) :=
by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J _ A f Δf x x' hA hP hΔ hx hx'
    exact ComputeNetworkShockPropagation.propagation_multiplier
      (J := J) (A := A) (f := f) (Δf := Δf) (x := x) (x' := x')
      hA hP hΔ hx hx'
  · exact
      ComputeNetworkShockPropagation.local_viability_not_system_viability
  · intro ι _ X M p Q Q₀ w hM hQ hmin hmin' E
    exact TiedBottleneckRentAllocation.tied_rent_total_pinned
      (ι := ι) (X := X) (M := M) (p := p) (Q := Q) (Q₀ := Q₀)
      (w := w) hM hQ hmin hmin' E
  · intro J ι _ _ c cap a X D x μ lam hfeas hsp
    exact TiedBottleneckRentAllocation.rent_accounting_identity
      (J := J) (ι := ι) (c := c) (cap := cap) (a := a) (X := X)
      (D := D) (x := x) (μ := μ) (lam := lam) hfeas hsp

#print axioms NetworkClearingAndBottlenecks.cited_propagation_and_local

/-- The two-node witness chain: capacities `2, 4`,
requirements `1, 2`, so both nodes bind at output `2`;
spending `6`; two priority classes demanding `3 / 2` each. -/
noncomputable def twoNodeChain : SupplyChain (Fin 2) where
  capacity := ![2, 4]
  requirement := ![1, 2]
  spending := 6
  classes := 2
  demand := fun i : ℕ =>
    if i = 0 then 3 / 2 else if i = 1 then 3 / 2 else 0

#print axioms NetworkClearingAndBottlenecks.twoNodeChain

/-- **Non-vacuity witness, two tied nodes.** Both nodes bind
at output `2`, price `3`, classes served `3 / 2` and `1 / 2`
with total shortfall `1`, total rent `6` under either split —
rents `(3, 0)` against `(0, 3 / 2)`, so the split is
exhibited unpinned at numbers — and halving the second node's
capacity to `2` caps any feasible output at `1` and raises
total shortfall to at least `2`. Every hypothesis of the
stage's theorems holds at these numbers. -/
theorem witness_two_node :
    ∃ (E₁ : Clearing (Fin 2) twoNodeChain) (E₂ : Clearing (Fin 2) twoNodeChain),
      E₁.output = 2 ∧ E₁.price = 3 ∧
      E₁.allocation 0 = 3 / 2 ∧ E₁.allocation 1 = 1 / 2 ∧
      ∑ i ∈ Finset.range 2,
          ComputeCapacityRationing.shortfall
            twoNodeChain.demand E₁.allocation i = 1 ∧
      ∑ j : Fin 2, E₁.rent j * twoNodeChain.capacity j = 6 ∧
      ∑ j : Fin 2, E₂.rent j * twoNodeChain.capacity j = 6 ∧
      E₁.rent 0 = 3 ∧ E₁.rent 1 = 0 ∧
      E₂.rent 0 = 0 ∧ E₂.rent 1 = 3 / 2 ∧
      E₁.rent ≠ E₂.rent ∧
      ∀ Q' : ℝ, ∀ allocation' : ℕ → ℝ,
        ComputeCapacityRationing.PriorityAlloc 2
            twoNodeChain.demand Q' allocation' →
        2 * Q' ≤ 2 →
        Q' ≤ 1 ∧
        2 ≤ ∑ i ∈ Finset.range 2,
            ComputeCapacityRationing.shortfall
              twoNodeChain.demand allocation' i := by
  have hd : ∀ i : ℕ, 0 ≤ twoNodeChain.demand i := by
    intro i
    show 0 ≤ (if i = 0 then 3 / 2
      else if i = 1 then 3 / 2 else 0)
    split_ifs <;> norm_num
  have hcap : ∀ j : Fin 2, 0 ≤ twoNodeChain.capacity j := by
    intro j
    fin_cases j <;> norm_num [twoNodeChain]
  have hfeas : ∀ j : Fin 2,
      twoNodeChain.requirement j * 2
        ≤ twoNodeChain.capacity j := by
    intro j
    fin_cases j <;> norm_num [twoNodeChain]
  have hmax : ∀ Q : ℝ,
      (∀ j : Fin 2,
        twoNodeChain.requirement j * Q
          ≤ twoNodeChain.capacity j) → Q ≤ 2 := by
    intro Q hQ
    have h0 := hQ 0
    norm_num [twoNodeChain] at h0
    linarith
  obtain ⟨E₁, hout₁, hprice₁, halloc₁, hrent₁⟩ :=
    clearing_exists_of_binding (chain := twoNodeChain)
      (Q₀ := 2) (k := 0) (by norm_num) (by norm_num [twoNodeChain])
      hfeas hmax (by norm_num [twoNodeChain])
      (by norm_num [twoNodeChain]) hd
  obtain ⟨E₂, hout₂, hprice₂, halloc₂, hrent₂⟩ :=
    clearing_exists_of_binding (chain := twoNodeChain)
      (Q₀ := 2) (k := 1) (by norm_num) (by norm_num [twoNodeChain])
      hfeas hmax (by norm_num [twoNodeChain])
      (by norm_num [twoNodeChain]) hd
  have hcum : ComputeCapacityRationing.cumDemand
        twoNodeChain.demand twoNodeChain.classes = 3 := by
    show ComputeCapacityRationing.cumDemand
        twoNodeChain.demand 2 = 3
    norm_num [ComputeCapacityRationing.cumDemand, twoNodeChain,
      Finset.sum_range_succ]
  have hshort : ∑ i ∈ Finset.range twoNodeChain.classes,
        ComputeCapacityRationing.shortfall twoNodeChain.demand
          E₁.allocation i = 1 := by
    have h := (clearing_shortfall (J := Fin 2) (chain := twoNodeChain) (E := E₁) hd).1
    rw [hcum, hout₁] at h
    norm_num at h
    exact h
  have halloc0 : E₁.allocation 0 = 3 / 2 := by
    rw [halloc₁]
    unfold ComputeCapacityRationing.waterfill
      ComputeCapacityRationing.cumDemand twoNodeChain
    norm_num [Finset.sum_range_succ]
  have halloc1 : E₁.allocation 1 = 1 / 2 := by
    rw [halloc₁]
    unfold ComputeCapacityRationing.waterfill
      ComputeCapacityRationing.cumDemand twoNodeChain
    norm_num [Finset.sum_range_succ]
  have hrent₁0 : E₁.rent 0 = 3 := by
    rw [hrent₁, Function.update_self]
    norm_num [twoNodeChain]
  have hrent₁1 : E₁.rent 1 = 0 := by
    rw [hrent₁, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rfl
  have hrent₂0 : E₂.rent 0 = 0 := by
    rw [hrent₂, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  have hrent₂1 : E₂.rent 1 = 3 / 2 := by
    rw [hrent₂, Function.update_self]
    norm_num [twoNodeChain]
  refine ⟨E₁, E₂, hout₁, by rw [hprice₁]; norm_num [twoNodeChain],
    halloc0, halloc1, hshort,
    (clearing_total_rent (J := Fin 2) (chain := twoNodeChain) (E := E₁) hcap).1,
    (clearing_total_rent (J := Fin 2) (chain := twoNodeChain) (E := E₂) hcap).1,
    hrent₁0, hrent₁1, hrent₂0, hrent₂1,
    fun hEq => by
      have h := congrFun hEq 0
      rw [hrent₁0, hrent₂0] at h
      norm_num at h,
    fun Q' allocation' halloc' hfeas' => ?_⟩
  have hdrop := capacity_drop_propagates (J := Fin 2) (chain := twoNodeChain) (E := E₁) (k := 1)
    (cap' := 2) (Q' := Q') (allocation' := allocation') hd
    (by rw [hout₁]; norm_num [twoNodeChain])
    (by norm_num [twoNodeChain])
    (by norm_num [twoNodeChain])
    (by norm_num [twoNodeChain] at hfeas' ⊢; linarith)
    halloc'
    (by rw [hout₁, hcum]; norm_num)
  have hdropval : (twoNodeChain.capacity 1 - 2)
        / twoNodeChain.requirement 1 = 1 := by
    norm_num [twoNodeChain]
  constructor
  · have h := hdrop.1
    rw [hout₁, hdropval] at h
    linarith
  · have h := hdrop.2
    rw [hshort, hdropval] at h
    norm_num at h
    exact h

#print axioms NetworkClearingAndBottlenecks.witness_two_node

end NetworkClearingAndBottlenecks
