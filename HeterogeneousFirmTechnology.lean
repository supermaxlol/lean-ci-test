/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HeterogeneousComputeOperators
import CostBasedComputeDispatch
import ComputeOperatorEntryExit

/-!
# Heterogeneous firm technology (Stage 1368)

Milestone 11 (general production theory), Roadmap 1367-1416: different
firms, productivity, cost structures, technologies and capacities. The
landed base already carries much of the machinery in compute-operator
form. Stage 1153 (`HeterogeneousComputeOperators`) gives each operator
its own input requirements, dated capacity and unit cost, with scalar
productivity as the proportional special case
(`proportional_productivity`: requirements `a₀ k / θ j` give unit cost
`unitCost q a₀ / θ j`). Stage 1154 (`CostBasedComputeDispatch`) runs
the merit order across those costs and capacities. Stage 1157
(`ComputeOperatorEntryExit`) makes the active set an equilibrium
object, with entry cost `F j`, salvage `S j`, and the hysteresis band
between the exit threshold `S j / T` and the entry threshold `F j / T`.
What none of those stages states is the firm-population layer itself:
a population dispersed jointly in productivity, fixed cost and
capacity, the selection cutoff that dispersion induces at a common
price, what aggregate productivity is as a share-weighted object (and
how it decomposes into mean plus reallocation), and how entry/exit
thresholds differ firm by firm rather than only operator by operator.
This stage states that layer, in general firm terms, and cites the
landed operator results beside it whole.

A `FirmPopulation` over firms `J` carries, per firm, productivity
`θ j`, fixed cost, capacity, entry cost and salvage value. At output
price `p` and common input price `w` (the scalar-productivity slice of
Stage 1153: unit variable cost `w / θ j`), firm `j` operating at
capacity earns operating surplus `(p - w / θ j) * capacity j -
fixedCost j`; it is `Active` when that surplus is nonnegative.
Aggregate productivity at output shares `s` is the share-weighted mean
`∑ j, s j * θ j`, set against the unweighted mean productivity.

**Results.**

* `active_iff_margin`: selection in margin form. A firm with positive
  capacity is active exactly when its unit variable cost `w / θ j`
  does not exceed price net of fixed cost per unit capacity,
  `p - fixedCost j / capacity j`. Fixed cost and capacity enter
  selection only through that per-unit term: a high-fixed-cost firm
  needs either high productivity or large capacity to clear the same
  price.
* `active_iff_cutoff`: selection in cutoff form. When the net margin
  `p - fixedCost j / capacity j` is positive, firm `j` is active
  exactly when its productivity clears the firm-specific cutoff
  `w / (p - fixedCost j / capacity j)`. The cutoff is not a single
  industry number: it moves with each firm's own fixed cost and
  capacity, so two firms of equal productivity face different cutoffs
  whenever their fixed-cost-per-capacity differs.
* `selection_upward_in_productivity`: holding fixed cost and capacity
  equal, selection is upward closed in productivity — if the less
  productive firm is active at price `p`, so is the more productive
  one. This is the population form of Stage 1153's cost order being
  productivity order.
* `entry_threshold_heterogeneity`: holding productivity and capacity
  equal, a strictly lower fixed cost strictly separates firms: some
  price leaves the low-fixed-cost firm active and the
  high-fixed-cost firm inactive. Entry/exit thresholds are therefore
  heterogeneous even inside a single productivity class; productivity
  alone does not determine who is in.
* `entry_exit_thresholds_differ`: the Stage 1157 amortised thresholds
  `F j / T` and `S j / T` differ across firms whenever the underlying
  entry costs or salvage values differ, so the hysteresis band is a
  family of firm-specific bands, not one industry band.
* `aggregate_eq_mean_add_reallocation`: the Olley-Pakes style
  decomposition. Aggregate (share-weighted) productivity equals mean
  productivity plus a reallocation term
  `∑ j, (s j - 1 / card J) * (θ j - mean)`, the covariance between
  output share and productivity. Aggregate productivity exceeds the
  mean exactly when larger-share firms are the more productive ones.
* `aggregate_bounds`: with nonnegative shares summing to one,
  aggregate productivity lies between the least and greatest firm
  productivity in the population.
* `reallocation_gain`: shifting a share `δ > 0` of output from a less
  to a more productive firm, total shares preserved, raises aggregate
  productivity by exactly `δ * (θ j - θ i)`. Reallocation gains are
  quantified, not asserted: they are proportional to both the share
  moved and the productivity gap crossed.
* `cited_heterogeneous_base`: the landed legs cited whole — Stage
  1153 `proportional_productivity` (scalar productivity is the
  proportional-requirements special case, unit cost inversely
  proportional to `θ j`), Stage 1154 `dispatch_cost_is_input_bill`
  (merit-order dispatch cost at Stage 1153 unit costs equals the
  input bill; who produces matters for input use), and Stage 1157
  `hysteresis_band` (salvage below entry cost leaves a nonempty band
  of rents consistent with either activity status).
* `aggregate_not_pinned_by_mean_NEGATIVE` (NEGATIVE): mean
  productivity does not pin aggregate productivity. The same
  two-firm productivity distribution (productivities `1` and `3`,
  mean `2`) supports aggregate productivity `2` at equal shares and
  `3 / 2` when three quarters of output sits with the
  low-productivity firm. Dispersion plus adverse allocation lowers
  the aggregate at fixed mean; a mean-productivity statistic, alone,
  certifies nothing about the aggregate.
* `most_productive_need_not_be_largest_NEGATIVE` (NEGATIVE): the most
  productive firm need not be the largest. A firm four times as
  productive as its rival, with one tenth the capacity, is active
  alongside it and produces one tenth as much at capacity. Size is
  capacity, not productivity; selection does not equate the two.
* `witness_two_firm`: non-vacuity. Two firms, productivities `4` and
  `1`, fixed costs `1` and `2`, capacities `1` and `10`, entry costs
  `3` and `5`, salvage values `1` and `2`. At price `2` and input
  price `1` both are active; the productive firm's cutoff is `1`,
  cleared by its productivity `4`; mean productivity is `5 / 2` while
  capacity-share-weighted aggregate productivity is `14 / 11`, below
  the mean, with reallocation term `-27 / 22` — the large firm is the
  unproductive one, and the decomposition records exactly that. The
  Stage 1157 hysteresis band for the first firm is exhibited from the
  cited bundle.

**Supplied:** the firm population itself — productivities, fixed
costs, capacities, entry costs, salvage values — the common output and
input prices, and output shares where aggregate productivity is
stated; in the cited legs, requirement matrices, input prices,
dispatches and horizons as supplied there. **Derived:** the margin and
cutoff characterisations of selection, upward-closed selection in
productivity at fixed cost structure, strict separation by fixed cost
at fixed productivity, firm-specificity of entry/exit thresholds, the
mean-plus-reallocation decomposition, aggregate bounds, exact
reallocation gains, and the two NEGATIVEs.

**Built on.** Stage 1153 (`HeterogeneousComputeOperators`:
`unitCostOp`, `proportional_productivity`, `aggregate_cost` behind the
dispatch bill), Stage 1154 (`CostBasedComputeDispatch`:
`dispatchCost`, `dispatch_cost_is_input_bill`, merit order as the
allocation rule whose shares this stage aggregates), Stage 1157
(`ComputeOperatorEntryExit`: `hysteresis_band`, entry cost and salvage
as the threshold primitives). Every cited statement is used as proved
there, not re-derived. Draft stages 1347-1350 (network and entry
drafts) are not imported and nothing here depends on them.

**Status: PARTIAL.** The population layer is exact for the stated
slice: scalar productivity with unit cost `w / θ j` (Stage 1153's
proportional case), surplus evaluated at capacity, shares supplied
rather than derived from dispatch or demand. The general
requirement-matrix technology of Stage 1153 is cited, not re-stated in
firm terms; deriving the shares themselves from Stage 1154 merit
order plus Stage 1157 entry, so that aggregate productivity becomes an
equilibrium object rather than a share-weighted statistic, remains
open, as does any dynamics of the productivity distribution itself
(Stage 1370 territory).

**Not claimed.** No equilibrium existence for the heterogeneous
population, no derivation of output shares, prices, capacities or
productivities, no firm growth, learning or innovation, no ownership
or financing structure for entry cost, no welfare ranking of
allocations beyond the aggregate-productivity arithmetic stated, and
no number about any real industry.
-/

namespace HeterogeneousFirmTechnology

open scoped BigOperators

/-- A population of heterogeneous firms: per firm, productivity,
fixed cost, capacity, entry cost and salvage value. Each field on its
own line with its own type. -/
structure FirmPopulation (J : Type*) where
  productivity : J → ℝ
  fixedCost : J → ℝ
  capacity : J → ℝ
  entryCost : J → ℝ
  salvage : J → ℝ

#print axioms HeterogeneousFirmTechnology.FirmPopulation

/-- Unit variable cost at common input price `w`: the
scalar-productivity slice of Stage 1153, where requirements
`a₀ k / θ j` give unit cost inversely proportional to productivity. -/
noncomputable def unitCost {J : Type*} (P : FirmPopulation J) (w : ℝ) (j : J) : ℝ :=
  w / P.productivity j

#print axioms HeterogeneousFirmTechnology.unitCost

/-- Operating surplus of firm `j` at output price `p` and input price
`w`, operating at capacity: margin over unit variable cost, times
capacity, less fixed cost. -/
noncomputable def operatingSurplus {J : Type*} (P : FirmPopulation J) (p w : ℝ)
    (j : J) : ℝ :=
  (p - unitCost P w j) * P.capacity j - P.fixedCost j

#print axioms HeterogeneousFirmTechnology.operatingSurplus

/-- Firm `j` is active at prices `p, w` when operating at capacity
covers its fixed cost. -/
def Active {J : Type*} (P : FirmPopulation J) (p w : ℝ) (j : J) : Prop :=
  0 ≤ operatingSurplus P p w j

#print axioms HeterogeneousFirmTechnology.Active

/-- Mean (unweighted) productivity of a productivity distribution. -/
noncomputable def meanProductivity {J : Type*} [Fintype J] (θ : J → ℝ) : ℝ :=
  (∑ j : J, θ j) / (Fintype.card J : ℝ)

#print axioms HeterogeneousFirmTechnology.meanProductivity

/-- Aggregate productivity at output shares `s`: the share-weighted
mean of firm productivities. -/
def aggregateProductivity {J : Type*} [Fintype J] (s θ : J → ℝ) : ℝ :=
  ∑ j : J, s j * θ j

#print axioms HeterogeneousFirmTechnology.aggregateProductivity

/-- The reallocation term: covariance between output share and
productivity, share and productivity each centred at their
equal-share and mean values. -/
noncomputable def reallocationTerm {J : Type*} [Fintype J] (s θ : J → ℝ) : ℝ :=
  ∑ j : J, (s j - 1 / (Fintype.card J : ℝ)) * (θ j - meanProductivity θ)

#print axioms HeterogeneousFirmTechnology.reallocationTerm

/-- **Selection in margin form.** With positive capacity, firm `j` is
active exactly when its unit variable cost does not exceed price net
of fixed cost per unit capacity. Fixed cost and capacity enter
selection only through the per-unit term `fixedCost j / capacity j`. -/
theorem active_iff_margin {J : Type*} (P : FirmPopulation J) (p w : ℝ)
    (j : J) (hcap : 0 < P.capacity j) :
    Active P p w j ↔
      unitCost P w j ≤ p - P.fixedCost j / P.capacity j := by
  unfold Active operatingSurplus
  have hiff : (unitCost P w j ≤ p - P.fixedCost j / P.capacity j) ↔
      P.fixedCost j / P.capacity j ≤ p - unitCost P w j := by
    constructor <;> intro h <;> linarith
  rw [hiff, div_le_iff₀ hcap]
  constructor <;> intro h <;> linarith

#print axioms HeterogeneousFirmTechnology.active_iff_margin

/-- **Selection in cutoff form.** When price net of fixed cost per
unit capacity is positive, firm `j` is active exactly when its
productivity clears the firm-specific cutoff
`w / (p - fixedCost j / capacity j)`. The cutoff moves with the
firm's own cost structure; there is no single industry cutoff unless
fixed cost per unit capacity is common. -/
theorem active_iff_cutoff {J : Type*} (P : FirmPopulation J) (p w : ℝ)
    (j : J) (hθ : 0 < P.productivity j) (hcap : 0 < P.capacity j)
    (hd : 0 < p - P.fixedCost j / P.capacity j) :
    Active P p w j ↔
      w / (p - P.fixedCost j / P.capacity j) ≤ P.productivity j := by
  rw [active_iff_margin P p w j hcap]
  unfold unitCost
  constructor
  · intro h
    rw [div_le_iff₀ hd, mul_comm]
    exact (div_le_iff₀ hθ).mp h
  · intro h
    rw [div_le_iff₀ hθ, mul_comm]
    exact (div_le_iff₀ hd).mp h

#print axioms HeterogeneousFirmTechnology.active_iff_cutoff

/-- **Selection is upward closed in productivity.** At equal fixed
cost and capacity, with nonnegative input price and capacity, if the
less productive firm is active then so is the more productive one:
cost order is productivity order, as in Stage 1153. -/
theorem selection_upward_in_productivity {J : Type*}
    (P : FirmPopulation J) (p w : ℝ) (i j : J)
    (hw : 0 ≤ w) (hθi : 0 < P.productivity i)
    (hθ : P.productivity i ≤ P.productivity j)
    (hF : P.fixedCost i = P.fixedCost j)
    (hcap : P.capacity i = P.capacity j)
    (hcap0 : 0 ≤ P.capacity j)
    (hi : Active P p w i) :
    Active P p w j := by
  have hθj : 0 < P.productivity j := lt_of_lt_of_le hθi hθ
  have hinv : (P.productivity j)⁻¹ ≤ (P.productivity i)⁻¹ :=
    inv_anti₀ hθi hθ
  have hcost : unitCost P w j ≤ unitCost P w i := by
    unfold unitCost
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hw
  have hmargin : (p - unitCost P w i) * P.capacity j ≤
      (p - unitCost P w j) * P.capacity j :=
    mul_le_mul_of_nonneg_right (by linarith) hcap0
  unfold Active operatingSurplus at hi ⊢
  rw [hcap, hF] at hi
  linarith

#print axioms HeterogeneousFirmTechnology.selection_upward_in_productivity

/-- **Entry thresholds are heterogeneous at fixed productivity.** Two
firms of equal productivity and capacity, the first with strictly
lower fixed cost, are separated by some price: the low-fixed-cost
firm active, the high-fixed-cost firm inactive. Productivity alone
does not determine who is in; cost structure does part of the
selecting. -/
theorem entry_threshold_heterogeneity {J : Type*}
    (P : FirmPopulation J) (w : ℝ) (i j : J)
    (hθ : P.productivity i = P.productivity j)
    (hcap : P.capacity i = P.capacity j)
    (hcap0 : 0 < P.capacity i)
    (hF : P.fixedCost i < P.fixedCost j) :
    ∃ p : ℝ, Active P p w i ∧ ¬ Active P p w j := by
  refine ⟨w / P.productivity i +
    (P.fixedCost i + P.fixedCost j) / (2 * P.capacity i), ?_, ?_⟩
  · have hcapne : P.capacity i ≠ 0 := ne_of_gt hcap0
    have key : (P.fixedCost i + P.fixedCost j) / (2 * P.capacity i) *
        P.capacity i = (P.fixedCost i + P.fixedCost j) / 2 := by
      rw [div_mul_eq_mul_div]
      exact mul_div_mul_right _ _ hcapne
    unfold Active operatingSurplus unitCost
    rw [add_sub_cancel_left]
    linarith
  · have hcapne : P.capacity i ≠ 0 := ne_of_gt hcap0
    have key : (P.fixedCost i + P.fixedCost j) / (2 * P.capacity i) *
        P.capacity j = (P.fixedCost i + P.fixedCost j) / 2 := by
      rw [← hcap, div_mul_eq_mul_div]
      exact mul_div_mul_right _ _ hcapne
    unfold Active operatingSurplus unitCost
    rw [← hθ, add_sub_cancel_left]
    linarith

#print axioms HeterogeneousFirmTechnology.entry_threshold_heterogeneity

/-- **Entry and exit thresholds differ firm by firm.** The Stage 1157
amortised entry threshold `entryCost j / T` and exit threshold
`salvage j / T` differ across firms whenever the underlying entry
costs or salvage values differ: the hysteresis band is a family of
firm-specific bands. -/
theorem entry_exit_thresholds_differ {J : Type*} (P : FirmPopulation J)
    (T : ℕ) (hT : 0 < T) (i j : J)
    (hF : P.entryCost i ≠ P.entryCost j)
    (hS : P.salvage i ≠ P.salvage j) :
    P.entryCost i / (T : ℝ) ≠ P.entryCost j / (T : ℝ) ∧
      P.salvage i / (T : ℝ) ≠ P.salvage j / (T : ℝ) := by
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hT
  constructor
  · intro h
    apply hF
    have hmul := congrArg (fun x : ℝ => x * (T : ℝ)) h
    rwa [div_mul_cancel₀ _ hT', div_mul_cancel₀ _ hT'] at hmul
  · intro h
    apply hS
    have hmul := congrArg (fun x : ℝ => x * (T : ℝ)) h
    rwa [div_mul_cancel₀ _ hT', div_mul_cancel₀ _ hT'] at hmul

#print axioms HeterogeneousFirmTechnology.entry_exit_thresholds_differ

/-- **Aggregate productivity decomposes as mean plus reallocation.**
With output shares summing to one, share-weighted aggregate
productivity equals unweighted mean productivity plus the
share-productivity covariance term. The aggregate beats the mean
exactly when output is allocated disproportionately to the more
productive firms; misallocation is measured, not assumed away. -/
theorem aggregate_eq_mean_add_reallocation {J : Type*} [Fintype J]
    [Nonempty J] {s θ : J → ℝ} (hs : ∑ j : J, s j = 1) :
    aggregateProductivity s θ =
      meanProductivity θ + reallocationTerm s θ := by
  have hn : (Fintype.card J : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hmean : (1 / (Fintype.card J : ℝ)) * (∑ j : J, θ j) =
      meanProductivity θ := by
    unfold meanProductivity
    rw [one_div, inv_mul_eq_div]
  have hexp : reallocationTerm s θ =
      aggregateProductivity s θ - meanProductivity θ := by
    unfold reallocationTerm aggregateProductivity
    have hterm : (∑ j : J, (s j - 1 / (Fintype.card J : ℝ)) *
        (θ j - meanProductivity θ)) =
        ∑ j : J, (s j * θ j - s j * meanProductivity θ -
          (1 / (Fintype.card J : ℝ)) * θ j +
          (1 / (Fintype.card J : ℝ)) * meanProductivity θ) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib]
    have h1 : (∑ j : J, s j * meanProductivity θ) =
        meanProductivity θ := by
      rw [← Finset.sum_mul, hs, one_mul]
    have h2 : (∑ j : J, (1 / (Fintype.card J : ℝ)) * θ j) =
        meanProductivity θ := by
      rw [← Finset.mul_sum]
      exact hmean
    have h3 : (∑ _j : J, (1 / (Fintype.card J : ℝ)) *
        meanProductivity θ) = meanProductivity θ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel hn, one_mul]
    rw [h1, h2, h3]
    ring
  linarith

#print axioms HeterogeneousFirmTechnology.aggregate_eq_mean_add_reallocation

/-- **Aggregate productivity is bounded by the population extremes.**
Nonnegative output shares summing to one put the share-weighted
aggregate between the least and greatest firm productivity present. -/
theorem aggregate_bounds {J : Type*} [Fintype J] {s θ : J → ℝ}
    {lo hi : ℝ} (hs0 : ∀ j : J, 0 ≤ s j) (hs : ∑ j : J, s j = 1)
    (hθ : ∀ j : J, lo ≤ θ j ∧ θ j ≤ hi) :
    lo ≤ aggregateProductivity s θ ∧ aggregateProductivity s θ ≤ hi := by
  unfold aggregateProductivity
  constructor
  · calc lo = ∑ j : J, s j * lo := by
          rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ j : J, s j * θ j :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hθ j).1 (hs0 j)
  · calc (∑ j : J, s j * θ j) ≤ ∑ j : J, s j * hi :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hθ j).2 (hs0 j)
      _ = hi := by rw [← Finset.sum_mul, hs, one_mul]

#print axioms HeterogeneousFirmTechnology.aggregate_bounds

/-- **Reallocation gains are exact.** Shifting output share `δ > 0`
from firm `i` to a strictly more productive firm `j` preserves total
shares and raises aggregate productivity by exactly
`δ * (θ j - θ i)`: proportional to the share moved and to the
productivity gap crossed, no more and no less. -/
theorem reallocation_gain {J : Type*} [Fintype J] [DecidableEq J]
    {s θ : J → ℝ} {i j : J} {δ : ℝ}
    (hij : i ≠ j) (hδ : 0 < δ) (hθ : θ i < θ j)
    (hs : ∑ k : J, s k = 1) :
    (∑ k : J, (s k + (if k = j then δ else 0) -
      (if k = i then δ else 0))) = 1 ∧
    aggregateProductivity
        (fun k : J => s k + (if k = j then δ else 0) -
          (if k = i then δ else 0)) θ =
      aggregateProductivity s θ + δ * (θ j - θ i) ∧
    aggregateProductivity s θ <
      aggregateProductivity
        (fun k : J => s k + (if k = j then δ else 0) -
          (if k = i then δ else 0)) θ := by
  have hsumj : (∑ k : J, (if k = j then δ else 0)) = δ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hsumi : (∑ k : J, (if k = i then δ else 0)) = δ := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have htermj : (∑ k : J, (if k = j then δ else 0) * θ k) =
      δ * θ j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have htermi : (∑ k : J, (if k = i then δ else 0) * θ k) =
      δ * θ i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hshares : (∑ k : J, (s k + (if k = j then δ else 0) -
      (if k = i then δ else 0))) = 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs, hsumj, hsumi]
    ring
  have hagg : aggregateProductivity
        (fun k : J => s k + (if k = j then δ else 0) -
          (if k = i then δ else 0)) θ =
      aggregateProductivity s θ + δ * (θ j - θ i) := by
    unfold aggregateProductivity
    have hterm : (∑ k : J, (s k + (if k = j then δ else 0) -
        (if k = i then δ else 0)) * θ k) =
        ∑ k : J, (s k * θ k + (if k = j then δ else 0) * θ k -
          (if k = i then δ else 0) * θ k) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, htermj,
      htermi]
    ring
  refine ⟨hshares, hagg, ?_⟩
  rw [hagg]
  have hpos : 0 < δ * (θ j - θ i) :=
    mul_pos hδ (sub_pos.mpr hθ)
  linarith

#print axioms HeterogeneousFirmTechnology.reallocation_gain

/-- **The landed heterogeneous base, cited whole.** Stage 1153
`proportional_productivity`: scalar productivity is the proportional
special case, unit cost `unitCost q a₀ / θ j`. Stage 1154
`dispatch_cost_is_input_bill`: dispatch cost at Stage 1153 unit costs
equals the input bill, so who produces matters for input use. Stage
1157 `hysteresis_band`: salvage below entry cost leaves a nonempty
band of per-date rents consistent with either activity status. None
of these is re-derived here. -/
theorem cited_heterogeneous_base :
    (∀ (J ι : Type*) [Fintype J] [Fintype ι] (a : J → ι → ℝ)
        (q : ι → ℝ) (a₀ : ι → ℝ) (θ : J → ℝ) (j : J),
      (∀ k : ι, a j k = a₀ k / θ j) →
        HeterogeneousComputeOperators.unitCostOp q a j =
          JointComputeFactorChoice.unitCost q a₀ / θ j) ∧
    (∀ (J ι : Type*) [Fintype J] [Fintype ι] [DecidableEq J]
        (a : J → ι → ℝ) (q : ι → ℝ) (x : J → ℝ),
      CostBasedComputeDispatch.dispatchCost
          (fun j : J => HeterogeneousComputeOperators.unitCostOp q a j)
          x =
        ∑ k : ι, q k * (∑ j : J, a j k * x j)) ∧
    (∀ (J : Type*) [Fintype J] [DecidableEq J] (F S : J → ℝ) (T : ℕ)
        (j : J),
      S j < F j → 0 < T →
        ∃ r : ℝ, S j / (T : ℝ) < r ∧ r < F j / (T : ℝ) ∧
          ¬ F j / (T : ℝ) < r ∧ ¬ r < S j / (T : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro J ι _ _ a q a₀ θ j ha
    exact HeterogeneousComputeOperators.proportional_productivity
      (a := a) (q := q) (a₀ := a₀) (θ := θ) (j := j) ha
  · intro J ι _ _ _ a q x
    exact CostBasedComputeDispatch.dispatch_cost_is_input_bill
      (a := a) (q := q) (x := x)
  · intro J _ _ F S T j hSF hT
    exact ComputeOperatorEntryExit.hysteresis_band
      (F := F) (S := S) (T := T) (j := j) hSF hT

#print axioms HeterogeneousFirmTechnology.cited_heterogeneous_base

/-- **NEGATIVE: mean productivity does not pin aggregate
productivity.** One productivity distribution, productivities `1` and
`3` with mean `2`, supports aggregate productivity `2` at equal
shares and `3 / 2` when three quarters of output sits with the
low-productivity firm. Dispersion with adverse allocation lowers the
aggregate at fixed mean; the mean alone certifies nothing about the
aggregate, and any statistic that reports only the mean hides the
reallocation term. -/
theorem aggregate_not_pinned_by_mean_NEGATIVE :
    ∃ θ θ' s s' : Fin 2 → ℝ,
      meanProductivity θ = meanProductivity θ' ∧
      (∑ j : Fin 2, s j) = 1 ∧ (∑ j : Fin 2, s' j) = 1 ∧
      (∀ j : Fin 2, 0 ≤ s j) ∧ (∀ j : Fin 2, 0 ≤ s' j) ∧
      aggregateProductivity s θ = 2 ∧
      aggregateProductivity s' θ' = 3 / 2 ∧
      aggregateProductivity s' θ' < aggregateProductivity s θ := by
  refine ⟨fun j : Fin 2 => if j = 0 then 1 else 3,
    fun j : Fin 2 => if j = 0 then 1 else 3,
    fun _j : Fin 2 => 1 / 2,
    fun j : Fin 2 => if j = 0 then 3 / 4 else 1 / 4,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [meanProductivity, Fin.sum_univ_two] <;> norm_num
  · simp [Fin.sum_univ_two] <;> norm_num
  · simp [Fin.sum_univ_two] <;> norm_num
  · intro j
    fin_cases j <;> norm_num
  · intro j
    fin_cases j <;> norm_num
  · simp [aggregateProductivity, Fin.sum_univ_two] <;> norm_num
  · simp [aggregateProductivity, Fin.sum_univ_two] <;> norm_num
  · simp [aggregateProductivity, Fin.sum_univ_two] <;> norm_num

#print axioms HeterogeneousFirmTechnology.aggregate_not_pinned_by_mean_NEGATIVE

/-- **NEGATIVE: the most productive firm need not be the largest.**
A firm four times as productive as its rival, with one tenth the
capacity and higher fixed cost, is active alongside it at the same
prices and produces one tenth as much at capacity. Selection does not
equate productivity with size; capacity dispersion can dominate
productivity dispersion in determining who produces how much. -/
theorem most_productive_need_not_be_largest_NEGATIVE :
    ∃ P : FirmPopulation (Fin 2), ∃ p w : ℝ,
      P.productivity 1 < P.productivity 0 ∧
      P.capacity 0 < P.capacity 1 ∧
      Active P p w 0 ∧ Active P p w 1 := by
  refine ⟨⟨fun j : Fin 2 => if j = 0 then 4 else 1,
    fun j : Fin 2 => if j = 0 then 1 else 2,
    fun j : Fin 2 => if j = 0 then 1 else 10,
    fun j : Fin 2 => if j = 0 then 3 else 5,
    fun j : Fin 2 => if j = 0 then 1 else 2⟩, 2, 1, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Active, operatingSurplus, unitCost]

#print axioms HeterogeneousFirmTechnology.most_productive_need_not_be_largest_NEGATIVE

/-- The two-firm witness population: productivities `4` and `1`,
fixed costs `1` and `2`, capacities `1` and `10`, entry costs `3` and
`5`, salvage values `1` and `2`. The productive firm is small; the
large firm is unproductive. Each field on its own line. -/
def witnessPopulation : FirmPopulation (Fin 2) where
  productivity := fun j : Fin 2 => if j = 0 then 4 else 1
  fixedCost := fun j : Fin 2 => if j = 0 then 1 else 2
  capacity := fun j : Fin 2 => if j = 0 then 1 else 10
  entryCost := fun j : Fin 2 => if j = 0 then 3 else 5
  salvage := fun j : Fin 2 => if j = 0 then 1 else 2

#print axioms HeterogeneousFirmTechnology.witnessPopulation

/-- **Non-vacuity witness.** In `witnessPopulation` every firm has
positive productivity and capacity and salvage below entry cost; at
price `2` and input price `1` both firms are active, the productive
firm clearing its cutoff `1` with productivity `4`; mean productivity
is `5 / 2` while capacity-share-weighted aggregate productivity is
`14 / 11`, below the mean, reallocation term `-27 / 22`, and the
mean-plus-reallocation identity holds at those shares; the most
productive firm is the smaller one; entry and exit thresholds differ
across the two firms; and the cited Stage 1157 hysteresis band for
the first firm is nonempty. The headline hypotheses are discharged,
not merely stated. -/
theorem witness_two_firm :
    (∀ j : Fin 2, 0 < witnessPopulation.productivity j ∧
      0 < witnessPopulation.capacity j ∧
      witnessPopulation.salvage j < witnessPopulation.entryCost j) ∧
    Active witnessPopulation 2 1 0 ∧
    Active witnessPopulation 2 1 1 ∧
    (1 : ℝ) / (2 - 1 / 1) ≤ witnessPopulation.productivity 0 ∧
    meanProductivity witnessPopulation.productivity = 5 / 2 ∧
    aggregateProductivity
        (fun j : Fin 2 => if j = 0 then 1 / 11 else 10 / 11)
        witnessPopulation.productivity = 14 / 11 ∧
    aggregateProductivity
        (fun j : Fin 2 => if j = 0 then 1 / 11 else 10 / 11)
        witnessPopulation.productivity <
      meanProductivity witnessPopulation.productivity ∧
    reallocationTerm
        (fun j : Fin 2 => if j = 0 then 1 / 11 else 10 / 11)
        witnessPopulation.productivity = -27 / 22 ∧
    aggregateProductivity
        (fun j : Fin 2 => if j = 0 then 1 / 11 else 10 / 11)
        witnessPopulation.productivity =
      meanProductivity witnessPopulation.productivity +
        reallocationTerm
          (fun j : Fin 2 => if j = 0 then 1 / 11 else 10 / 11)
          witnessPopulation.productivity ∧
    witnessPopulation.productivity 1 <
      witnessPopulation.productivity 0 ∧
    witnessPopulation.capacity 0 < witnessPopulation.capacity 1 ∧
    witnessPopulation.entryCost 0 / (1 : ℝ) ≠
      witnessPopulation.entryCost 1 / (1 : ℝ) ∧
    witnessPopulation.salvage 0 / (1 : ℝ) ≠
      witnessPopulation.salvage 1 / (1 : ℝ) ∧
    (∃ r : ℝ, witnessPopulation.salvage 0 / (1 : ℝ) < r ∧
      r < witnessPopulation.entryCost 0 / (1 : ℝ) ∧
      ¬ witnessPopulation.entryCost 0 / (1 : ℝ) < r ∧
      ¬ r < witnessPopulation.salvage 0 / (1 : ℝ)) := by
  have hactive0 : Active witnessPopulation 2 1 0 := by
    norm_num [Active, operatingSurplus, unitCost, witnessPopulation]
  have hactive1 : Active witnessPopulation 2 1 1 := by
    norm_num [Active, operatingSurplus, unitCost, witnessPopulation]
  have hcutoff : (1 : ℝ) / (2 - 1 / 1) ≤
      witnessPopulation.productivity 0 := by
    have h := (active_iff_cutoff witnessPopulation 2 1 0
      (by norm_num [witnessPopulation])
      (by norm_num [witnessPopulation])
      (by norm_num [witnessPopulation])).mp hactive0
    norm_num [witnessPopulation] at h ⊢
  have hshares : (∑ j : Fin 2,
      (fun j : Fin 2 => if j = 0 then (1 : ℝ) / 11 else 10 / 11) j) =
      1 := by
    simp [Fin.sum_univ_two] <;> norm_num
  have hdecomp := aggregate_eq_mean_add_reallocation
    (s := fun j : Fin 2 => if j = 0 then (1 : ℝ) / 11 else 10 / 11)
    (θ := witnessPopulation.productivity) hshares
  have hthresholds := entry_exit_thresholds_differ witnessPopulation 1
    (by norm_num) 0 1
    (by norm_num [witnessPopulation])
    (by norm_num [witnessPopulation])
  have hband : ∃ r : ℝ, witnessPopulation.salvage 0 / (1 : ℝ) < r ∧
      r < witnessPopulation.entryCost 0 / (1 : ℝ) ∧
      ¬ witnessPopulation.entryCost 0 / (1 : ℝ) < r ∧
      ¬ r < witnessPopulation.salvage 0 / (1 : ℝ) := by
    have h := cited_heterogeneous_base.{0, 0, 0, 0, 0}.2.2 (Fin 2) witnessPopulation.entryCost
      witnessPopulation.salvage 1 0
      (by norm_num [witnessPopulation]) (by norm_num)
    simpa using h
  refine ⟨?_, hactive0, hactive1, hcutoff, ?_, ?_, ?_, ?_, hdecomp,
    ?_, ?_, ?_, ?_, hband⟩
  · intro j
    fin_cases j <;> norm_num [witnessPopulation]
  · simp [meanProductivity, Fin.sum_univ_two, witnessPopulation] <;>
      norm_num
  · simp [aggregateProductivity, Fin.sum_univ_two, witnessPopulation] <;>
      norm_num
  · simp [aggregateProductivity, meanProductivity, Fin.sum_univ_two,
      witnessPopulation] <;> norm_num
  · simp [reallocationTerm, meanProductivity, Fin.sum_univ_two,
      witnessPopulation] <;> norm_num
  · norm_num [witnessPopulation]
  · norm_num [witnessPopulation]
  · simpa using hthresholds.1
  · simpa using hthresholds.2

#print axioms HeterogeneousFirmTechnology.witness_two_firm

end HeterogeneousFirmTechnology
