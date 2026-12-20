/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CostBasedComputeDispatch
import HeterogeneousComputeOperators
import FirmOptimalComputeDemand
import ComputeAugmentedProduction
import MaximumTheorem
import TiedBottleneckRentAllocation
import StrategicComputeCompetition
import OperatorCapacityInvestment
import ComputeFeasibleStateInvariant

/-!
# Operator best-response correspondences (Stage 1239)

Wave 10 turns the programme's optimality predicates into
correspondences and proves existence of equilibrium in restricted
form (Stage 1244). This stage is the operator/firm side: dispatch
argmin and operator supply are nonempty, convex-valued and
closed-graph; firm compute demand is a singleton, continuous on a
truncated price domain. Ties are the content, not a nuisance: they
are exactly where the correspondence is genuinely set-valued and no
continuous selection exists, which is why correspondence methods
(Kakutani/GND, Stage 1244) are necessary rather than decorative.

The three correspondences are `dispatchBR` (cost-minimal feasible
dispatch, Stage 1154, encoded through `MaximumTheorem.argmax` —
that lineage only; no other `argmax` convention is imported into
this file), `supplyBR` (profit-maximal operator output at a common
price against Stage 1153 unit costs, one date, capacities
`cap : J → ℝ`), and `firmDemandBR` (Stage 1169 derived demand as a
singleton). The price truncation in the headline is
`Set.Icc pmin pmax` with `0 < pmin`, and
`firmDemandBR_on_priceBox` binds it to Stage 1238's `Truncation`
and `PriceBox`: at one shared truncation the Stage 1238
stock/share/price projection is nonempty, compact and convex, and
firm demand on that same price box is the singleton with its
expenditure identity and continuity. The binding is proved, not
asserted by matching interval shapes.
`demand_no_zero_price_extension` proves the floor is load-bearing,
so no stage may extend firm demand to price zero by convention.

**Supplied:** operator costs, capacities, requirements, shared
input capacities, attainable demand, input prices, the price
truncation. **Derived:** the three correspondences with their
Kakutani properties and identifications, the strategic membership
characterisations, and the two NEGATIVE boundaries.

**Results.**

* `dispatchBR_properties`: at non-negative capacities with
  attainable demand, the feasible polytope is compact (closed by
  sequences, inside the capacity box), so `dispatchBR` is nonempty
  (`MaximumTheorem.argmax_nonempty`), convex-valued (linear
  objective, `MaximumTheorem.argmax_convex` under proved
  quasi-concavity), and closed-graph in the cost vector at fixed
  feasible set (`MaximumTheorem.argmax_closedGraph`; the feasible
  correspondence is constant in costs, so lower hemicontinuity is
  exact, not assumed). Closed graph jointly in demand `D` is not
  claimed: lower hemicontinuity of the feasible set in `D` fails
  at the capacity boundary, and Stage 1244 must carry that
  restriction explicitly.
* `dispatchBR_identification`: membership is feasibility plus
  cost-minimality; merit-order dispatch is a best response
  (Stage 1154 `merit_order_optimal`); a best response that is also
  optimal over the box-and-total relaxation is pairwise merit-order
  at some threshold (`pairwise_merit_of_optimal`,
  `merit_order_of_optimal`) — with binding shared inputs that
  identification is stated only under Stage 1160's named
  `ShadowPriceExistence` interface, so LP duality is not smuggled
  in; demand above total capacity makes the correspondence empty
  (`infeasible_above_capacity`); identical costs recover Stage
  1137 (every feasible dispatch is a best response); distinct
  costs plus pairwise merit pin the dispatch
  (`dispatch_unique_of_distinct_costs`).
* `supplyBR_characterisation`: supply best responses are exactly
  the bounded outputs running at capacity below price and shut
  down above price (proved directly by single-coordinate
  deviation; Stage 1153 `supply_regimes` is the same economics in
  feasible-plan/profit form). At price equal to unit cost the
  coordinate is free.
* `supplyBR_properties`: supply is nonempty at every price,
  convex-valued (product of points and intervals, through the
  characterisation), closed-graph in price (sequential, profit
  linear in price and quantity), and at a tie the value contains
  the full segment of the tied coordinate — convex-valuedness is
  tight, not an artifact.
* `firmDemandBR_singleton_continuous`: on the truncated price
  domain firm demand is the singleton `{Cstar … p}`, `Cstar` is
  continuous in price there (new proof: constant-over-price to a
  real power, positive base), membership at non-negative quantity
  is exactly profit maximality (Stage 1169 `profit_max`), at
  positive quantity exactly the marginal condition
  (`optimal_iff_marginal`), and expenditure is the compute share
  of output, `p * Cstar = γ * Y` (`demand_derived`) — the budget
  leg Stage 1243 consumes.
* `firmDemandBR_on_priceBox` (composition with Stage 1238): for a
  truncation with non-negative stock caps and `0 < pmin ≤ pmax`,
  Stage 1238 `feasible_nonempty_compact_convex`, applied at its
  concrete valid witness parameters, gives the nonempty, compact,
  convex stock/share/price projection ending in `PriceBox tr`;
  at every price in that same `PriceBox tr`, firm demand is the
  `Cstar` singleton and `p * Cstar = γ * Y`, and `Cstar` is
  continuous on `PriceBox tr`. One shared truncation object
  carries both conclusions.
* `strategic_identification`: Stage 1158 Nash equilibrium is the
  markup membership conditions (`markup_equation`), Stage 1161
  capacity best response is the corner-or-marginal-revenue
  dichotomy (`best_response_iff`), the `∑ K = 0` singularity of
  `investPayoff` pays exactly zero at the zero profile, and the
  symmetric strategic equilibrium exists
  (`symmetric_equilibrium`). Asymmetric Nash existence is not
  claimed here.
* `supply_not_function` (NEGATIVE): at a tie the supply value
  contains two distinct points and every selection is
  discontinuous at the tie — capacity above, zero below — so no
  continuous-selection (Berge) route exists for the operator side.
  Dispatch ties likewise contain two distinct best responses
  (Stage 1154 `ties_not_pinned`), and at identical unit costs
  every split of a fixed total earns the same profit
  (Stage 1153 `equal_cost_split_free`).
* `demand_no_zero_price_extension` (NEGATIVE): firm demand tends
  to infinity as price tends to zero from above (Stage 1169
  `demand_unbounded_low_price`), is unbounded on every
  neighbourhood of zero, and has no finite limit there. The price
  floor in the truncation is load-bearing; an existence claim at
  price zero in this form is false.

**Built on.** Stage 1154 (`FeasibleDispatch`, `dispatchCost`,
`MeritOrder`, `PairwiseMerit`, `merit_order_optimal`,
`pairwise_merit_of_optimal`, `merit_order_of_optimal`,
`dispatch_unique_of_distinct_costs`, `ties_not_pinned`,
`infeasible_above_capacity`, `identical_costs_recover_1137`);
Stage 1153 (`unitCostOp`, `equal_cost_split_free`); Stage 1169
(`Cstar`, `profit`, `profit_max`, `optimal_iff_marginal`,
`demand_derived`, `demand_unbounded_low_price`); Stage 257
`MaximumTheorem` (`argmax`, `argmax_nonempty`, `argmax_convex`,
`argmax_closedGraph` — this lineage only); Stage 1160
(`ShadowPriceExistence`, `ShadowPrices`,
`optimal_iff_shadow_prices`); Stage 1158 (`NashEq`,
`stratProfit`, `markup_equation`, `symmetric_equilibrium`);
Stage 1161 (`investPayoff`, `best_response_iff`); Stage 1238
(`Truncation`, `PriceBox`, `shareSet`,
`feasible_nonempty_compact_convex`, applied at the concrete valid
witness parameters of Stage 1237).

**Status: PARTIAL.** The three correspondences carry the Kakutani
properties where they are true, with identifications. Shared-input
shadow prices remain a named interface (LP strong duality is not
in the programme); closed graph in demand is not claimed (lower
hemicontinuity fails at the capacity boundary); strategic
asymmetric existence is deferred to Stage 1244 under its stated
restrictions. Integrated; CI compiles the library.
Manifest, lakefile and axiom-log entries follow CI confirmation.

**Not claimed.** Any equilibrium or existence theorem (Stage
1244); uniqueness of dispatch or supply at ties (the NEGATIVE is
the opposite); continuity of any operator selection; firm demand
at price zero; shadow-price existence in the shared-input regime;
any number about a real economy.
-/

namespace OperatorBestResponseCorrespondence

open scoped BigOperators
open Finset Filter Topology

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq J]

/-- Cost-minimal feasible dispatch as a correspondence in the cost
vector: Stage 1154 feasibility, Stage 257 `argmax` of negative
dispatch cost over the (cost-constant) feasible polytope. -/
def dispatchBR (c cap : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ) (D : ℝ) :
    Set (J → ℝ) :=
  MaximumTheorem.argmax
    (fun pr : (J → ℝ) × (J → ℝ) =>
      -CostBasedComputeDispatch.dispatchCost pr.1 pr.2)
    (fun _ => {x | CostBasedComputeDispatch.FeasibleDispatch cap a X D x}) c

/-- Profit-maximal operator supply at common price `p` against
Stage 1153 unit costs, one date: bounded output maximising
`∑ j, (p - unitCostOp q a j) * x j`. -/
def supplyBR (q : ι → ℝ) (a : J → ι → ℝ) (cap : J → ℝ) (p : ℝ) :
    Set (J → ℝ) :=
  {x | (∀ j, 0 ≤ x j ∧ x j ≤ cap j) ∧
    ∀ y : J → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ cap j) →
      ∑ j, (p - HeterogeneousComputeOperators.unitCostOp q a j) * y j
        ≤ ∑ j, (p - HeterogeneousComputeOperators.unitCostOp q a j) * x j}

/-- Firm compute demand as a correspondence: the Stage 1169
derived-demand singleton. Meaningful at positive price; the
truncation that keeps price positive is stated where used. -/
def firmDemandBR (A α γ K L p : ℝ) : Set ℝ :=
  {FirmOptimalComputeDemand.Cstar A α γ K L p}

#print axioms OperatorBestResponseCorrespondence.dispatchBR
#print axioms OperatorBestResponseCorrespondence.supplyBR
#print axioms OperatorBestResponseCorrespondence.firmDemandBR

omit [Fintype ι] [DecidableEq J] in
/-- **Dispatch best response: nonempty, convex-valued, closed
graph in costs.** The feasible polytope is compact at
non-negative capacities; the objective is linear; the feasible
correspondence is constant in the cost vector, so the maximum
theorem's lower hemicontinuity hypothesis holds exactly. -/
theorem dispatchBR_properties (c cap : J → ℝ) (a : J → ι → ℝ)
    (X : ι → ℝ) (D : ℝ) (_hcap : ∀ j, 0 ≤ cap j)
    (hne : ∃ x, CostBasedComputeDispatch.FeasibleDispatch cap a X D x) :
    (dispatchBR c cap a X D).Nonempty ∧
    Convex ℝ (dispatchBR c cap a X D) ∧
    IsClosed {pr : (J → ℝ) × (J → ℝ) | pr.2 ∈ dispatchBR pr.1 cap a X D} ∧
    IsCompact {x | CostBasedComputeDispatch.FeasibleDispatch cap a X D x} := by
  have hclosed :
      IsClosed {x : J → ℝ |
        CostBasedComputeDispatch.FeasibleDispatch cap a X D x} := by
    apply IsSeqClosed.isClosed
    intro u l hu hl
    have hcoord : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 (l j)) :=
      fun j => ((continuous_apply j).tendsto l).comp hl
    refine ⟨fun j => ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds
        (hcoord j) (fun n => ((hu n).1 j).1),
      le_of_tendsto_of_tendsto' (hcoord j) tendsto_const_nhds
        (fun n => ((hu n).1 j).2)⟩, ?_, ?_⟩
    · have hsum : Tendsto (fun n => ∑ j, u n j) atTop (𝓝 (∑ j, l j)) :=
        tendsto_finsetSum _ fun j _ => hcoord j
      have hconst : Tendsto (fun n => ∑ j, u n j) atTop (𝓝 D) := by
        have heq : (fun n => ∑ j, u n j) = fun _ => D :=
          funext fun n => (hu n).2.1
        rw [heq]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hsum hconst
    · intro k
      exact le_of_tendsto_of_tendsto'
        (tendsto_finsetSum _ fun j _ =>
          tendsto_const_nhds.mul (hcoord j))
        tendsto_const_nhds
        (fun n => (hu n).2.2 k)
  have hcompact :
      IsCompact {x : J → ℝ |
        CostBasedComputeDispatch.FeasibleDispatch cap a X D x} :=
    (isCompact_univ_pi (s := fun j => Set.Icc (0 : ℝ) (cap j))
      fun j => isCompact_Icc).of_isClosed_subset
      hclosed (fun x hx j _ => hx.1 j)
  have hcont_joint : Continuous
      (fun pr : (J → ℝ) × (J → ℝ) =>
        -CostBasedComputeDispatch.dispatchCost pr.1 pr.2) :=
    (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_fst).mul
        ((continuous_apply j).comp continuous_snd)).neg
  have hcont_x : Continuous
      (fun x : J → ℝ => -CostBasedComputeDispatch.dispatchCost c x) :=
    (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j)).neg
  have hquasi : QuasiconcaveOn ℝ
      {x | CostBasedComputeDispatch.FeasibleDispatch cap a X D x}
      (fun x : J → ℝ => -CostBasedComputeDispatch.dispatchCost c x) := by
    intro r x hx y hy u v hu hv huv
    have hlin : CostBasedComputeDispatch.dispatchCost c (u • x + v • y)
        = u * CostBasedComputeDispatch.dispatchCost c x
          + v * CostBasedComputeDispatch.dispatchCost c y := by
      simp only [CostBasedComputeDispatch.dispatchCost, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    refine ⟨⟨fun j => ?_, ?_, fun k => ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · exact add_nonneg (mul_nonneg hu (hx.1.1 j).1)
          (mul_nonneg hv (hy.1.1 j).1)
      · have h1 := mul_le_mul_of_nonneg_left (hx.1.1 j).2 hu
        have h2 := mul_le_mul_of_nonneg_left (hy.1.1 j).2 hv
        have h3 : u * cap j + v * cap j = cap j := by
          rw [← add_mul, huv, one_mul]
        linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hx.1.2.1, hy.1.2.1, ← add_mul, huv, one_mul]
    · have hexpand : ∑ j, a j k * (u • x + v • y) j
          = u * (∑ j, a j k * x j) + v * (∑ j, a j k * y j) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hexpand]
      have h1 := mul_le_mul_of_nonneg_left (hx.1.2.2 k) hu
      have h2 := mul_le_mul_of_nonneg_left (hy.1.2.2 k) hv
      have h3 : u * X k + v * X k = X k := by
        rw [← add_mul, huv, one_mul]
      linarith
    · show r ≤ -CostBasedComputeDispatch.dispatchCost c (u • x + v • y)
      rw [hlin]
      have h1 := mul_le_mul_of_nonneg_left hx.2 hu
      have h2 := mul_le_mul_of_nonneg_left hy.2 hv
      have h3 : u * r + v * r = r := by
        rw [← add_mul, huv, one_mul]
      linarith
  refine ⟨MaximumTheorem.argmax_nonempty _ _ c hcompact hne hcont_x,
    MaximumTheorem.argmax_convex _ _ c hquasi, ?_, hcompact⟩
  exact MaximumTheorem.argmax_closedGraph _ hcont_joint _
    (hclosed.preimage continuous_snd)
    (fun _ y hy _ _ => ⟨fun _ => y, fun _ => hy, tendsto_const_nhds⟩)

#print axioms OperatorBestResponseCorrespondence.dispatchBR_properties

/-- **Dispatch identification.** Membership is feasibility plus
cost-minimality; merit order suffices; pairwise merit and a
threshold follow under box-and-total optimality; with binding
shared inputs the shadow-price identification holds only under
Stage 1160's named interface; above capacity the value is empty;
identical costs recover Stage 1137; distinct costs plus pairwise
merit pin the dispatch. -/
theorem dispatchBR_identification (c cap : J → ℝ) (a : J → ι → ℝ)
    (X : ι → ℝ) (D : ℝ) :
    (∀ x : J → ℝ, x ∈ dispatchBR c cap a X D ↔
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x ∧
      ∀ y : J → ℝ, CostBasedComputeDispatch.FeasibleDispatch cap a X D y →
        CostBasedComputeDispatch.dispatchCost c x
          ≤ CostBasedComputeDispatch.dispatchCost c y) ∧
    (∀ x lam, CostBasedComputeDispatch.MeritOrder c cap x lam →
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x →
      x ∈ dispatchBR c cap a X D) ∧
    (∀ x : J → ℝ, x ∈ dispatchBR c cap a X D →
      (∀ y : J → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ cap j) → ∑ j, y j = D →
        CostBasedComputeDispatch.dispatchCost c x
          ≤ CostBasedComputeDispatch.dispatchCost c y) →
      CostBasedComputeDispatch.PairwiseMerit c cap x ∧
      ∃ lam, CostBasedComputeDispatch.MeritOrder c cap x lam) ∧
    (TiedBottleneckRentAllocation.ShadowPriceExistence c cap a X D →
      ∀ x, x ∈ dispatchBR c cap a X D ↔
        CostBasedComputeDispatch.FeasibleDispatch cap a X D x ∧
        ∃ μ lam,
          TiedBottleneckRentAllocation.ShadowPrices c cap a X x μ lam) ∧
    (∑ j, cap j < D → dispatchBR c cap a X D = ∅) ∧
    (∀ c₀ : ℝ, (∀ j, c j = c₀) → ∀ x : J → ℝ,
      x ∈ dispatchBR c cap a X D ↔
        CostBasedComputeDispatch.FeasibleDispatch cap a X D x) ∧
    (∀ x y : J → ℝ, x ∈ dispatchBR c cap a X D → y ∈ dispatchBR c cap a X D →
      CostBasedComputeDispatch.PairwiseMerit c cap x →
      CostBasedComputeDispatch.PairwiseMerit c cap y →
      (∀ i j, i ≠ j → c i ≠ c j) → x = y) := by
  have hmem : ∀ x : J → ℝ, x ∈ dispatchBR c cap a X D ↔
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x ∧
      ∀ y : J → ℝ, CostBasedComputeDispatch.FeasibleDispatch cap a X D y →
        CostBasedComputeDispatch.dispatchCost c x
          ≤ CostBasedComputeDispatch.dispatchCost c y := by
    intro x
    constructor
    · intro hx
      exact ⟨hx.1, fun y hy => by
        have h := hx.2 y hy
        linarith⟩
    · rintro ⟨hfeas, hopt⟩
      exact ⟨hfeas, fun y hy => by
        have h := hopt y hy
        linarith⟩
  refine ⟨hmem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x lam hmerit hfeas
    refine (hmem x).mpr ⟨hfeas, fun y hy => ?_⟩
    exact CostBasedComputeDispatch.merit_order_optimal
      (c := c) (cap := cap) (D := D) hmerit hfeas.1 hfeas.2.1
      hy.1 hy.2.1
  · intro x hx hopt
    have hfeas := ((hmem x).mp hx).1
    exact ⟨CostBasedComputeDispatch.pairwise_merit_of_optimal
        (c := c) (cap := cap) (D := D) hfeas.1 hfeas.2.1 hopt,
      CostBasedComputeDispatch.merit_order_of_optimal
        (c := c) (cap := cap) (D := D) hfeas.1 hfeas.2.1 hopt⟩
  · intro hdual x
    rw [hmem x]
    constructor
    · rintro ⟨hfeas, hopt⟩
      exact ⟨hfeas, (TiedBottleneckRentAllocation.optimal_iff_shadow_prices
        (c := c) (cap := cap) (a := a) (X := X) (D := D)
        hdual hfeas).mp hopt⟩
    · rintro ⟨hfeas, hshadow⟩
      exact ⟨hfeas, (TiedBottleneckRentAllocation.optimal_iff_shadow_prices
        (c := c) (cap := cap) (a := a) (X := X) (D := D)
        hdual hfeas).mpr hshadow⟩
  · intro hcap
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact (CostBasedComputeDispatch.infeasible_above_capacity
      (cap := cap) (a := a) (X := X) (D := D)).1 hcap x
      ((hmem x).mp hx).1
  · intro c₀ hc x
    rw [hmem x]
    constructor
    · exact fun h => h.1
    · intro hfeas
      refine ⟨hfeas, fun y hy => ?_⟩
      exact (CostBasedComputeDispatch.identical_costs_recover_1137
        (c := c) (cap := cap) (D := D) hc hfeas.1 hfeas.2.1
        hy.1 hy.2.1).2.1.le
  · intro x y hx hy hpairx hpairy hdist
    have hfx := ((hmem x).mp hx).1
    have hfy := ((hmem y).mp hy).1
    exact CostBasedComputeDispatch.dispatch_unique_of_distinct_costs
      (c := c) (cap := cap) (D := D) hdist hfx.1 hfx.2.1
      hfy.1 hfy.2.1 hpairx hpairy

#print axioms OperatorBestResponseCorrespondence.dispatchBR_identification

/-- **Supply characterisation.** Bounded output is a supply best
response iff every operator below price runs at capacity and every
operator above price is shut down. At price equal to unit cost
the coordinate is free. Proved by single-coordinate deviation. -/
theorem supplyBR_characterisation (q : ι → ℝ) (a : J → ι → ℝ)
    (cap : J → ℝ) (p : ℝ) (x : J → ℝ) :
    x ∈ supplyBR q a cap p ↔
    (∀ j, 0 ≤ x j ∧ x j ≤ cap j) ∧
    ∀ j, (HeterogeneousComputeOperators.unitCostOp q a j < p →
            x j = cap j) ∧
          (p < HeterogeneousComputeOperators.unitCostOp q a j →
            x j = 0) := by
  constructor
  · intro hx
    refine ⟨hx.1, fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
    · have hcoord : ∀ v : ℝ, 0 ≤ v → v ≤ cap j →
          (p - HeterogeneousComputeOperators.unitCostOp q a j) * v
            ≤ (p - HeterogeneousComputeOperators.unitCostOp q a j) * x j := by
        intro v hv0 hv1
        have hb : ∀ i, 0 ≤ Function.update x j v i
            ∧ Function.update x j v i ≤ cap i := by
          intro i
          by_cases hi : i = j
          · subst hi
            simp only [Function.update_self]
            exact ⟨hv0, hv1⟩
          · rw [Function.update_of_ne hi]
            exact hx.1 i
        have hmax := hx.2 (Function.update x j v) hb
        have e1 := Finset.add_sum_erase Finset.univ
          (fun i => (p - HeterogeneousComputeOperators.unitCostOp q a i)
            * Function.update x j v i) (Finset.mem_univ j)
        have e2 := Finset.add_sum_erase Finset.univ
          (fun i => (p - HeterogeneousComputeOperators.unitCostOp q a i)
            * x i) (Finset.mem_univ j)
        have herase : ∑ i ∈ Finset.univ.erase j,
              (p - HeterogeneousComputeOperators.unitCostOp q a i)
                * Function.update x j v i
            = ∑ i ∈ Finset.univ.erase j,
              (p - HeterogeneousComputeOperators.unitCostOp q a i) * x i :=
          Finset.sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        simp only [Function.update_self] at e1
        linarith
      have hle := hcoord (cap j) (le_trans (hx.1 j).1 (hx.1 j).2) le_rfl
      have hpos : (0:ℝ) < p - HeterogeneousComputeOperators.unitCostOp q a j :=
        sub_pos.mpr hlt
      exact le_antisymm (hx.1 j).2 (le_of_mul_le_mul_left hle hpos)
    · have hcoord : ∀ v : ℝ, 0 ≤ v → v ≤ cap j →
          (p - HeterogeneousComputeOperators.unitCostOp q a j) * v
            ≤ (p - HeterogeneousComputeOperators.unitCostOp q a j) * x j := by
        intro v hv0 hv1
        have hb : ∀ i, 0 ≤ Function.update x j v i
            ∧ Function.update x j v i ≤ cap i := by
          intro i
          by_cases hi : i = j
          · subst hi
            simp only [Function.update_self]
            exact ⟨hv0, hv1⟩
          · rw [Function.update_of_ne hi]
            exact hx.1 i
        have hmax := hx.2 (Function.update x j v) hb
        have e1 := Finset.add_sum_erase Finset.univ
          (fun i => (p - HeterogeneousComputeOperators.unitCostOp q a i)
            * Function.update x j v i) (Finset.mem_univ j)
        have e2 := Finset.add_sum_erase Finset.univ
          (fun i => (p - HeterogeneousComputeOperators.unitCostOp q a i)
            * x i) (Finset.mem_univ j)
        have herase : ∑ i ∈ Finset.univ.erase j,
              (p - HeterogeneousComputeOperators.unitCostOp q a i)
                * Function.update x j v i
            = ∑ i ∈ Finset.univ.erase j,
              (p - HeterogeneousComputeOperators.unitCostOp q a i) * x i :=
          Finset.sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        simp only [Function.update_self] at e1
        linarith
      have hle := hcoord 0 le_rfl (le_trans (hx.1 j).1 (hx.1 j).2)
      rw [mul_zero] at hle
      by_contra hxj
      have hxpos : 0 < x j := lt_of_le_of_ne (hx.1 j).1 (Ne.symm hxj)
      have hprod : 0 < (HeterogeneousComputeOperators.unitCostOp q a j - p)
          * x j := mul_pos (sub_pos.mpr hgt) hxpos
      have heq : (p - HeterogeneousComputeOperators.unitCostOp q a j) * x j
          = -((HeterogeneousComputeOperators.unitCostOp q a j - p) * x j) := by
        ring
      linarith
  · rintro ⟨hb, hreg⟩
    refine ⟨hb, fun y hy => Finset.sum_le_sum fun j _ => ?_⟩
    rcases lt_trichotomy
        (HeterogeneousComputeOperators.unitCostOp q a j) p with h | h | h
    · rw [(hreg j).1 h]
      exact mul_le_mul_of_nonneg_left (hy j).2 (sub_nonneg.mpr h.le)
    · have h0 : p - HeterogeneousComputeOperators.unitCostOp q a j = 0 :=
        sub_eq_zero.mpr h.symm
      rw [h0]
      simp
    · rw [(hreg j).2 h, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (hy j).1

#print axioms OperatorBestResponseCorrespondence.supplyBR_characterisation

/-- **Supply best response: nonempty, convex-valued, closed graph
in price, full segment at a tie.** -/
theorem supplyBR_properties (q : ι → ℝ) (a : J → ι → ℝ)
    (cap : J → ℝ) (hcap : ∀ j, 0 ≤ cap j) :
    (∀ p, (supplyBR q a cap p).Nonempty) ∧
    (∀ p, Convex ℝ (supplyBR q a cap p)) ∧
    IsClosed {pr : ℝ × (J → ℝ) | pr.2 ∈ supplyBR q a cap pr.1} ∧
    (∀ (j₀ : J) (t : ℝ), 0 ≤ t → t ≤ cap j₀ →
      ∃ x ∈ supplyBR q a cap
          (HeterogeneousComputeOperators.unitCostOp q a j₀),
        x j₀ = t) := by
  have hpoint : ∀ p, (supplyBR q a cap p).Nonempty := by
    intro p
    refine ⟨fun j => if HeterogeneousComputeOperators.unitCostOp q a j < p
      then cap j else 0, ?_⟩
    refine (supplyBR_characterisation q a cap p _).mpr ⟨fun j => ?_,
      fun j => ⟨fun hlt => ite_eq_left hlt,
        fun hgt => ite_eq_right (not_lt.mpr hgt.le)⟩⟩
    by_cases hlt : HeterogeneousComputeOperators.unitCostOp q a j < p
    · rw [ite_eq_left hlt]
      exact ⟨hcap j, le_rfl⟩
    · rw [ite_eq_right hlt]
      exact ⟨le_rfl, hcap j⟩
  refine ⟨hpoint, ?_, ?_, ?_⟩
  · intro p x hx y hy u v hu hv huv
    have hxc := (supplyBR_characterisation q a cap p x).mp hx
    have hyc := (supplyBR_characterisation q a cap p y).mp hy
    refine (supplyBR_characterisation q a cap p _).mpr ⟨fun j => ?_,
      fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor
      · exact add_nonneg (mul_nonneg hu (hxc.1 j).1)
          (mul_nonneg hv (hyc.1 j).1)
      · have h1 := mul_le_mul_of_nonneg_left (hxc.1 j).2 hu
        have h2 := mul_le_mul_of_nonneg_left (hyc.1 j).2 hv
        have h3 : u * cap j + v * cap j = cap j := by
          rw [← add_mul, huv, one_mul]
        linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        (hxc.2 j).1 hlt, (hyc.2 j).1 hlt]
      rw [← add_mul, huv, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        (hxc.2 j).2 hgt, (hyc.2 j).2 hgt, mul_zero, add_zero]
  · apply IsSeqClosed.isClosed
    intro u l hu hl
    have hl1 : Tendsto (fun n => (u n).1) atTop (𝓝 l.1) :=
      (continuous_fst.tendsto l).comp hl
    have hl2 : ∀ j, Tendsto (fun n => (u n).2 j) atTop (𝓝 (l.2 j)) :=
      fun j => ((continuous_apply j).comp continuous_snd).tendsto l |>.comp hl
    refine ⟨fun j => ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds
        (hl2 j) (fun n => ((hu n).1 j).1),
      le_of_tendsto_of_tendsto' (hl2 j) tendsto_const_nhds
        (fun n => ((hu n).1 j).2)⟩, fun y hy => ?_⟩
    have hlim1 : Tendsto
        (fun n => ∑ j, ((u n).1
          - HeterogeneousComputeOperators.unitCostOp q a j) * y j)
        atTop (𝓝 (∑ j, (l.1
          - HeterogeneousComputeOperators.unitCostOp q a j) * y j)) :=
      tendsto_finsetSum _ fun j _ =>
        (hl1.sub tendsto_const_nhds).mul tendsto_const_nhds
    have hlim2 : Tendsto
        (fun n => ∑ j, ((u n).1
          - HeterogeneousComputeOperators.unitCostOp q a j) * (u n).2 j)
        atTop (𝓝 (∑ j, (l.1
          - HeterogeneousComputeOperators.unitCostOp q a j) * l.2 j)) :=
      tendsto_finsetSum _ fun j _ =>
        (hl1.sub tendsto_const_nhds).mul (hl2 j)
    exact le_of_tendsto_of_tendsto' hlim1 hlim2
      (fun n => (hu n).2 y hy)
  · intro j₀ t ht0 ht1
    refine ⟨Function.update
      (fun j => if HeterogeneousComputeOperators.unitCostOp q a j
          < HeterogeneousComputeOperators.unitCostOp q a j₀
        then cap j else 0) j₀ t, ?_, Function.update_self _ _ _⟩
    refine (supplyBR_characterisation q a cap _ _).mpr ⟨fun j => ?_,
      fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
    · by_cases hj : j = j₀
      · subst hj
        simp only [Function.update_self]
        exact ⟨ht0, ht1⟩
      · rw [Function.update_of_ne hj]
        by_cases hlt : HeterogeneousComputeOperators.unitCostOp q a j
            < HeterogeneousComputeOperators.unitCostOp q a j₀
        · rw [ite_eq_left hlt]
          exact ⟨hcap j, le_rfl⟩
        · rw [ite_eq_right hlt]
          exact ⟨le_rfl, hcap j⟩
    · have hj : j ≠ j₀ := fun h => by
        subst h
        exact lt_irrefl _ hlt
      rw [Function.update_of_ne hj, ite_eq_left hlt]
    · have hj : j ≠ j₀ := fun h => by
        subst h
        exact lt_irrefl _ hgt
      rw [Function.update_of_ne hj, ite_eq_right (not_lt.mpr hgt.le)]

#print axioms OperatorBestResponseCorrespondence.supplyBR_properties

/-- **Firm demand: singleton, continuous on the truncated price
domain, membership is profit maximality, expenditure is the
compute share.** Continuity of `Cstar` in price is proved here:
constant-over-price to a real power at positive base. -/
theorem firmDemandBR_singleton_continuous (A α γ K L rent wage pmin pmax : ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hpmin : 0 < pmin) :
    (∀ p ∈ Set.Icc pmin pmax,
      firmDemandBR A α γ K L p
        = {FirmOptimalComputeDemand.Cstar A α γ K L p}) ∧
    ContinuousOn (fun p => FirmOptimalComputeDemand.Cstar A α γ K L p)
      (Set.Icc pmin pmax) ∧
    (∀ p, 0 < p → ∀ C, 0 ≤ C →
      (C ∈ firmDemandBR A α γ K L p ↔
        ∀ D, 0 ≤ D → FirmOptimalComputeDemand.profit A α γ K L p rent wage D
          ≤ FirmOptimalComputeDemand.profit A α γ K L p rent wage C)) ∧
    (∀ p, 0 < p → ∀ C, 0 < C →
      (C ∈ firmDemandBR A α γ K L p ↔
        γ * ComputeAugmentedProduction.Y A α γ K L C / C = p)) ∧
    (∀ p, 0 < p →
      p * FirmOptimalComputeDemand.Cstar A α γ K L p
        = γ * ComputeAugmentedProduction.Y A α γ K L
            (FirmOptimalComputeDemand.Cstar A α γ K L p)) := by
  have hbase : 0 < FirmOptimalComputeDemand.base A α γ K L :=
    FirmOptimalComputeDemand.base_pos A α γ K L hA hK hL
  have hmem : ∀ p, 0 < p → ∀ C, 0 ≤ C →
      (C ∈ firmDemandBR A α γ K L p ↔
        ∀ D, 0 ≤ D → FirmOptimalComputeDemand.profit A α γ K L p rent wage D
          ≤ FirmOptimalComputeDemand.profit A α γ K L p rent wage C) := by
    intro p hp C hC
    obtain ⟨hmax, hstrict⟩ := FirmOptimalComputeDemand.profit_max
      A α γ K L p rent wage hA hK hL hγ hγ1 hp
    constructor
    · intro h D hD
      have hCeq : C = FirmOptimalComputeDemand.Cstar A α γ K L p :=
        Set.mem_singleton_iff.mp h
      rw [hCeq]
      exact hmax D hD
    · intro hmaxC
      apply Set.mem_singleton_iff.mpr
      by_contra hne
      have hlt := hstrict C hC hne
      have hle := hmaxC (FirmOptimalComputeDemand.Cstar A α γ K L p)
        (FirmOptimalComputeDemand.cstar_pos A α γ K L p
          hA hK hL hγ hp).le
      linarith
  refine ⟨fun p _ => rfl, ?_, hmem, ?_,
    fun p hp => FirmOptimalComputeDemand.demand_derived
      A α γ K L p hA hK hL hγ hγ1 hp⟩
  · show ContinuousOn
      (fun p => (γ * FirmOptimalComputeDemand.base A α γ K L / p)
        ^ (1 / (1 - γ))) (Set.Icc pmin pmax)
    refine ContinuousOn.rpow_const
      (continuousOn_const.div continuousOn_id
        (fun p hp => ne_of_gt (lt_of_lt_of_le hpmin hp.1)))
      (fun p hp => Or.inl ?_)
    exact div_ne_zero (mul_ne_zero hγ.ne' hbase.ne')
      (ne_of_gt (lt_of_lt_of_le hpmin hp.1))
  · intro p hp C hC
    rw [hmem p hp C hC.le]
    exact FirmOptimalComputeDemand.optimal_iff_marginal
      A α γ K L p rent wage C hA hK hL hγ hγ1 hp hC

#print axioms OperatorBestResponseCorrespondence.firmDemandBR_singleton_continuous

/-- **Composition with Stage 1238: firm demand on the feasible
price box.** At one shared truncation `tr` with non-negative stock
caps and a positive price floor, Stage 1238
`feasible_nonempty_compact_convex` (applied at the concrete valid
witness parameters, so its validity hypothesis is discharged, not
supplied) gives the nonempty, compact, convex stock/share/price
projection whose price coordinate is `PriceBox tr`. On that same
price box, `firmDemandBR_singleton_continuous` gives the singleton
firm demand, the expenditure identity at every boxed price (the
box membership is what supplies price positivity), and continuity
of `Cstar` on `PriceBox tr` itself. The hypotheses are satisfiable,
for example at `tr = ⟨8, 4, 1 / 2, 2⟩` with `A = K = L = 1` and
`γ = 1 / 4`. Whether the box binds at a solution is not claimed. -/
theorem firmDemandBR_on_priceBox
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (A α γ K L rent wage : ℝ) (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hKmax : 0 ≤ tr.Kmax)
    (hKcmax : 0 ≤ tr.Kcmax) (hpmin : 0 < tr.pmin)
    (hp : tr.pmin ≤ tr.pmax) :
    (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
        ×ˢ ComputeFeasibleStateInvariant.shareSet (Fin 1)
        ×ˢ ComputeFeasibleStateInvariant.PriceBox tr).Nonempty ∧
    IsCompact (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
        ×ˢ ComputeFeasibleStateInvariant.shareSet (Fin 1)
        ×ˢ ComputeFeasibleStateInvariant.PriceBox tr) ∧
    Convex ℝ (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
        ×ˢ ComputeFeasibleStateInvariant.shareSet (Fin 1)
        ×ˢ ComputeFeasibleStateInvariant.PriceBox tr) ∧
    (∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
      firmDemandBR A α γ K L p
          = {FirmOptimalComputeDemand.Cstar A α γ K L p} ∧
        p * FirmOptimalComputeDemand.Cstar A α γ K L p
          = γ * ComputeAugmentedProduction.Y A α γ K L
              (FirmOptimalComputeDemand.Cstar A α γ K L p)) ∧
    ContinuousOn (fun p => FirmOptimalComputeDemand.Cstar A α γ K L p)
      (ComputeFeasibleStateInvariant.PriceBox tr) := by
  have hfeas :=
    ComputeFeasibleStateInvariant.feasible_nonempty_compact_convex
      (P := Unit) DynamicComputeEquilibriumState.witnessParamsFin1
      DynamicComputeEquilibriumState.witnessParamsFin1_valid tr
      hKmax hKcmax hpmin hp
  have hfirm := firmDemandBR_singleton_continuous A α γ K L rent wage
    tr.pmin tr.pmax hA hK hL hγ hγ1 hpmin
  refine ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, fun p hpbox => ⟨?_, ?_⟩,
    hfirm.2.1⟩
  · have hp' : p ∈ Set.Icc tr.pmin tr.pmax := hpbox
    exact hfirm.1 p hp'
  · have hp' : p ∈ Set.Icc tr.pmin tr.pmax := hpbox
    exact hfirm.2.2.2.2 p (lt_of_lt_of_le hpmin hp'.1)

#print axioms OperatorBestResponseCorrespondence.firmDemandBR_on_priceBox

/-- **Strategic identification.** Nash equilibrium is the markup
membership conditions; capacity best response is the
corner-or-marginal-revenue dichotomy; the zero profile pays
exactly zero at the `investPayoff` singularity; the symmetric
strategic equilibrium exists. Asymmetric existence is not
claimed. -/
theorem strategic_identification (c cap : J → ℝ) (A B M w u : ℝ)
    (hB : 0 < B) (hM : 0 < M) (hw : 0 < w + u) :
    (∀ x : J → ℝ, StrategicComputeCompetition.NashEq c cap A B x ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ cap j) ∧
      ∀ j, (0 < x j → x j < cap j →
              A - B * ∑ i, x i - c j = B * x j) ∧
            (x j = 0 → 0 < cap j → A - B * ∑ i, x i - c j ≤ 0) ∧
            (x j = cap j → 0 < cap j →
              B * cap j ≤ A - B * ∑ i, x i - c j)) ∧
    (∀ K : J → ℝ, (∀ i, 0 ≤ K i) → ∀ j,
      (∀ y, 0 ≤ y →
        OperatorCapacityInvestment.investPayoff M w u
            (Function.update K j y) j
          ≤ OperatorCapacityInvestment.investPayoff M w u K j) ↔
      (K j = 0 ∧ M ≤ (w + u) * ∑ i, K i) ∨
      (0 < K j ∧ M * ∑ i ∈ Finset.univ.erase j, K i
        = (w + u) * (∑ i, K i) ^ 2)) ∧
    (∀ (K : J → ℝ) j, (∀ i, K i = 0) →
      OperatorCapacityInvestment.investPayoff M w u K j = 0) ∧
    ([Nonempty J] → ∀ c₀ : ℝ, c₀ < A → (∀ j, c j = c₀) →
      (∀ j, (A - c₀) / (B * ((Fintype.card J : ℝ) + 1)) ≤ cap j) →
      StrategicComputeCompetition.NashEq c cap A B
        (fun _ => (A - c₀) / (B * ((Fintype.card J : ℝ) + 1)))) := by
  refine ⟨fun x => StrategicComputeCompetition.markup_equation
      (c := c) (cap := cap) (A := A) (B := B) hB,
    fun K hK j => OperatorCapacityInvestment.best_response_iff
      (M := M) (c := w) (u := u) hM hw hK j, ?_, ?_⟩
  · intro K j hK
    have hsum : ∑ i, K i = 0 := Finset.sum_eq_zero fun i _ => hK i
    unfold OperatorCapacityInvestment.investPayoff
    rw [hK j, hsum]
    simp
  · intro hinst c₀ hcA hc hcap
    have := hinst
    exact (StrategicComputeCompetition.symmetric_equilibrium
      (c := c) (cap := cap) (A := A) (B := B) hB hcA hc hcap).1

#print axioms OperatorBestResponseCorrespondence.strategic_identification

/-- **NEGATIVE: supply is not a function.** At a tie the supply
value contains two distinct points and every selection is
discontinuous at the tie, so no continuous-selection route exists
for the operator side. Dispatch ties likewise contain two
distinct best responses, and identical unit costs make every
split of a fixed total equally profitable. -/
theorem supply_not_function (q : ι → ℝ) (a : J → ι → ℝ)
    (cap : J → ℝ) (hcap : ∀ j, 0 ≤ cap j) :
    (∀ j₀, 0 < cap j₀ →
      ∃ x y : J → ℝ, x ∈ supplyBR q a cap
          (HeterogeneousComputeOperators.unitCostOp q a j₀) ∧
        y ∈ supplyBR q a cap
          (HeterogeneousComputeOperators.unitCostOp q a j₀) ∧ x ≠ y) ∧
    (∀ j₀, 0 < cap j₀ → ∀ s : ℝ → (J → ℝ),
      (∀ p, s p ∈ supplyBR q a cap p) → ¬ Continuous s) ∧
    (∀ (c : J → ℝ) (X : ι → ℝ) (D : ℝ) (x : J → ℝ) (i j : J)
        (ε lam : ℝ), i ≠ j → c i = c j → a i = a j →
      CostBasedComputeDispatch.FeasibleDispatch cap a X D x →
      CostBasedComputeDispatch.MeritOrder c cap x lam →
      x i + ε ≤ cap i → ε ≤ x j → 0 < ε →
      ∃ x', x' ≠ x ∧ x' ∈ dispatchBR c cap a X D
        ∧ x ∈ dispatchBR c cap a X D) ∧
    (∀ (c₀ p : ℝ) (Q Q' : J → ℝ),
      (∀ j, HeterogeneousComputeOperators.unitCostOp q a j = c₀) →
      ∑ j, Q j = ∑ j, Q' j →
      ∑ j, (p - HeterogeneousComputeOperators.unitCostOp q a j) * Q j
        = ∑ j, (p - HeterogeneousComputeOperators.unitCostOp q a j) * Q' j) := by
  have hseg := (supplyBR_properties q a cap hcap).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j₀ hj₀
    obtain ⟨x, hx, hxj⟩ := hseg j₀ 0 le_rfl hj₀.le
    obtain ⟨y, hy, hyj⟩ := hseg j₀ (cap j₀) hj₀.le le_rfl
    refine ⟨x, y, hx, hy, fun h => ?_⟩
    rw [h] at hxj
    linarith
  · intro j₀ hj₀ s hs hscont
    have hright : ∀ p, HeterogeneousComputeOperators.unitCostOp q a j₀ < p →
        s p j₀ = cap j₀ :=
      fun p hp => ((supplyBR_characterisation q a cap p (s p)).mp
        (hs p)).2 j₀ |>.1 hp
    have hleft : ∀ p, p < HeterogeneousComputeOperators.unitCostOp q a j₀ →
        s p j₀ = 0 :=
      fun p hp => ((supplyBR_characterisation q a cap p (s p)).mp
        (hs p)).2 j₀ |>.2 hp
    have hcont : Continuous (fun p => s p j₀) :=
      (continuous_apply j₀).comp hscont
    have hlim : Tendsto (fun p => s p j₀)
        (𝓝 (HeterogeneousComputeOperators.unitCostOp q a j₀))
        (𝓝 (s (HeterogeneousComputeOperators.unitCostOp q a j₀) j₀)) :=
      hcont.continuousAt
    have hrightLim : Tendsto (fun p => s p j₀)
        (𝓝[>] (HeterogeneousComputeOperators.unitCostOp q a j₀))
        (𝓝 (cap j₀)) :=
      Filter.Tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact (hright p (Set.mem_Ioi.mp hp)).symm) tendsto_const_nhds
    have hleftLim : Tendsto (fun p => s p j₀)
        (𝓝[<] (HeterogeneousComputeOperators.unitCostOp q a j₀))
        (𝓝 0) :=
      Filter.Tendsto.congr' (by
        filter_upwards [self_mem_nhdsWithin] with p hp
        exact (hleft p (Set.mem_Iio.mp hp)).symm) tendsto_const_nhds
    have hfc : s (HeterogeneousComputeOperators.unitCostOp q a j₀) j₀
        = cap j₀ :=
      tendsto_nhds_unique (hlim.mono_left nhdsWithin_le_nhds) hrightLim
    have hfc0 : s (HeterogeneousComputeOperators.unitCostOp q a j₀) j₀
        = 0 :=
      tendsto_nhds_unique (hlim.mono_left nhdsWithin_le_nhds) hleftLim
    linarith
  · intro c X D x i j ε lam hij hcost ha hfeas hmerit hi hj hε
    obtain ⟨hne, hfeas', -, hopt'⟩ :=
      CostBasedComputeDispatch.ties_not_pinned
        (c := c) (cap := cap) (a := a) (X := X) (D := D)
        hij hcost ha hfeas hmerit hi hj hε
    refine ⟨Function.update (Function.update x i (x i + ε)) j (x j - ε),
      hne, ⟨hfeas', fun y hy => ?_⟩, ⟨hfeas, fun y hy => ?_⟩⟩
    · have h := hopt' y hy.1 hy.2.1
      linarith
    · have h := CostBasedComputeDispatch.merit_order_optimal
        (c := c) (cap := cap) (D := D) hmerit hfeas.1 hfeas.2.1
        hy.1 hy.2.1
      linarith
  · intro c₀ p Q Q' hc htot
    have hexpand : ∀ R : J → ℝ,
        ∑ j, (p - HeterogeneousComputeOperators.unitCostOp q a j) * R j
          = p * (∑ j, R j)
            - ∑ j, HeterogeneousComputeOperators.unitCostOp q a j * R j := by
      intro R
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hexpand Q, hexpand Q', htot,
      (HeterogeneousComputeOperators.equal_cost_split_free
        (q := q) (a := a) hc htot).2]

#print axioms OperatorBestResponseCorrespondence.supply_not_function

/-- **NEGATIVE: no zero-price extension of firm demand.** Demand
tends to infinity at zero price from above, is unbounded on every
neighbourhood of zero, and has no finite limit there; the price
floor in any truncation is load-bearing. -/
theorem demand_no_zero_price_extension (A α γ K L : ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1) :
    Tendsto (fun p => FirmOptimalComputeDemand.Cstar A α γ K L p)
        (𝓝[>] 0) atTop ∧
    (∀ M : ℝ, ∃ p, 0 < p
      ∧ M < FirmOptimalComputeDemand.Cstar A α γ K L p) ∧
    ¬ ∃ Llim : ℝ,
      Tendsto (fun p => FirmOptimalComputeDemand.Cstar A α γ K L p)
        (𝓝[>] 0) (𝓝 Llim) := by
  have h := FirmOptimalComputeDemand.demand_unbounded_low_price
    A α γ K L hA hK hL hγ hγ1
  refine ⟨h, fun M => ?_, ?_⟩
  · obtain ⟨p, hpM, hp0⟩ :=
      ((h.eventually (eventually_gt_atTop M)).and
        self_mem_nhdsWithin).exists
    exact ⟨p, Set.mem_Ioi.mp hp0, hpM⟩
  · rintro ⟨Llim, hLlim⟩
    obtain ⟨p, hpgt, hplt⟩ :=
      ((h.eventually (eventually_gt_atTop (Llim + 1))).and
        (hLlim.eventually (eventually_lt_nhds (lt_add_one Llim)))).exists
    linarith

#print axioms OperatorBestResponseCorrespondence.demand_no_zero_price_extension

end OperatorBestResponseCorrespondence
