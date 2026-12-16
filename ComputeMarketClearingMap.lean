/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OperatorBestResponseCorrespondence
import HouseholdBestResponseCorrespondence
import ComputeFeasibleStateInvariant
import JointGoodsLabourComputeClearing
import DynamicOperatorMarketClearing
import ComputeInvestmentFundingClearing
import MultiProjectComputePortfolioGE
import ComputeSecondaryOwnershipMarket
import StationaryPartialDepreciationComputeGE
import ProductiveComputeEquilibrium

/-!
# Compute market-clearing map (Stage 1242)

Wave 10 assembles an existence argument, and this stage assembles
the object Stage 1244 must solve: the excess-demand correspondence
built from the Stage 1239 operator/firm best responses and the
Stage 1240 household best responses, on Stage 1238's truncated
price domain, at a Stage 1237 state. It is a correspondence, not a
function, because dispatch/supply ties and equal-returns portfolio
splits are real (`clearing_map_not_function`); any function-valued
excess demand is a selection, and selections are discontinuous at
exactly those points.

The map has four components, fixed against Stage 1174
`JointClearing`'s fields rather than by analogy: goods excess
(household goods demand plus supplied goods investment plus
compute's resource cost, less gross output — Stage 1171's
`ResourceFeasible` exhaustion rearranged), household-versus-firm
compute excess, firm-versus-operator-supply compute excess, and
funding excess (goods investment plus the compute allocation of
portfolio funds, less saving plus retained cash — Stage 1173's
`Funding` identity rearranged). Labour and capital factor prices
enter through Stage 1167 `wageC`/`rentC` at identification, not as
free variables. Expenditure, labour, returns, funds, saving,
retained cash, operator capacities/costs/requirements/inputs and
goods investment are supplied in `ClearingContext`, named per
component; their endogeneity is Stage 1244's content, not smuggled
in here. The constitution and access regime in the state are fixed
(Stage 1241): no Kakutani/GND argument is run across a governance
margin, and no `SetValuedGND`-duplicating module is imported — the
engine enters at Stage 1244, one lineage, chosen there.

**Results.**
* `excessDemand_nonempty_convex_closed`: on `PriceBox` with
  positive floor, interior taste, positive expenditure, non-negative
  capacities and funds, values are nonempty and convex, with
  sequential closed graph in price at fixed state and context.
  Household and firm components are singletons (Stages 1240/1239),
  so convexity is inherited from the supply and portfolio values
  under the affine component map; closed graph extracts convergent
  operator/portfolio subsequences from their compact boxes and uses
  the Stage 1239 supply closed graph and Stage 1240 portfolio
  closed graph. Every hypothesis traces to a Stage 1239/1240
  boundary failure (empty best response at full taste, demand
  blow-up at price zero); none is decorative. Closed graph in the
  state is not claimed: Stage 1238 gives the budget/book/
  constitution components no topology, and state variation enters
  here only through the supplied context.
* `clearing_identification`: `ClearingSelection` (zero in the map
  at a boxed price) holds exactly when there is a tuple of best
  responses satisfying Stage 1174 `JointClearing` at the state
  stocks, Stage 1155 `ClearsAt` dispatch form, and Stage 1173
  `Funding` — field by field, both directions. The dispatch leg
  needs the named attainable-dispatch interface (shared-input
  feasibility and merit order for supply best responses): supply
  profit-maximality alone does not imply either, and the interface
  is a hypothesis, not a derivation. In the reverse direction the
  supply best response is recovered from `ClearsAt` under the
  cost identification `cost j = unitCostOp … j`.
* `clearing_spending_share`: at a clearing selection, household
  compute spending `θ * expenditure` equals compute's Euler share
  `γ * Y` at firm-optimal quantity — Stage 1174
  `existence_conditional`'s hypothesis `hMh` is the compute
  component of zero in the map, derived here rather than assumed.
* `funding_component`: the funding component vanishes exactly at
  Stage 1173 `Funding`, in Stage 1209 residual-claimant
  `FundingClearing` form; aggregated over Stage 1216 projects the
  identity is Stage 1216's aggregate form; secondary trades
  contribute zero to every component (Stage 1213 transported) —
  the map cannot be cleared by churn.
* `clearing_map_regressions`: in the log/singleton regime with
  unequal portfolio returns and no operator cost inside the price
  box, the map collapses to an explicit continuous function on the
  box (the function-valued GND route is this special case, with
  its hypotheses checked); Stage 1184 stationary aggregates and a
  Stage 1176 one-date equilibrium assemble into a clearing
  selection under named matching hypotheses.
* `clearing_map_not_function` (NEGATIVE): at equal portfolio
  returns, and at an operator cost tie, the map contains two
  distinct points at the same state and price.
* `boundary_price_not_clearing` (NEGATIVE): a zero at a boundary
  price different from unit cost is not Stage 1174 joint clearing
  (slack price is pinned to unit cost); below every operator cost
  supply is zero and compute excess is strictly positive, so no
  clearing selection exists there; above every operator cost
  clearing forces firm demand equal to total capacity — boundary
  "clearing" is a named slack/capacity regime, and Stage 1244 must
  say which regime its solution is in.

**Built on.** Stage 1239 (`supplyBR`, `firmDemandBR`,
`supplyBR_properties`, `supplyBR_characterisation`,
`firmDemandBR_singleton_continuous`); Stage 1240
(`householdDemandBR`, `portfolioBR`,
`householdDemandBR_singleton_continuous`, `portfolioBR_interval`);
Stage 1238 (`Truncation`, `PriceBox`); Stage 1237
(`ComputeEquilibriumParams`, `DynamicState`); Stage 1174
(`JointClearing`, `price_unique_slack`, `existence_conditional`
form); Stage 1155 (`ClearsAt`); Stage 1173 (`Funding`); Stage
1209 (`FundingClearing`); Stage 1216 (`MultiProjectGE`, `Clears`
qualified, `aggregate_funding_identity`); Stage 1213
(`secondary_creates_no_funding`); Stage 1184
(`stationary_aggregates`); Stage 1176 (`ProductiveComputeEq`);
Stage 1167 (`Y`, `wageC`, `rentC`); Stage 1171
(`ResourceFeasible`, `resourceCostOf`); Stage 1169 (`Cstar`,
`cstar_pos`, `demand_derived`); Stage 1154 (`FeasibleDispatch`,
`MeritOrder`); Stage 1153 (`unitCostOp`).

**Status: PARTIAL.** Fixed rule and supplied context; the
attainable-dispatch interface and shadow prices (Stage 1160,
inherited from Stage 1239) are named hypotheses, not proved;
closed graph in the state is not claimed; existence is Stage
1244. Draft, not yet compiled; CI is the first compiler. Manifest,
lakefile and axiom-log entries follow CI confirmation.

**Not claimed.** Any existence, uniqueness, identification or
viability theorem (Stages 1244–1246); Walras' law (Stage 1243);
continuity of any selection at ties; clearing at price zero or
full taste; any number about a real economy.
-/

noncomputable section

namespace ComputeMarketClearingMap

open Finset Filter Topology

variable {I κ J P ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Fintype ι]

/-- The supplied per-date clearing context: operator capacities,
unit costs, input requirements, input prices and shared input
supplies (Stages 1153–1155), aggregate labour, household
expenditure, supplied goods investment, portfolio returns and
funds (Stage 1240), and saving plus retained cash (Stage 1173).
Every field is supplied and named; deriving them from the state is
Stage 1244's content. Each field carries its own type on its own
line. -/
structure ClearingContext (J ι : Type*) where
  cap : J → ℝ
  cost : J → ℝ
  req : J → ι → ℝ
  inputPrice : ι → ℝ
  inputs : ι → ℝ
  labour : ℝ
  expenditure : ℝ
  invGoods : ℝ
  Rg : ℝ
  Rc : ℝ
  funds : ℝ
  savings : ℝ
  retained : ℝ

/-- The excess-demand correspondence at parameters, context, state
and compute price: best-response selections (household bundle,
firm compute quantity, operator supply, portfolio split) mapped to
(goods excess, household-versus-firm compute excess,
firm-versus-supply compute excess, funding excess). The goods
component is Stage 1171 resource exhaustion rearranged; the
funding component is Stage 1173's identity rearranged, with the
compute allocation `funds - alloc` as compute investment cash. -/
def excessDemand
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (ctx : ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (p : ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {z | ∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc : ℝ),
    gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
      par.θ p ctx.expenditure ∧
    C ∈ OperatorBestResponseCorrespondence.firmDemandBR
      par.A par.α par.γ s.K ctx.labour p ∧
    x ∈ OperatorBestResponseCorrespondence.supplyBR
      ctx.inputPrice ctx.req ctx.cap p ∧
    alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
      ctx.Rg ctx.Rc ctx.funds ∧
    z = (gc.1 + ctx.invGoods
          + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C
          - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
              ctx.labour C,
        gc.2 - C,
        C - ∑ j, x j,
        ctx.invGoods + (ctx.funds - alloc)
          - (ctx.savings + ctx.retained))}

#print axioms ComputeMarketClearingMap.excessDemand

/-- A clearing selection: price in the truncated box and zero in
the excess-demand correspondence. The truncation is part of the
predicate, so a boundary zero is visible as such
(`boundary_price_not_clearing`). -/
def ClearingSelection
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (p : ℝ) :
    Prop :=
  p ∈ ComputeFeasibleStateInvariant.PriceBox tr ∧
    (0, 0, 0, 0) ∈ excessDemand par ctx s p

#print axioms ComputeMarketClearingMap.ClearingSelection

omit [DecidableEq I] in
/-- **Nonempty, convex-valued, sequential closed graph in price.**
On the price box with positive floor, interior taste and positive
expenditure, the household and firm components are the Stage
1240/1239 singletons; convexity is inherited from the supply and
portfolio values; closed graph extracts convergent subsequences
from the compact operator and portfolio boxes. Fixed state and
context: no topology on budget/book/constitution is claimed. -/
theorem excessDemand_nonempty_convex_closed
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (hA : 0 < par.A) (_hα : 0 < par.α) (hγ : 0 < par.γ) (hγ1 : par.γ < 1)
    (hK : 0 < s.K) (hL : 0 < ctx.labour)
    (hθ0 : 0 < par.θ) (hθ1 : par.θ < 1) (hpmin : 0 < tr.pmin)
    (he : 0 < ctx.expenditure) (hcap : ∀ j, 0 ≤ ctx.cap j)
    (hF : 0 ≤ ctx.funds) :
    (∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
      (excessDemand par ctx s p).Nonempty) ∧
    (∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
      Convex ℝ (excessDemand par ctx s p)) ∧
    (∀ (u : ℕ → ℝ) (p : ℝ) (z : ℕ → ℝ × ℝ × ℝ × ℝ)
        (z0 : ℝ × ℝ × ℝ × ℝ),
      (∀ n, u n ∈ ComputeFeasibleStateInvariant.PriceBox tr) →
      p ∈ ComputeFeasibleStateInvariant.PriceBox tr →
      (∀ n, z n ∈ excessDemand par ctx s (u n)) →
      Tendsto u atTop (𝓝 p) → Tendsto z atTop (𝓝 z0) →
      z0 ∈ excessDemand par ctx s p) := by
  have hhouse := HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0}
    (θ := par.θ) (pmin := tr.pmin) (pmax := tr.pmax) hθ0 hθ1 hpmin
  have hsupply := OperatorBestResponseCorrespondence.supplyBR_properties
    ctx.inputPrice ctx.req ctx.cap hcap
  have hport := HouseholdBestResponseCorrespondence.portfolioBR_interval
    (Rg := ctx.Rg) (Rc := ctx.Rc) (F := ctx.funds) hF
  have hfirm := OperatorBestResponseCorrespondence.firmDemandBR_singleton_continuous
    par.A par.α par.γ s.K ctx.labour 0 0 tr.pmin tr.pmax
    hA hK hL hγ hγ1 hpmin
  have hgc : ∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
      (HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure,
        HouseholdComputeDemand.computeDemand par.θ p ctx.expenditure) ∈
        HouseholdBestResponseCorrespondence.householdDemandBR
          par.θ p ctx.expenditure := by
    intro p hp
    rw [(hhouse.1 p ctx.expenditure hp he).1]
    exact Set.mem_singleton _
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hsupply.1 p
    obtain ⟨alloc, halloc⟩ := hport.2.2.2.1
    exact ⟨_, (HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure,
        HouseholdComputeDemand.computeDemand par.θ p ctx.expenditure),
      FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K ctx.labour p,
      x, alloc, hgc p hp, Set.mem_singleton _, hx, halloc, rfl⟩
  · intro z1 hz1 z2 hz2 a b ha hb hab
    obtain ⟨gc1, C1, x1, al1, hgc1, hC1, hx1, ha1, hz1'⟩ := hz1
    obtain ⟨gc2, C2, x2, al2, hgc2, hC2, hx2, ha2, hz2'⟩ := hz2
    have hgcEq : gc1 = gc2 := by
      rw [(hhouse.1 p ctx.expenditure hp he).1] at hgc1 hgc2
      rw [Set.mem_singleton_iff] at hgc1 hgc2
      rw [hgc1, hgc2]
    have hCEq : C1 = C2 := by
      rw [OperatorBestResponseCorrespondence.firmDemandBR,
        Set.mem_singleton_iff] at hC1 hC2
      rw [hC1, hC2]
    subst hgcEq
    subst hCEq
    refine ⟨gc1, C1, a • x1 + b • x2, a • al1 + b • al2, hgc1, hC1,
      hsupply.2.1 p hx1 hx2 ha hb hab,
      hport.2.2.2.2.1 ha1 ha2 ha hb hab, ?_⟩
    rw [hz1', hz2']
    have hsum : ∑ j, (a • x1 + b • x2) j
        = a * ∑ j, x1 j + b * ∑ j, x2 j := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
    have h1 : a * (gc1.1 + ctx.invGoods
          + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C1
          - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
              ctx.labour C1)
        + b * (gc1.1 + ctx.invGoods
          + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C1
          - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
              ctx.labour C1)
        = gc1.1 + ctx.invGoods
          + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C1
          - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
              ctx.labour C1 := by
      linear_combination
        (gc1.1 + ctx.invGoods
          + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C1
          - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
              ctx.labour C1) * hab
    have h2 : a * (gc1.2 - C1) + b * (gc1.2 - C1) = gc1.2 - C1 := by
      linear_combination (gc1.2 - C1) * hab
    have h3 : a * (C1 - ∑ j, x1 j) + b * (C1 - ∑ j, x2 j)
        = C1 - ∑ j, (a • x1 + b • x2) j := by
      rw [hsum]
      linear_combination C1 * hab
    have h4 : a * (ctx.invGoods + (ctx.funds - al1)
          - (ctx.savings + ctx.retained))
        + b * (ctx.invGoods + (ctx.funds - al2)
          - (ctx.savings + ctx.retained))
        = ctx.invGoods + (ctx.funds - (a • al1 + b • al2))
          - (ctx.savings + ctx.retained) := by
      simp only [smul_eq_mul]
      linear_combination
        (ctx.invGoods + ctx.funds - (ctx.savings + ctx.retained)) * hab
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · intro u p z z0 hu hp hz hulim hzlim
    have hex : ∀ n, ∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc : ℝ),
        gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
          par.θ (u n) ctx.expenditure ∧
        C ∈ OperatorBestResponseCorrespondence.firmDemandBR
          par.A par.α par.γ s.K ctx.labour (u n) ∧
        x ∈ OperatorBestResponseCorrespondence.supplyBR
          ctx.inputPrice ctx.req ctx.cap (u n) ∧
        alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
          ctx.Rg ctx.Rc ctx.funds ∧
        z n = (gc.1 + ctx.invGoods
              + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C
              - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                  ctx.labour C,
            gc.2 - C,
            C - ∑ j, x j,
            ctx.invGoods + (ctx.funds - alloc)
              - (ctx.savings + ctx.retained)) := fun n => hz n
    choose gc C x alloc hsel using hex
    have hgc := fun n => (hsel n).1
    have hC := fun n => (hsel n).2.1
    have hx := fun n => (hsel n).2.2.1
    have halloc := fun n => (hsel n).2.2.2.1
    have hz' := fun n => (hsel n).2.2.2.2
    have hgcEq : ∀ n, gc n =
        (HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure,
          HouseholdComputeDemand.computeDemand par.θ (u n)
            ctx.expenditure) := by
      intro n
      have h := hgc n
      rw [(hhouse.1 (u n) ctx.expenditure (hu n) he).1] at h
      exact Set.mem_singleton_iff.mp h
    have hCEq : ∀ n, C n =
        FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K ctx.labour
          (u n) := by
      intro n
      have h := hC n
      rw [OperatorBestResponseCorrespondence.firmDemandBR,
        Set.mem_singleton_iff] at h
      exact h
    have hxbox : ∀ n, x n ∈ Set.pi Set.univ
        (fun j => Set.Icc 0 (ctx.cap j)) := by
      intro n
      rw [Set.mem_pi]
      intro j _
      exact ((OperatorBestResponseCorrespondence.supplyBR_characterisation
        ctx.inputPrice ctx.req ctx.cap (u n) (x n)).mp (hx n)).1 j
    obtain ⟨x0, -, φ, hφ, hxlim⟩ :=
      (isCompact_univ_pi fun j => isCompact_Icc).tendsto_subseq hxbox
    have hallocbox : ∀ n, alloc (φ n) ∈ Set.Icc 0 ctx.funds := by
      intro n
      exact ⟨(halloc (φ n)).1, (halloc (φ n)).2.1⟩
    obtain ⟨al0, -, ψ, hψ, hallim⟩ :=
      isCompact_Icc.tendsto_subseq hallocbox
    set m : ℕ → ℕ := φ ∘ ψ with hm
    have hmmono : StrictMono m := hφ.comp hψ
    have hulimm : Tendsto (fun n => u (m n)) atTop (𝓝 p) :=
      hulim.comp hmmono.tendsto_atTop
    have hzlmm : Tendsto (fun n => z (m n)) atTop (𝓝 z0) :=
      hzlim.comp hmmono.tendsto_atTop
    have hxlimm : Tendsto (fun n => x (m n)) atTop (𝓝 x0) :=
      hxlim.comp hψ.tendsto_atTop
    have hallimm : Tendsto (fun n => alloc (m n)) atTop (𝓝 al0) :=
      hallim
    have hppos : 0 < p := lt_of_lt_of_le hpmin hp.1
    have hClim : Tendsto (fun n => C (m n)) atTop
        (𝓝 (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
          ctx.labour p)) := by
      have hcont := Tendsto.comp (hfirm.2.1 p hp)
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ hulimm (Eventually.of_forall fun n => hu (m n)))
      exact hcont.congr fun n => (hCEq (m n)).symm
    have hgclim : Tendsto (fun n => gc (m n)) atTop
        (𝓝 (HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure,
          HouseholdComputeDemand.computeDemand par.θ p
            ctx.expenditure)) := by
      apply Tendsto.congr (fun n => (hgcEq (m n)).symm)
      refine tendsto_const_nhds.prodMk_nhds ?_
      show Tendsto (fun n => par.θ * ctx.expenditure / u (m n)) atTop
        (𝓝 (par.θ * ctx.expenditure / p))
      exact tendsto_const_nhds.div hulimm hppos.ne'
    have hx0supply : x0 ∈ OperatorBestResponseCorrespondence.supplyBR
        ctx.inputPrice ctx.req ctx.cap p := by
      have hclosed := hsupply.2.2.1
      exact hclosed.mem_of_tendsto (hulimm.prodMk_nhds hxlimm)
        (Eventually.of_forall fun n => hx (m n))
    have hal0port : al0 ∈
        HouseholdBestResponseCorrespondence.portfolioBR
          ctx.Rg ctx.Rc ctx.funds :=
      hport.2.2.2.2.2.1 (fun _ => ctx.Rg) (fun _ => ctx.Rc)
        (fun n => alloc (m n)) ctx.Rg ctx.Rc al0
        tendsto_const_nhds tendsto_const_nhds
        (fun n => halloc (m n)) hallimm
    have hCstarpos : 0 <
        FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K ctx.labour p :=
      FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ s.K ctx.labour
        p hA hK hL hγ hppos
    have htuple : Tendsto (fun n => z (m n)) atTop
        (𝓝 ((HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure
              + ctx.invGoods
              + GoodsComputeResourceConstraint.resourceCostOf par.q par.a
                  (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                    ctx.labour p)
              - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                  ctx.labour
                  (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                    ctx.labour p),
            HouseholdComputeDemand.computeDemand par.θ p ctx.expenditure
              - FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                  ctx.labour p,
            FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                ctx.labour p - ∑ j, x0 j,
            ctx.invGoods + (ctx.funds - al0)
              - (ctx.savings + ctx.retained)))) := by
      apply Tendsto.congr (fun n => (hz' (m n)).symm)
      refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_
        (Tendsto.prodMk_nhds ?_ ?_))
      · have hY : Tendsto
            (fun n => ComputeAugmentedProduction.Y par.A par.α par.γ s.K
              ctx.labour (C (m n))) atTop
            (𝓝 (ComputeAugmentedProduction.Y par.A par.α par.γ s.K
              ctx.labour
              (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                ctx.labour p))) := by
          show Tendsto
            (fun n => par.A * s.K ^ par.α * ctx.labour ^ (1 - par.α - par.γ)
              * (C (m n)) ^ par.γ) atTop
            (𝓝 (par.A * s.K ^ par.α
              * ctx.labour ^ (1 - par.α - par.γ)
              * (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                  ctx.labour p) ^ par.γ))
          exact tendsto_const_nhds.mul
            (hClim.rpow_const (Or.inl hCstarpos.ne'))
        have hrc : Tendsto
            (fun n => GoodsComputeResourceConstraint.resourceCostOf
              par.q par.a (C (m n))) atTop
            (𝓝 (GoodsComputeResourceConstraint.resourceCostOf par.q par.a
              (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                ctx.labour p))) := by
          show Tendsto
            (fun n => JointComputeFactorChoice.unitCost par.q par.a
              * C (m n)) atTop
            (𝓝 (JointComputeFactorChoice.unitCost par.q par.a
              * FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                  ctx.labour p))
          exact tendsto_const_nhds.mul hClim
        exact ((hgclim.fst_nhds.add tendsto_const_nhds).add hrc).sub hY
      · exact (hgclim.snd_nhds).sub hClim
      · exact hClim.sub (tendsto_finsetSum _ fun j _ =>
          (continuous_apply j).tendsto x0 |>.comp hxlimm)
      · exact (tendsto_const_nhds.add
          (tendsto_const_nhds.sub hallimm)).sub tendsto_const_nhds
    have hz0eq := tendsto_nhds_unique hzlmm htuple
    have hCmem : FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
          ctx.labour p ∈
        OperatorBestResponseCorrespondence.firmDemandBR
          par.A par.α par.γ s.K ctx.labour p := by
      rw [OperatorBestResponseCorrespondence.firmDemandBR]
      exact Set.mem_singleton _
    have hgcmem : (HouseholdComputeDemand.goodsDemand par.θ
          ctx.expenditure,
        HouseholdComputeDemand.computeDemand par.θ p ctx.expenditure) ∈
        HouseholdBestResponseCorrespondence.householdDemandBR
          par.θ p ctx.expenditure := by
      rw [(hhouse.1 p ctx.expenditure hp he).1]
      exact Set.mem_singleton _
    refine ⟨(HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure,
        HouseholdComputeDemand.computeDemand par.θ p ctx.expenditure),
      FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K ctx.labour p,
      x0, al0, hgcmem, hCmem, hx0supply, hal0port, ?_⟩
    rw [hz0eq]

#print axioms ComputeMarketClearingMap.excessDemand_nonempty_convex_closed

omit [DecidableEq I] in
/-- **Clearing identification, field by field.** Zero in the map at
a boxed price is exactly a best-response tuple satisfying Stage
1174 `JointClearing` at the state stocks (goods, labour, capital,
price-cost, household-demand and firm-optimal fields), Stage 1155
`ClearsAt` dispatch form, and Stage 1173 `Funding`. The
attainable-dispatch interface — shared-input feasibility and merit
order for supply best responses — is a named hypothesis: supply
profit-maximality alone implies neither. In reverse, the supply
best response is recovered from `ClearsAt` under the cost
identification. -/
theorem clearing_identification
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (p : ℝ)
    (hp : 0 < p)
    (hprice : p = JointComputeFactorChoice.unitCost par.q par.a)
    (hinv : 0 ≤ ctx.invGoods) (hsav : 0 ≤ ctx.savings)
    (hret : 0 ≤ ctx.retained)
    (hcost : ∀ j, ctx.cost j =
      HeterogeneousComputeOperators.unitCostOp ctx.inputPrice ctx.req j)
    (hdispatch : ∀ x ∈ OperatorBestResponseCorrespondence.supplyBR
        ctx.inputPrice ctx.req ctx.cap p,
      (∀ k, ∑ j, ctx.req j k * x j ≤ ctx.inputs k) ∧
      ∃ lam, CostBasedComputeDispatch.MeritOrder ctx.cost ctx.cap x lam ∧
        lam ≤ p ∧ ((∃ j, x j < ctx.cap j) → p = lam)) :
    ClearingSelection par tr ctx s p ↔
      p ∈ ComputeFeasibleStateInvariant.PriceBox tr ∧
      ∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc w r : ℝ),
        gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
          par.θ p ctx.expenditure ∧
        alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
          ctx.Rg ctx.Rc ctx.funds ∧
        JointGoodsLabourComputeClearing.JointClearing
          par.A par.α par.γ s.K ctx.labour C w r p gc.1 ctx.invGoods
          (p * gc.2) par.q par.a ∧
        DynamicOperatorMarketClearing.ClearsAt ctx.cost ctx.cap ctx.req
          ctx.inputs (p * gc.2) p gc.2 x ∧
        FirmComputeInvestmentFunding.Funding ctx.savings ctx.retained
          ctx.invGoods (ctx.funds - alloc) := by
  constructor
  · rintro ⟨hpbox, gc, C, x, alloc, hgc, hC, hx, halloc, hz⟩
    have hcomp : gc.1 + ctx.invGoods
          + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C
          - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
              ctx.labour C = 0 ∧
        gc.2 - C = 0 ∧ C - ∑ j, x j = 0 ∧
        ctx.invGoods + (ctx.funds - alloc)
          - (ctx.savings + ctx.retained) = 0 := by
      have h := congrArg Prod.fst hz
      have h2 := congrArg Prod.snd hz
      have h3 := congrArg Prod.snd h2
      have h4 := congrArg Prod.snd h3
      exact ⟨h.symm, (congrArg Prod.fst h2).symm,
        (congrArg Prod.fst h3).symm, h4.symm⟩
    have hCeq : C = FirmOptimalComputeDemand.Cstar par.A par.α par.γ
        s.K ctx.labour p := by
      have h := hC
      rw [OperatorBestResponseCorrespondence.firmDemandBR,
        Set.mem_singleton_iff] at h
      exact h
    obtain ⟨hinputs, lam, hmerit, hlam, hslack⟩ := hdispatch x hx
    refine ⟨hpbox, gc, C, x, alloc,
      ComputeAugmentedProduction.wageC par.A par.α par.γ s.K ctx.labour C,
      ComputeAugmentedProduction.rentC par.A par.α par.γ s.K ctx.labour C,
      hgc, halloc, ⟨⟨hgc.1.g_pos.le, hinv, by linarith [hcomp.1]⟩,
        rfl, rfl, hprice, by
          have : gc.2 = C := by linarith [hcomp.2.1]
          rw [this], hCeq⟩, ⟨hp, by rw [mul_div_cancel_left₀ _ hp.ne'], ⟨?_, ?_, hinputs⟩,
        lam, hmerit, hlam, hslack⟩, ⟨by linarith [hcomp.2.2.2], hsav,
        hret⟩⟩
    · exact fun j =>
        ((OperatorBestResponseCorrespondence.supplyBR_characterisation
          ctx.inputPrice ctx.req ctx.cap p x).mp hx).1 j
    · have h1 : gc.2 = C := by linarith [hcomp.2.1]
      have h2 : C = ∑ j, x j := by linarith [hcomp.2.2.1]
      rw [h1, h2]
  · rintro ⟨hpbox, gc, C, x, alloc, w, r, hgc, halloc, hjc, hclears,
      hfund⟩
    obtain ⟨-, hD, hfeas, lam, hmerit, hlam, hslack⟩ := hclears
    have hxsupply : x ∈ OperatorBestResponseCorrespondence.supplyBR
        ctx.inputPrice ctx.req ctx.cap p := by
      rw [OperatorBestResponseCorrespondence.supplyBR_characterisation]
      refine ⟨hfeas.1, fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
      · by_cases hfull : ∀ j, x j = ctx.cap j
        · exact hfull j
        · push Not at hfull
          obtain ⟨j', hj'⟩ := hfull
          have hple : p = lam := hslack ⟨j', lt_of_le_of_ne (hfeas.1 j').2
            hj'⟩
          have hcostlt : ctx.cost j < lam := by
            rw [hcost j, ← hple]
            exact hlt
          exact (hmerit j).1 hcostlt
      · have hcostgt : lam < ctx.cost j := by
          rw [hcost j]
          linarith [hlam, hgt]
        exact (hmerit j).2 hcostgt
    refine ⟨hpbox, gc, C, x, alloc, hgc, ?_, hxsupply, halloc, ?_⟩
    · rw [OperatorBestResponseCorrespondence.firmDemandBR,
        Set.mem_singleton_iff]
      exact hjc.firm_optimal
    · have hgc2 : gc.2 = C := by
        have h := hjc.household_demand
        exact (mul_left_cancel₀ hp.ne' h).symm
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        dsimp only
      · have h := hjc.goods.exhausts
        linarith
      · linarith [hgc2]
      · rw [← hgc2, hfeas.2.1]
        ring
      · have h := hfund.identity
        linarith

#print axioms ComputeMarketClearingMap.clearing_identification

omit [DecidableEq I] [DecidableEq J] in
/-- **The spending share is derived, not assumed.** At a clearing
selection, household compute spending `θ * expenditure` equals
compute's Euler share `γ * Y` at the firm-optimal quantity: Stage
1174 `existence_conditional`'s hypothesis `hMh`, at
`Mh = θ * expenditure` and price unit cost, is exactly the compute
component of zero in the map. -/
theorem clearing_spending_share
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (p : ℝ)
    (hA : 0 < par.A) (hK : 0 < s.K) (hL : 0 < ctx.labour)
    (hγ : 0 < par.γ) (hγ1 : par.γ < 1)
    (hθ0 : 0 < par.θ) (hθ1 : par.θ < 1) (hpmin : 0 < tr.pmin)
    (he : 0 < ctx.expenditure)
    (hclear : ClearingSelection par tr ctx s p) :
    par.θ * ctx.expenditure
      = par.γ * ComputeAugmentedProduction.Y par.A par.α par.γ s.K
          ctx.labour
          (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
            ctx.labour p) := by
  obtain ⟨hpbox, gc, C, x, alloc, hgc, hC, hx, halloc, hz⟩ := hclear
  have hp : 0 < p := lt_of_lt_of_le hpmin hpbox.1
  have hhouse := HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0}
    (θ := par.θ) (pmin := tr.pmin) (pmax := tr.pmax) hθ0 hθ1 hpmin
  have hgcEq : gc =
      (HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure,
        HouseholdComputeDemand.computeDemand par.θ p ctx.expenditure) := by
    have h := hgc
    rw [(hhouse.1 p ctx.expenditure hpbox he).1] at h
    exact Set.mem_singleton_iff.mp h
  have hCEq : C = FirmOptimalComputeDemand.Cstar par.A par.α par.γ
      s.K ctx.labour p := by
    have h := hC
    rw [OperatorBestResponseCorrespondence.firmDemandBR,
      Set.mem_singleton_iff] at h
    exact h
  have hcomp2 : gc.2 - C = 0 := by
    have h2 := congrArg Prod.snd hz
    exact (congrArg Prod.fst h2).symm
  have hspend : p * gc.2 = par.θ * ctx.expenditure := by
    rw [hgcEq]
    show p * (par.θ * ctx.expenditure / p) = par.θ * ctx.expenditure
    field_simp
  have hdem := FirmOptimalComputeDemand.demand_derived par.A par.α par.γ
    s.K ctx.labour p hA hK hL hγ hγ1 hp
  have hCgc : C = gc.2 := by linarith [hcomp2]
  rw [← hspend, ← hCgc, hCEq]
  exact hdem

#print axioms ComputeMarketClearingMap.clearing_spending_share

omit [DecidableEq J] in
/-- **The funding component.** It vanishes exactly at Stage 1173
`Funding`, in Stage 1209 residual-claimant `FundingClearing` form;
aggregated over Stage 1216 projects it is the aggregate identity;
and secondary trades contribute zero (Stage 1213): no top-up to
compute investment is funded by churn, at any secondary volume. -/
theorem funding_component
    (ctx : ClearingContext J ι)
    (hsav : 0 ≤ ctx.savings) (hret : 0 ≤ ctx.retained) :
    (∀ alloc : ℝ,
      (ctx.invGoods + (ctx.funds - alloc)
          - (ctx.savings + ctx.retained) = 0 ↔
        FirmComputeInvestmentFunding.Funding ctx.savings ctx.retained
          ctx.invGoods (ctx.funds - alloc)) ∧
      (ctx.invGoods + (ctx.funds - alloc)
          - (ctx.savings + ctx.retained) = 0 →
        ∃ f : ComputeInvestmentFundingClearing.FundingClearing,
          f.invGoods = ctx.invGoods ∧
          f.invComputeCash = ctx.funds - alloc ∧
          f.savings = ctx.savings ∧ f.retained = ctx.retained)) ∧
    (∀ (e : MultiProjectComputePortfolioGE.MultiProjectGE ι J),
      MultiProjectComputePortfolioGE.Clears e →
      (∀ i, 0 ≤ e.saving i) → (∀ j, 0 ≤ e.retained j) →
      ∀ (m : ComputeSecondaryOwnershipMarket.SecondaryMarket ι),
        ∑ i, m.trade i = 0 →
        (∑ j, (e.invGoods j + e.invComputeCash j))
            = (∑ i, e.saving i) + ∑ j, e.retained j ∧
          (∑ j, e.subscribed j) = ∑ j, e.sought j ∧
          (∑ i, m.price * m.trade i) = 0 ∧
          ∀ Δ : ℝ, 0 < Δ →
            ¬ FirmComputeInvestmentFunding.Funding (∑ i, e.saving i)
              (∑ j, e.retained j) (∑ j, e.invGoods j)
              ((∑ j, e.invComputeCash j) + Δ)) ∧
    (∀ (m : ComputeSecondaryOwnershipMarket.SecondaryMarket ι),
      ∑ i, m.trade i = 0 →
      ∀ (savings retained invGoods invComputeCash : ℝ),
        FirmComputeInvestmentFunding.Funding savings retained invGoods
          invComputeCash →
        (∑ i, m.price * m.trade i) = 0 ∧
          invGoods + invComputeCash = savings + retained ∧
          (∀ Δ : ℝ, 0 < Δ →
            ¬ FirmComputeInvestmentFunding.Funding savings retained
              invGoods (invComputeCash + Δ)) ∧
          ∀ t p : ℝ, ∃ m' :
              ComputeSecondaryOwnershipMarket.SecondaryMarket (Fin 2),
            ComputeSecondaryOwnershipMarket.grossVolume m' = 2 * |t| ∧
            m'.price = p ∧ (∑ i, m'.price * m'.trade i) = 0) := by
  refine ⟨fun alloc => ⟨⟨fun h => ⟨by linarith, hsav, hret⟩,
    fun h => by have := h.identity; linarith⟩,
    fun h => ⟨⟨ctx.invGoods, ctx.funds - alloc, ctx.savings,
      ctx.retained, ⟨by linarith, hsav, hret⟩⟩, rfl, rfl, rfl, rfl⟩⟩,
    fun e hclear hsav' hret' m htrade =>
      MultiProjectComputePortfolioGE.aggregate_funding_identity
        e hclear hsav' hret' m htrade,
    fun m htrade savings retained invGoods invComputeCash hfund =>
      ComputeSecondaryOwnershipMarket.secondary_creates_no_funding
        m htrade hfund⟩

#print axioms ComputeMarketClearingMap.funding_component

omit [DecidableEq I] in
/-- **Regressions.** (i) Log/singleton regime: interior taste,
unequal portfolio returns, no operator cost inside the price box
— the map is the explicit continuous function below on the box,
the function-valued GND route as a special case with hypotheses
checked. (ii) Stage 1184 stationary aggregates. (iii) A Stage
1176 one-date equilibrium assembles into a clearing selection
under named matching hypotheses. -/
theorem clearing_map_regressions
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (hA : 0 < par.A) (hK : 0 < s.K) (hL : 0 < ctx.labour)
    (hγ : 0 < par.γ) (hγ1 : par.γ < 1)
    (hθ0 : 0 < par.θ) (hθ1 : par.θ < 1) (hpmin : 0 < tr.pmin)
    (he : 0 < ctx.expenditure) (hcap : ∀ j, 0 ≤ ctx.cap j)
    (hF : 0 ≤ ctx.funds) (hne : ctx.Rg ≠ ctx.Rc)
    (hregime : ∀ j,
      HeterogeneousComputeOperators.unitCostOp ctx.inputPrice ctx.req j
          < tr.pmin ∨
        tr.pmax <
          HeterogeneousComputeOperators.unitCostOp ctx.inputPrice ctx.req j) :
    (∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
      excessDemand par ctx s p =
        {(HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure
            + ctx.invGoods
            + GoodsComputeResourceConstraint.resourceCostOf par.q par.a
                (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                  ctx.labour p)
            - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                ctx.labour
                (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                  ctx.labour p),
          HouseholdComputeDemand.computeDemand par.θ p ctx.expenditure
            - FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                ctx.labour p,
          FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K ctx.labour p
            - ∑ j, (if HeterogeneousComputeOperators.unitCostOp
                  ctx.inputPrice ctx.req j < tr.pmin
                then ctx.cap j else 0),
          ctx.invGoods
            + (ctx.funds - (if ctx.Rg < ctx.Rc then 0 else ctx.funds))
            - (ctx.savings + ctx.retained))}) ∧
    ContinuousOn
      (fun p =>
        (HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure
            + ctx.invGoods
            + GoodsComputeResourceConstraint.resourceCostOf par.q par.a
                (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                  ctx.labour p)
            - ComputeAugmentedProduction.Y par.A par.α par.γ s.K
                ctx.labour
                (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                  ctx.labour p),
          HouseholdComputeDemand.computeDemand par.θ p ctx.expenditure
            - FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                ctx.labour p,
          FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K ctx.labour p
            - ∑ j, (if HeterogeneousComputeOperators.unitCostOp
                  ctx.inputPrice ctx.req j < tr.pmin
                then ctx.cap j else 0),
          ctx.invGoods
            + (ctx.funds - (if ctx.Rg < ctx.Rc then 0 else ctx.funds))
            - (ctx.savings + ctx.retained)))
      (ComputeFeasibleStateInvariant.PriceBox tr) ∧
    (∀ A α γ uc β δ : ℝ, 0 < A → 0 < α → 0 < γ → γ < 1 →
      α + γ < 1 → 0 < β → β < 1 → 0 < δ → δ < 1 → 0 < uc →
      uc * StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ
          = γ * StationaryPartialDepreciationComputeGE.Ystar A α γ uc β δ ∧
        StationaryPartialDepreciationComputeGE.Cstar A α γ uc β δ
          = FirmOptimalComputeDemand.Cstar A α γ
              (StationaryPartialDepreciationComputeGE.Kstar A α γ uc β δ)
              1 uc) ∧
    (∀ (β lam : ℝ)
        (eq : ProductiveComputeEquilibrium.ProductiveComputeEq
          par.A par.α β par.γ par.uc lam par.ph par.δw par.δr par.δo
          par.q par.a),
      s.K = eq.K → ctx.labour = 1 → ctx.invGoods = eq.K →
      ctx.savings = eq.savings → ctx.retained = eq.retained →
      par.uc ∈ ComputeFeasibleStateInvariant.PriceBox tr →
      (eq.cons, eq.C) ∈
        HouseholdBestResponseCorrespondence.householdDemandBR
          par.θ par.uc ctx.expenditure →
      (∃ x ∈ OperatorBestResponseCorrespondence.supplyBR
          ctx.inputPrice ctx.req ctx.cap par.uc, ∑ j, x j = eq.C) →
      (∃ alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
          ctx.Rg ctx.Rc ctx.funds,
        ctx.funds - alloc
          = par.ph * (lam * (par.γ
              * ComputeAugmentedProduction.Y par.A par.α par.γ eq.K 1
                  eq.C) / par.ph)) →
      ClearingSelection par tr ctx s par.uc) := by
  have hhouse := HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0}
    (θ := par.θ) (pmin := tr.pmin) (pmax := tr.pmax) hθ0 hθ1 hpmin
  have hfirm := OperatorBestResponseCorrespondence.firmDemandBR_singleton_continuous
    par.A par.α par.γ s.K ctx.labour 0 0 tr.pmin tr.pmax
    hA hK hL hγ hγ1 hpmin
  have hport := HouseholdBestResponseCorrespondence.portfolioBR_interval
    (Rg := ctx.Rg) (Rc := ctx.Rc) (F := ctx.funds) hF
  have hallocEq : ∀ alloc ∈
      HouseholdBestResponseCorrespondence.portfolioBR
        ctx.Rg ctx.Rc ctx.funds,
      alloc = (if ctx.Rg < ctx.Rc then 0 else ctx.funds) := by
    intro alloc halloc
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_left h]
      rw [hport.2.1 h] at halloc
      exact Set.mem_singleton_iff.mp halloc
    · rw [ite_eq_right (not_lt.mpr h.le)]
      rw [hport.1 h] at halloc
      exact Set.mem_singleton_iff.mp halloc
  have hallocMem : (if ctx.Rg < ctx.Rc then 0 else ctx.funds) ∈
      HouseholdBestResponseCorrespondence.portfolioBR
        ctx.Rg ctx.Rc ctx.funds := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_left h, hport.2.1 h]
      exact Set.mem_singleton _
    · rw [ite_eq_right (not_lt.mpr h.le), hport.1 h]
      exact Set.mem_singleton _
  have hxEq : ∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
      ∀ x ∈ OperatorBestResponseCorrespondence.supplyBR
          ctx.inputPrice ctx.req ctx.cap p,
      x = fun j => if HeterogeneousComputeOperators.unitCostOp
            ctx.inputPrice ctx.req j < tr.pmin
          then ctx.cap j else 0 := by
    intro p hp x hx
    funext j
    have hchar := (OperatorBestResponseCorrespondence.supplyBR_characterisation
      ctx.inputPrice ctx.req ctx.cap p x).mp hx
    rcases hregime j with hlt | hgt
    · rw [ite_eq_left hlt]
      exact (hchar.2 j).1 (lt_of_lt_of_le hlt hp.1)
    · rw [ite_eq_right (not_lt.mpr (le_trans (le_trans hp.1 hp.2) hgt.le))]
      exact (hchar.2 j).2 (lt_of_le_of_lt hp.2 hgt)
  have hxMem : ∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
      (fun j => if HeterogeneousComputeOperators.unitCostOp
            ctx.inputPrice ctx.req j < tr.pmin
          then ctx.cap j else 0) ∈
        OperatorBestResponseCorrespondence.supplyBR
          ctx.inputPrice ctx.req ctx.cap p := by
    intro p hp
    rw [OperatorBestResponseCorrespondence.supplyBR_characterisation]
    refine ⟨fun j => ?_, fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
    · by_cases hj : HeterogeneousComputeOperators.unitCostOp
          ctx.inputPrice ctx.req j < tr.pmin
      · rw [ite_eq_left hj]
        exact ⟨hcap j, le_rfl⟩
      · rw [ite_eq_right hj]
        exact ⟨le_rfl, hcap j⟩
    · rcases hregime j with hlt' | hgt'
      · rw [ite_eq_left hlt']
      · linarith [hp.2, hgt', hlt]
    · rcases hregime j with hlt' | hgt'
      · linarith [hp.1, hlt', hgt]
      · rw [ite_eq_right (not_lt.mpr (le_trans (le_trans hp.1 hp.2) hgt'.le))]
  refine ⟨fun p hp => ?_, ?_, fun A α γ uc β δ hA' hα' hγ' hγ1' hαγ'
      hβ' hβ1' hδ' hδ1' huc' => ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro z ⟨gc, C, x, alloc, hgc, hC, hx, halloc, rfl⟩
      have hgcEq : gc =
          (HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure,
            HouseholdComputeDemand.computeDemand par.θ p
              ctx.expenditure) := by
        have h := hgc
        rw [(hhouse.1 p ctx.expenditure hp he).1] at h
        exact Set.mem_singleton_iff.mp h
      have hCEq : C = FirmOptimalComputeDemand.Cstar par.A par.α par.γ
          s.K ctx.labour p := by
        have h := hC
        rw [OperatorBestResponseCorrespondence.firmDemandBR,
          Set.mem_singleton_iff] at h
        exact h
      rw [hgcEq, hCEq, hxEq p hp x hx, hallocEq alloc halloc]
      exact Set.mem_singleton _
    · intro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      have hgcmem : (HouseholdComputeDemand.goodsDemand par.θ
            ctx.expenditure,
          HouseholdComputeDemand.computeDemand par.θ p
            ctx.expenditure) ∈
          HouseholdBestResponseCorrespondence.householdDemandBR
            par.θ p ctx.expenditure := by
        rw [(hhouse.1 p ctx.expenditure hp he).1]
        exact Set.mem_singleton _
      exact ⟨(HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure,
          HouseholdComputeDemand.computeDemand par.θ p ctx.expenditure),
        FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K ctx.labour p,
        fun j => if HeterogeneousComputeOperators.unitCostOp
            ctx.inputPrice ctx.req j < tr.pmin
          then ctx.cap j else 0,
        (if ctx.Rg < ctx.Rc then 0 else ctx.funds),
        hgcmem,
        Set.mem_singleton _, hxMem p hp, hallocMem, rfl⟩
  · have hCcont : ContinuousOn
        (fun p => FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
          ctx.labour p)
        (ComputeFeasibleStateInvariant.PriceBox tr) := hfirm.2.1
    refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_
      (ContinuousOn.prodMk ?_ continuousOn_const))
    · have hY : ContinuousOn
          (fun p => ComputeAugmentedProduction.Y par.A par.α par.γ s.K
            ctx.labour
            (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
              ctx.labour p))
          (ComputeFeasibleStateInvariant.PriceBox tr) := by
        show ContinuousOn
          (fun p => par.A * s.K ^ par.α
            * ctx.labour ^ (1 - par.α - par.γ)
            * (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                ctx.labour p) ^ par.γ) _
        refine continuousOn_const.mul ?_
        refine ContinuousOn.rpow_const hCcont fun p hp => Or.inl ?_
        exact (FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ s.K
          ctx.labour p hA hK hL hγ
          (lt_of_lt_of_le hpmin hp.1)).ne'
      have hrc : ContinuousOn
          (fun p => GoodsComputeResourceConstraint.resourceCostOf
            par.q par.a
            (FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
              ctx.labour p))
          (ComputeFeasibleStateInvariant.PriceBox tr) := by
        show ContinuousOn
          (fun p => JointComputeFactorChoice.unitCost par.q par.a
            * FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
                ctx.labour p) _
        exact continuousOn_const.mul hCcont
      exact (continuousOn_const.add hrc).sub hY
    · have hdem : ContinuousOn
          (fun p => HouseholdComputeDemand.computeDemand par.θ p
            ctx.expenditure)
          (ComputeFeasibleStateInvariant.PriceBox tr) := by
        show ContinuousOn (fun p => par.θ * ctx.expenditure / p) _
        exact continuousOn_const.div continuousOn_id
          fun p hp => (lt_of_lt_of_le hpmin hp.1).ne'
      exact hdem.sub hCcont
    · exact hCcont.sub continuousOn_const
  · have h := StationaryPartialDepreciationComputeGE.stationary_aggregates
      A α γ uc β δ hA' hα' hγ' hγ1' hαγ' hβ' hβ1' hδ' hδ1' huc'
    exact ⟨h.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro β lam eq hKeq hL1 hinv hsav hret hbox hgc hx halloc
    obtain ⟨x, hx, hxsum⟩ := hx
    obtain ⟨alloc, halloc, hallocEq⟩ := halloc
    refine ⟨hbox, (eq.cons, eq.C), eq.C, x, alloc, hgc, ?_, hx,
      halloc, ?_⟩
    · rw [OperatorBestResponseCorrespondence.firmDemandBR,
        Set.mem_singleton_iff, hKeq, hL1]
      exact eq.clearing.firm_optimal
    · refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        dsimp only
      · have h := eq.clearing.goods.exhausts
        rw [hKeq, hL1, hinv]
        linarith
      · ring
      · rw [hxsum]
        ring
      · have h := eq.funding.identity
        rw [hinv, hsav, hret, hallocEq]
        linarith

#print axioms ComputeMarketClearingMap.clearing_map_regressions

omit [DecidableEq I] in
/-- **NEGATIVE: the map is not a function.** At equal portfolio
returns the funding component takes two values at the same state
and price; at an operator cost tie the compute component does.
Any function-valued excess demand is a selection, discontinuous
at exactly these points (Stage 1239). -/
theorem clearing_map_not_function
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (ctx : ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (p : ℝ)
    (hθ0 : 0 < par.θ) (hθ1 : par.θ < 1) (hp : 0 < p)
    (he : 0 < ctx.expenditure) (hcap : ∀ j, 0 ≤ ctx.cap j)
    (hF : 0 < ctx.funds) :
    (ctx.Rg = ctx.Rc →
      ∃ z1 z2, z1 ∈ excessDemand par ctx s p ∧
        z2 ∈ excessDemand par ctx s p ∧ z1 ≠ z2) ∧
    (∀ j₀ : J, 0 < ctx.cap j₀ →
      p = HeterogeneousComputeOperators.unitCostOp ctx.inputPrice
          ctx.req j₀ →
      ∃ z1 z2, z1 ∈ excessDemand par ctx s p ∧
        z2 ∈ excessDemand par ctx s p ∧ z1 ≠ z2) := by
  have hgc : (HouseholdComputeDemand.goodsDemand par.θ ctx.expenditure,
        HouseholdComputeDemand.computeDemand par.θ p ctx.expenditure) ∈
      HouseholdBestResponseCorrespondence.householdDemandBR
        par.θ p ctx.expenditure := by
    have hd := HouseholdComputeDemand.demand_derived (θ := par.θ)
      (p := p) (e := ctx.expenditure) hθ0 hθ1 hp he
    refine ⟨hd.1, ?_⟩
    show 0 < par.θ * ctx.expenditure / p
    exact div_pos (mul_pos hθ0 he) hp
  obtain ⟨x0, hx0⟩ :=
    (OperatorBestResponseCorrespondence.supplyBR_properties
      ctx.inputPrice ctx.req ctx.cap hcap).1 p
  obtain ⟨al0, hal0⟩ :=
    (HouseholdBestResponseCorrespondence.portfolioBR_interval
      (Rg := ctx.Rg) (Rc := ctx.Rc) (F := ctx.funds) hF.le).2.2.2.1
  constructor
  · intro heq
    have hport := HouseholdBestResponseCorrespondence.portfolio_split_unpinned_at_equal_returns
      (R := ctx.Rg) (F := ctx.funds) hF.le
    have h0 : (0 : ℝ) ∈
        HouseholdBestResponseCorrespondence.portfolioBR
          ctx.Rg ctx.Rc ctx.funds := by
      rw [← heq]
      exact hport.2.1 0 ⟨le_rfl, hF.le⟩
    have hFmem : ctx.funds ∈
        HouseholdBestResponseCorrespondence.portfolioBR
          ctx.Rg ctx.Rc ctx.funds := by
      rw [← heq]
      exact hport.2.1 ctx.funds ⟨hF.le, le_rfl⟩
    refine ⟨_, _, ⟨_, _, x0, 0, hgc, Set.mem_singleton _, hx0, h0, rfl⟩,
      ⟨_, _, x0, ctx.funds, hgc, Set.mem_singleton _, hx0, hFmem, rfl⟩,
      fun h => ?_⟩
    have h4 := congrArg Prod.snd (congrArg Prod.snd
      (congrArg Prod.snd h))
    dsimp only at h4
    linarith
  · intro j₀ hj₀ hpj
    classical
    set xbase : J → ℝ := fun j =>
      if HeterogeneousComputeOperators.unitCostOp ctx.inputPrice
            ctx.req j < p
        then ctx.cap j else 0 with hxbase
    have hxbaseMem : xbase ∈
        OperatorBestResponseCorrespondence.supplyBR
          ctx.inputPrice ctx.req ctx.cap p := by
      rw [OperatorBestResponseCorrespondence.supplyBR_characterisation]
      refine ⟨fun j => ?_, fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
      · by_cases hj : HeterogeneousComputeOperators.unitCostOp
            ctx.inputPrice ctx.req j < p
        · rw [hxbase]
          simp only [ite_eq_left hj]
          exact ⟨hcap j, le_rfl⟩
        · rw [hxbase]
          simp only [ite_eq_right hj]
          exact ⟨le_rfl, hcap j⟩
      · rw [hxbase]
        simp only [ite_eq_left hlt]
      · rw [hxbase]
        simp only [ite_eq_right (not_lt.mpr hgt.le)]
    have hxupMem : Function.update xbase j₀ (ctx.cap j₀) ∈
        OperatorBestResponseCorrespondence.supplyBR
          ctx.inputPrice ctx.req ctx.cap p := by
      rw [OperatorBestResponseCorrespondence.supplyBR_characterisation]
      refine ⟨fun j => ?_, fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
      · by_cases hj : j = j₀
        · subst hj
          rw [Function.update_self]
          exact ⟨hcap j, le_rfl⟩
        · rw [Function.update_of_ne hj]
          exact ((OperatorBestResponseCorrespondence.supplyBR_characterisation
            ctx.inputPrice ctx.req ctx.cap p xbase).mp hxbaseMem).1 j
      · by_cases hj : j = j₀
        · subst hj
          rw [hpj] at hlt
          exact absurd hlt (lt_irrefl _)
        · rw [Function.update_of_ne hj]
          exact ((OperatorBestResponseCorrespondence.supplyBR_characterisation
            ctx.inputPrice ctx.req ctx.cap p xbase).mp hxbaseMem).2 j
            |>.1 hlt
      · by_cases hj : j = j₀
        · subst hj
          rw [hpj] at hgt
          exact absurd hgt (lt_irrefl _)
        · rw [Function.update_of_ne hj]
          exact ((OperatorBestResponseCorrespondence.supplyBR_characterisation
            ctx.inputPrice ctx.req ctx.cap p xbase).mp hxbaseMem).2 j
            |>.2 hgt
    have hsum : ∑ j, Function.update xbase j₀ (ctx.cap j₀) j
        = ∑ j, xbase j + ctx.cap j₀ := by
      have hj0 : xbase j₀ = 0 := by simp [hxbase, hpj]
      rw [Finset.sum_update_of_mem (Finset.mem_univ j₀),
        Finset.sum_sdiff_eq_sub (Finset.subset_univ {j₀}),
        Finset.sum_singleton, hj0]
      ring
    refine ⟨_, _, ⟨_, _, xbase, al0, hgc, Set.mem_singleton _,
        hxbaseMem, hal0, rfl⟩,
      ⟨_, _, Function.update xbase j₀ (ctx.cap j₀), al0, hgc,
        Set.mem_singleton _, hxupMem, hal0, rfl⟩, fun h => ?_⟩
    have h3 := congrArg Prod.fst (congrArg Prod.snd
      (congrArg Prod.snd h))
    dsimp only at h3
    rw [hsum] at h3
    linarith

#print axioms ComputeMarketClearingMap.clearing_map_not_function

omit [DecidableEq I] in
/-- **NEGATIVE: boundary price is not clearing.** A zero at a
boundary price different from unit cost satisfies no Stage 1174
joint-clearing tuple (slack price is pinned); below every operator
cost, supply is zero and compute excess is strictly positive, so
no clearing selection exists; above every operator cost, clearing
forces firm demand equal to total capacity. Boundary zeros are
free-disposal/capacity regimes, named as such for Stage 1244. -/
theorem boundary_price_not_clearing
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation)
    (ctx : ClearingContext J ι)
    (s : DynamicComputeEquilibriumState.DynamicState I P) (p : ℝ)
    (hA : 0 < par.A) (hK : 0 < s.K) (hL : 0 < ctx.labour)
    (hγ : 0 < par.γ) (hp : 0 < p) :
    ((p = tr.pmin ∨ p = tr.pmax) →
      p ≠ JointComputeFactorChoice.unitCost par.q par.a →
      ClearingSelection par tr ctx s p →
      ¬ ∃ (gc : ℝ × ℝ) (C : ℝ) (w r : ℝ),
        JointGoodsLabourComputeClearing.JointClearing
          par.A par.α par.γ s.K ctx.labour C w r p gc.1 ctx.invGoods
          (p * gc.2) par.q par.a) ∧
    ((∀ j, p < HeterogeneousComputeOperators.unitCostOp
          ctx.inputPrice ctx.req j) →
      ¬ ClearingSelection par tr ctx s p) ∧
    ((∀ j, HeterogeneousComputeOperators.unitCostOp
          ctx.inputPrice ctx.req j < p) →
      ClearingSelection par tr ctx s p →
      FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K ctx.labour p
        = ∑ j, ctx.cap j) := by
  refine ⟨fun _ hne _ ⟨gc, C, w, r, hjc⟩ => hne hjc.price_cost,
    fun hbelow hclear => ?_, fun habove hclear => ?_⟩
  · obtain ⟨-, gc, C, x, alloc, hgc, hC, hx, halloc, hz⟩ := hclear
    have hcomp3 : C - ∑ j, x j = 0 := by
      have h2 := congrArg Prod.snd (congrArg Prod.snd hz)
      exact (congrArg Prod.fst h2).symm
    have hx0 : ∀ j, x j = 0 := fun j =>
      ((OperatorBestResponseCorrespondence.supplyBR_characterisation
        ctx.inputPrice ctx.req ctx.cap p x).mp hx).2 j |>.2 (hbelow j)
    have hsum0 : ∑ j, x j = 0 :=
      Finset.sum_eq_zero fun j _ => hx0 j
    have hCeq : C = FirmOptimalComputeDemand.Cstar par.A par.α par.γ
        s.K ctx.labour p := by
      have h := hC
      rw [OperatorBestResponseCorrespondence.firmDemandBR,
        Set.mem_singleton_iff] at h
      exact h
    have hCpos : 0 < C := by
      rw [hCeq]
      exact FirmOptimalComputeDemand.cstar_pos par.A par.α par.γ s.K
        ctx.labour p hA hK hL hγ hp
    linarith
  · obtain ⟨-, gc, C, x, alloc, hgc, hC, hx, halloc, hz⟩ := hclear
    have hcomp3 : C - ∑ j, x j = 0 := by
      have h2 := congrArg Prod.snd (congrArg Prod.snd hz)
      exact (congrArg Prod.fst h2).symm
    have hxcap : ∀ j, x j = ctx.cap j := fun j =>
      ((OperatorBestResponseCorrespondence.supplyBR_characterisation
        ctx.inputPrice ctx.req ctx.cap p x).mp hx).2 j |>.1 (habove j)
    have hCeq : C = FirmOptimalComputeDemand.Cstar par.A par.α par.γ
        s.K ctx.labour p := by
      have h := hC
      rw [OperatorBestResponseCorrespondence.firmDemandBR,
        Set.mem_singleton_iff] at h
      exact h
    rw [← hCeq]
    have hsum : ∑ j, x j = ∑ j, ctx.cap j :=
      Finset.sum_congr rfl fun j _ => hxcap j
    linarith

#print axioms ComputeMarketClearingMap.boundary_price_not_clearing

end ComputeMarketClearingMap

end
