/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import JointGoodsLabourComputeClearing
import OperatorBestResponseCorrespondence
import IntegratedNetwork

/-!
# Endogenous factor-price clearing (Stage 1320)

Milestone 1 of the closure programme, price leg. The base derives
factor prices at marginal products (Stage 1167 `wageC`, `rentC`)
and firm compute demand from profit maximisation (Stage 1169
`Cstar`), and it clears goods, labour and compute jointly in the
slack regime (Stage 1174 `JointClearing`), where the compute price
is pinned at unit cost by definition of that structure
(`price_cost` field, `price_unique_slack`). Stage 1242 built the
excess-demand map around that pin, Stage 1243 the Walras
accounting, Stage 1247 showed the supplied boundary-sign route
forces a degenerate price box with expenditure pinned at one
price, and Stage 1255 derived date consistency at the pinned
price. What no landed stage does is form the price: given supply
(operator capacities at a common unit cost), demand (Stage 1169
derived demand, Stage 1172 household spending) and the resource
constraint (Stage 1171), derive which price clears, instead of
supplying price consistency as a field.

This stage does that for the identical-technology compute market
joined to the goods/labour factor markets. `FactorPriceClearing`
states only what agents and accounting impose: resource
feasibility, factor prices at marginal products, firm-optimal
quantity at the price, household spending paying for the quantity,
and a supply best response (Stage 1239 `supplyBR`) aggregating to
the quantity. The price floor, the regime, the quantity, the
spending level and the rent are then conclusions:

* `clearing_price_floor`: no clearing price lies below unit cost.
  Below unit cost every operator shuts down (Stage 1239
  characterisation) while firm demand is positive. The floor is
  derived, not a field.
* `clearing_regimes`: every clearing is exactly one of two shapes
  — slack, price equal to unit cost and zero rent over the input
  bill; or binding, price strictly above unit cost, every operator
  at capacity, quantity equal to total capacity, strictly positive
  rent. This is genuine price formation beyond the unit-cost pin:
  scarcity, not a supplied consistency clause, moves the price.
* `clearing_identities`: Euler exhaustion
  `w * L + r * K + p * C = Y`, household spending pinned to
  compute's Euler share `Mh = γ * Y` (derived, where Stage 1174
  `existence_conditional` supplied it as hypothesis `hMh`), the
  split dividing factor incomes plus rent,
  `cons + invG = w * L + r * K + (p - unitCost q a) * C`, and the
  marginal product of compute equal to the price. In the slack
  regime the rent term vanishes and this is Stage 1174's
  accounting; the rent leg is the binding-regime addition to the
  Stage 1243 Walras picture, named as such.
* `scarcity_price_exists`: when firm demand at unit cost exceeds
  total capacity, exactly one price above unit cost equates firm
  demand to total capacity — continuity (Stage 1239), vanishing
  demand at high price and strict antitonicity (Stage 1169).
* `endogenous_clearing_exists` (headline): from primitives alone
  — productivity, shares, factor quantities, input prices and
  requirements, operator capacities — prices `w`, `r`, `p`,
  quantity, split, household spending and a supply selection
  exist clearing all three markets, in whichever regime the
  primitives dictate. No price, spending level or consistency
  clause is supplied. The slack case is Stage 1174
  `JointClearing` (`slack_clearing_joint`, with Stage 1174
  `joint_clearing_consistent` cited); the binding case is new.
* Stage 1079 instance (the consolidation item subsumed here):
  `network_instance` cites Stage 1079 `network_equilibrium` —
  network prices exist at a supplied markup and supplied wage —
  and `network_price_not_pinned_by_technology` records why that
  is not yet endogenous price formation: the wage there is an
  input, and doubling it doubles every price at unchanged
  technology. Here the wage is `wageC`, derived from primitives.

**NEGATIVE.**

* `no_clearing_below_cost_or_capacity`: no clearing below unit
  cost, and no clearing at non-positive total capacity. Price
  cannot create capacity (compare Stage 1174
  `price_cannot_clear_physical_shortage`, Stage 1155
  `price_cannot_create_capacity`); within the date the shortage
  is rationing or backlog, and the binding price rations demand
  down to capacity rather than expanding supply.
* `clearing_price_unique`: at fixed primitives the clearing
  price, quantity and household spending are unique. Price and
  spending cannot be supplied independently of supply, demand and
  resources — the honest content of the Stage 1247 degenerate-box
  finding, restated as a uniqueness theorem for the derived
  price: the box is degenerate because the price is determined,
  not because consistency was assumed. A supplied spending level
  different from `γ * Y` at the clearing quantity allows no
  clearing at all.
* `network_price_not_pinned_by_technology`: Stage 1079 prices
  scale with the supplied wage; technology and labour
  requirements alone do not pin them.

**Non-vacuity witness.** `witness_clearing`: `A = 2`,
`α = 1 / 4`, `γ = 1 / 2`, `K = L = 1`, one input at unit price
and unit requirement (unit cost `1`), one operator of capacity
`1 / 4`. Firm demand at unit cost is `1`, above capacity, so the
binding regime is the one that occurs: price `2`, quantity
`1 / 4` at full capacity, wage and rent `1 / 4` each, output `1`,
household spending `1 / 2`, consumption `1 / 2`, goods investment
`1 / 4`, rent `1 / 4` strictly positive. Every hypothesis is
discharged at these values; the witness is not the slack pin.

**Built on.** Stage 1174 (`JointClearing`,
`joint_clearing_consistent`), Stage 1169 (`Cstar`, `cstar_pos`,
`demand_derived`, `marginal_at_cstar`,
`demand_strictAntiOn_price`, `demand_vanishes_high_price`),
Stage 1167 (`Y`, `wageC`, `rentC`, `rC`, `euler_augmented`,
`output_pos`, `prices_pos`), Stage 1171 (`ResourceFeasible`,
`resourceCostOf`), Stage 1239 (`supplyBR`,
`supplyBR_characterisation`, `firmDemandBR_singleton_continuous`),
Stage 1136 (`unitCost`), Stage 1079 (`network_equilibrium`, with
`SelfReproduction.vecMul` and `SelfReproduction.Productive`).
Stage 1242's map, Stage 1243's Walras accounting and Stage 1255's
derived consistency are the slack-regime context this stage
extends; they are cited in prose, not imported, and no claim
about their objects is restated here.

**Status: PARTIAL.** Supplied: productivity, shares, factor
quantities `K` and `L` (labour supply fixed; chosen labour is
Stage 1318's binding, not derived here), input prices `q` and
requirements `a` (identical operator technology; heterogeneous
unit costs and vector input-price formation remain open, Stage
1348), operator capacities, and the consumption/investment split
is constructed, not chosen by households. Derived: wage, rent,
compute price in both regimes, quantity, household spending,
rent, regime, uniqueness. Not derived: input prices themselves,
capacity (predetermined within the date), the distribution of
rent to owners, funding of next date's investment (Stage 1174
`clearing_without_funding` stands), and any dynamics. The
household side enters through the spending identity
`Mh = γ * Y`; binding that spending to household optimisation at
the derived price is Stage 1318/1321 work. Draft, not yet
compiled; CI compiles the integrated library. Manifest, lakefile and
axiom-log entries follow CI confirmation.

**Not claimed.** Heterogeneous-technology price formation,
endogenous input prices, chosen labour, rent distribution,
existence across dates, any number about a real economy.
-/

noncomputable section

namespace EndogenousFactorPriceClearing

open Finset Filter

variable {κ J G : Type*} [Fintype κ] [Fintype J] [DecidableEq J]
  [Fintype G]

/-- One date of factor-price clearing, stated without any price
consistency clause. Resource feasibility (Stage 1171), factor
prices at marginal products (Stage 1167), firm-optimal quantity
at the price (Stage 1169), household spending paying for the
quantity, and a supply best response at identical technology
(Stage 1239) aggregating to the quantity. The price floor, the
regime and the spending level are theorems below, not fields.
Each field carries its own type on its own line. -/
structure FactorPriceClearing (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ) (w r p C cons invG Mh : ℝ) (x : J → ℝ) : Prop where
  goods : GoodsComputeResourceConstraint.ResourceFeasible
    A α γ K L C q a cons invG
  labour : w = ComputeAugmentedProduction.wageC A α γ K L C
  capital : r = ComputeAugmentedProduction.rentC A α γ K L C
  price_pos : 0 < p
  firm_optimal : C = FirmOptimalComputeDemand.Cstar A α γ K L p
  household : p * C = Mh
  supply_br : x ∈ OperatorBestResponseCorrespondence.supplyBR
    q (fun _ => a) cap p
  supply_sum : (∑ j, x j) = C

#print axioms EndogenousFactorPriceClearing.FactorPriceClearing

/-- **The price floor is derived.** No clearing price lies below
unit cost: below unit cost the Stage 1239 characterisation shuts
every operator down, so aggregate supply is zero, while firm
demand at a positive price is positive. -/
theorem clearing_price_floor (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ) (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG
      Mh x) :
    JointComputeFactorChoice.unitCost q a ≤ p := by
  by_contra hlt
  push Not at hlt
  have hchar := (OperatorBestResponseCorrespondence.supplyBR_characterisation (J := J) (ι := κ) q (fun _ => a)
    cap p x).mp h.supply_br
  have hx0 : ∀ j : J, x j = 0 := fun j =>
    (hchar.2 j).2 hlt
  have hsum0 : (∑ j, x j) = 0 :=
    Finset.sum_eq_zero fun j _ => hx0 j
  have hCpos : 0 < C := by
    rw [h.firm_optimal]
    exact FirmOptimalComputeDemand.cstar_pos A α γ K L p hA hK hL
      hγ h.price_pos
  linarith [h.supply_sum]

#print axioms EndogenousFactorPriceClearing.clearing_price_floor

/-- **The two regimes.** Every clearing is slack — price equal
to unit cost, zero rent over the input bill — or binding — price
strictly above unit cost, every operator at capacity, quantity
equal to total capacity, strictly positive rent. Scarcity is the
only route above the unit-cost pin, and it rations firm demand
down to capacity. -/
theorem clearing_regimes (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ) (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG
      Mh x) :
    (p = JointComputeFactorChoice.unitCost q a ∧
        (p - JointComputeFactorChoice.unitCost q a) * C = 0 ∧
        C ≤ ∑ j, cap j) ∨
      (JointComputeFactorChoice.unitCost q a < p ∧
        (∀ j : J, x j = cap j) ∧ C = ∑ j, cap j ∧
        0 < (p - JointComputeFactorChoice.unitCost q a) * C) := by
  have hfloor := clearing_price_floor A α γ K L q a cap w r p C
    cons invG Mh x hA hK hL hγ h
  have hchar := (OperatorBestResponseCorrespondence.supplyBR_characterisation (J := J) (ι := κ) q (fun _ => a)
    cap p x).mp h.supply_br
  have hCpos : 0 < C := by
    rw [h.firm_optimal]
    exact FirmOptimalComputeDemand.cstar_pos A α γ K L p hA hK hL
      hγ h.price_pos
  rcases eq_or_lt_of_le hfloor with heq | hlt
  · refine Or.inl ⟨heq.symm, by rw [heq]; ring, ?_⟩
    rw [← h.supply_sum]
    exact Finset.sum_le_sum fun j _ => (hchar.1 j).2
  · have hxcap : ∀ j : J, x j = cap j := fun j =>
      (hchar.2 j).1 hlt
    refine Or.inr ⟨hlt, hxcap, ?_, mul_pos (by linarith) hCpos⟩
    rw [← h.supply_sum]
    exact Finset.sum_congr rfl fun j _ => hxcap j

#print axioms EndogenousFactorPriceClearing.clearing_regimes

omit [DecidableEq J] in
/-- **Clearing identities.** Euler exhaustion on gross output,
household spending pinned to compute's Euler share, the split
dividing factor incomes plus rent, the marginal product of
compute equal to the price, and positive factor prices. The
spending level Stage 1174 supplied as a hypothesis is a
conclusion here; in the slack regime the rent term vanishes and
the split identity is Stage 1174's. -/
theorem clearing_identities (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ) (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (hα : 0 < α) (hαγ : α + γ < 1) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG
      Mh x) :
    w * L + r * K + p * C
        = ComputeAugmentedProduction.Y A α γ K L C ∧
      Mh = γ * ComputeAugmentedProduction.Y A α γ K L C ∧
      cons + invG = w * L + r * K
        + (p - JointComputeFactorChoice.unitCost q a) * C ∧
      ComputeAugmentedProduction.rC A α γ K L C = p ∧
      0 < w ∧ 0 < r := by
  have hCpos : 0 < C := by
    rw [h.firm_optimal]
    exact FirmOptimalComputeDemand.cstar_pos A α γ K L p hA hK hL
      hγ h.price_pos
  have hdem : p * C
      = γ * ComputeAugmentedProduction.Y A α γ K L C := by
    have hd := FirmOptimalComputeDemand.demand_derived A α γ K L p
      hA hK hL hγ hγ1 h.price_pos
    rw [← h.firm_optimal] at hd
    exact hd
  have hmarg : ComputeAugmentedProduction.rC A α γ K L C = p := by
    rw [h.firm_optimal]
    exact FirmOptimalComputeDemand.marginal_at_cstar A α γ K L p
      hA hK hL hγ hγ1 h.price_pos
  have heuler := ComputeAugmentedProduction.euler_augmented
    A α γ K L C hK hL hCpos
  have hex := h.goods.exhausts
  dsimp only [GoodsComputeResourceConstraint.resourceCostOf] at hex
  have hrent : (p - JointComputeFactorChoice.unitCost q a) * C
      = p * C - JointComputeFactorChoice.unitCost q a * C := by ring
  have hprices := ComputeAugmentedProduction.prices_pos
    A α γ K L C hα hγ hαγ hA hK hL hCpos
  have hmargC : ComputeAugmentedProduction.rC A α γ K L C * C
      = p * C := by rw [hmarg]
  refine ⟨?_, by linarith [hdem, h.household], ?_, hmarg, ?_, ?_⟩
  · rw [h.labour, h.capital]
    linarith [heuler, hmargC]
  · rw [h.labour, h.capital]
    linarith [heuler, hmargC, hex, hrent]
  · rw [h.labour]; exact hprices.2.1
  · rw [h.capital]; exact hprices.1

#print axioms EndogenousFactorPriceClearing.clearing_identities

/-- **NEGATIVE: no clearing below cost or without capacity.**
A price below unit cost allows no clearing tuple, and
non-positive total capacity allows none at any price: firm
demand is positive while aggregate supply is bounded by total
capacity. The binding price rations demand to capacity; it does
not create capacity. -/
theorem no_clearing_below_cost_or_capacity (A α γ K L : ℝ)
    (q a : κ → ℝ) (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) :
    (∀ w r p C cons invG Mh : ℝ, ∀ x : J → ℝ,
      p < JointComputeFactorChoice.unitCost q a →
      ¬ FactorPriceClearing A α γ K L q a cap w r p C cons invG
        Mh x) ∧
    ((∑ j, cap j) ≤ 0 → ∀ w r p C cons invG Mh : ℝ,
      ∀ x : J → ℝ,
      ¬ FactorPriceClearing A α γ K L q a cap w r p C cons invG
        Mh x) := by
  refine ⟨fun w r p C cons invG Mh x hlt h =>
    absurd (clearing_price_floor A α γ K L q a cap w r p C cons
      invG Mh x hA hK hL hγ h) (not_le.mpr hlt), ?_⟩
  intro hcap w r p C cons invG Mh x h
  have hchar := (OperatorBestResponseCorrespondence.supplyBR_characterisation (J := J) (ι := κ) q (fun _ => a)
    cap p x).mp h.supply_br
  have hCpos : 0 < C := by
    rw [h.firm_optimal]
    exact FirmOptimalComputeDemand.cstar_pos A α γ K L p hA hK hL
      hγ h.price_pos
  have hle : C ≤ ∑ j, cap j := by
    rw [← h.supply_sum]
    exact Finset.sum_le_sum fun j _ => (hchar.1 j).2
  linarith

#print axioms EndogenousFactorPriceClearing.no_clearing_below_cost_or_capacity

/-- **NEGATIVE: price and spending are not free inputs.** At
fixed primitives any two clearings have the same price, quantity
and household spending. The Stage 1247 degenerate box is the
shadow of this determination: consistency cannot be supplied at
a second price, because there is no second clearing price. -/
theorem clearing_price_unique (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ)
    (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (w' r' p' C' cons' invG' Mh' : ℝ) (x' : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG
      Mh x)
    (h' : FactorPriceClearing A α γ K L q a cap w' r' p' C' cons'
      invG' Mh' x') :
    p = p' ∧ C = C' ∧ Mh = Mh' := by
  have hanti := FirmOptimalComputeDemand.demand_strictAntiOn_price
    A α γ K L hA hK hL hγ hγ1
  have hreg := clearing_regimes A α γ K L q a cap w r p C cons
    invG Mh x hA hK hL hγ h
  have hreg' := clearing_regimes A α γ K L q a cap w' r' p' C'
    cons' invG' Mh' x' hA hK hL hγ h'
  have hp_eq : p = p' := by
    rcases hreg with ⟨hp, -, hCle⟩ | ⟨hp, -, hCeq, -⟩ <;>
      rcases hreg' with ⟨hp', -, hCle'⟩ | ⟨hp', -, hCeq', -⟩
    · rw [hp, hp']
    · exfalso
      have hlt : FirmOptimalComputeDemand.Cstar A α γ K L p'
          < FirmOptimalComputeDemand.Cstar A α γ K L
            (JointComputeFactorChoice.unitCost q a) :=
        hanti (Set.mem_Ioi.mpr huc)
          (Set.mem_Ioi.mpr (lt_trans huc hp')) hp'
      rw [h.firm_optimal, hp] at hCle
      rw [h'.firm_optimal] at hCeq'
      linarith
    · exfalso
      have hlt : FirmOptimalComputeDemand.Cstar A α γ K L p
          < FirmOptimalComputeDemand.Cstar A α γ K L
            (JointComputeFactorChoice.unitCost q a) :=
        hanti (Set.mem_Ioi.mpr huc)
          (Set.mem_Ioi.mpr (lt_trans huc hp)) hp
      rw [h'.firm_optimal, hp'] at hCle'
      rw [h.firm_optimal] at hCeq
      linarith
    · by_contra hne
      have hCp : FirmOptimalComputeDemand.Cstar A α γ K L p
          = ∑ j, cap j := by
        rw [← h.firm_optimal]; exact hCeq
      have hCp' : FirmOptimalComputeDemand.Cstar A α γ K L p'
          = ∑ j, cap j := by
        rw [← h'.firm_optimal]; exact hCeq'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hanti (Set.mem_Ioi.mpr h.price_pos)
          (Set.mem_Ioi.mpr h'.price_pos) hlt
        dsimp only at h1
        rw [hCp, hCp'] at h1
        exact lt_irrefl _ h1
      · have h1 := hanti (Set.mem_Ioi.mpr h'.price_pos)
          (Set.mem_Ioi.mpr h.price_pos) hgt
        dsimp only at h1
        rw [hCp, hCp'] at h1
        exact lt_irrefl _ h1
  refine ⟨hp_eq, ?_, ?_⟩
  · rw [h.firm_optimal, h'.firm_optimal, hp_eq]
  · rw [← h.household, ← h'.household, hp_eq,
      show C = C' from by
        rw [h.firm_optimal, h'.firm_optimal, hp_eq]]

#print axioms EndogenousFactorPriceClearing.clearing_price_unique

omit [DecidableEq J] in
/-- **The scarcity price exists and is unique.** When firm
demand at unit cost exceeds total capacity, exactly one price
above unit cost equates firm demand to total capacity:
continuity of derived demand (Stage 1239), vanishing demand at
high price and strict antitonicity (Stage 1169). This is the
price the binding regime forms. -/
theorem scarcity_price_exists (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (hcap : 0 < ∑ j, cap j)
    (hbind : (∑ j, cap j)
      < FirmOptimalComputeDemand.Cstar A α γ K L
          (JointComputeFactorChoice.unitCost q a)) :
    ∃! p : ℝ, JointComputeFactorChoice.unitCost q a < p ∧
      FirmOptimalComputeDemand.Cstar A α γ K L p = ∑ j, cap j := by
  have hvan := (FirmOptimalComputeDemand.demand_vanishes_high_price A α γ K L hA hK hL hγ hγ1).1
  obtain ⟨b, hb_lt, hb_gt⟩ :=
    ((hvan.eventually (Iio_mem_nhds hcap)).and
      (eventually_gt_atTop
        (JointComputeFactorChoice.unitCost q a))).exists
  have hcont : ContinuousOn
      (fun p : ℝ => FirmOptimalComputeDemand.Cstar A α γ K L p)
      (Set.Icc (JointComputeFactorChoice.unitCost q a) b) :=
    (OperatorBestResponseCorrespondence.firmDemandBR_singleton_continuous
      A α γ K L 0 0 (JointComputeFactorChoice.unitCost q a) b
      hA hK hL hγ hγ1 huc).2.1
  have hb_lt' : FirmOptimalComputeDemand.Cstar A α γ K L b
      < ∑ j, cap j := hb_lt
  obtain ⟨p, hpbox, hp_eq⟩ := intermediate_value_Icc' hb_gt.le
    hcont ⟨hb_lt'.le, hbind.le⟩
  dsimp only at hp_eq
  have hp_gt : JointComputeFactorChoice.unitCost q a < p := by
    rcases eq_or_lt_of_le hpbox.1 with heq | hlt
    · exfalso
      rw [← heq] at hp_eq
      linarith
    · exact hlt
  refine ⟨p, ⟨hp_gt, hp_eq⟩, fun p' hp' => ?_⟩
  by_contra hne
  have hanti := FirmOptimalComputeDemand.demand_strictAntiOn_price
    A α γ K L hA hK hL hγ hγ1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hanti (Set.mem_Ioi.mpr (lt_trans huc hp'.1))
      (Set.mem_Ioi.mpr (lt_trans huc hp_gt)) hlt
    dsimp only at h1
    rw [hp'.2, hp_eq] at h1
    exact lt_irrefl _ h1
  · have h1 := hanti (Set.mem_Ioi.mpr (lt_trans huc hp_gt))
      (Set.mem_Ioi.mpr (lt_trans huc hp'.1)) hgt
    dsimp only at h1
    rw [hp'.2, hp_eq] at h1
    exact lt_irrefl _ h1

#print axioms EndogenousFactorPriceClearing.scarcity_price_exists

omit [DecidableEq J] in
/-- Clearing at a named price: given a positive price at or
above unit cost and a supply best response aggregating to firm
demand at that price, factor prices, the split and household
spending are constructed. The split divides net output evenly;
its division is constructed, not chosen, and is named as such
in the stage status. -/
theorem clearing_of_price (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ) (p : ℝ) (x : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hp : 0 < p)
    (hfloor : JointComputeFactorChoice.unitCost q a ≤ p)
    (hx : x ∈ OperatorBestResponseCorrespondence.supplyBR
      q (fun _ => a) cap p)
    (hxsum : (∑ j, x j)
      = FirmOptimalComputeDemand.Cstar A α γ K L p) :
    ∃ w r cons invG Mh : ℝ,
      FactorPriceClearing A α γ K L q a cap w r p
        (FirmOptimalComputeDemand.Cstar A α γ K L p)
        cons invG Mh x ∧
      Mh = p * FirmOptimalComputeDemand.Cstar A α γ K L p ∧
      cons + invG = ComputeAugmentedProduction.Y A α γ K L
          (FirmOptimalComputeDemand.Cstar A α γ K L p)
        - JointComputeFactorChoice.unitCost q a
          * FirmOptimalComputeDemand.Cstar A α γ K L p := by
  set C := FirmOptimalComputeDemand.Cstar A α γ K L p with hCdef
  have hCpos : 0 < C :=
    FirmOptimalComputeDemand.cstar_pos A α γ K L p hA hK hL hγ hp
  have hY : 0 < ComputeAugmentedProduction.Y A α γ K L C :=
    ComputeAugmentedProduction.output_pos A α γ K L C hA hK hL
      hCpos
  have hdem : p * C
      = γ * ComputeAugmentedProduction.Y A α γ K L C :=
    FirmOptimalComputeDemand.demand_derived A α γ K L p hA hK hL
      hγ hγ1 hp
  have hnet : 0 ≤ ComputeAugmentedProduction.Y A α γ K L C
      - JointComputeFactorChoice.unitCost q a * C := by
    have h1 : JointComputeFactorChoice.unitCost q a * C
        ≤ p * C :=
      mul_le_mul_of_nonneg_right hfloor hCpos.le
    nlinarith [mul_lt_mul_of_pos_right hγ1 hY]
  refine ⟨ComputeAugmentedProduction.wageC A α γ K L C,
    ComputeAugmentedProduction.rentC A α γ K L C,
    (ComputeAugmentedProduction.Y A α γ K L C
      - JointComputeFactorChoice.unitCost q a * C) / 2,
    (ComputeAugmentedProduction.Y A α γ K L C
      - JointComputeFactorChoice.unitCost q a * C) / 2,
    p * C, ⟨⟨by linarith, by linarith, ?_⟩, rfl, rfl, hp, rfl,
      rfl, hx, hxsum⟩, rfl, by ring⟩
  dsimp only [GoodsComputeResourceConstraint.resourceCostOf]
  ring

#print axioms EndogenousFactorPriceClearing.clearing_of_price

omit [DecidableEq J] in
/-- **Slack clearing is Stage 1174 joint clearing.** At price
equal to unit cost, a clearing here satisfies Stage 1174
`JointClearing` field by field, and Stage 1174
`joint_clearing_consistent` gives its identities unchanged:
Euler exhaustion, factor incomes exhausting net output, spending
at compute's share, the split dividing factor incomes, and the
input bill equal to household spending. -/
theorem slack_clearing_joint (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ) (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG
      Mh x)
    (hp : p = JointComputeFactorChoice.unitCost q a) :
    JointGoodsLabourComputeClearing.JointClearing
        A α γ K L C w r p cons invG Mh q a ∧
      w * L + r * K + p * C
        = ComputeAugmentedProduction.Y A α γ K L C ∧
      Mh = γ * ComputeAugmentedProduction.Y A α γ K L C ∧
      cons + invG = w * L + r * K := by
  have hjoint : JointGoodsLabourComputeClearing.JointClearing
      A α γ K L C w r p cons invG Mh q a :=
    ⟨h.goods, h.labour, h.capital, hp, h.household,
      h.firm_optimal⟩
  have hid := JointGoodsLabourComputeClearing.joint_clearing_consistent (κ := κ) A α γ K L C w r p cons
    invG Mh q a hA hK hL hγ hγ1 h.price_pos hjoint
  exact ⟨hjoint, hid.1, hid.2.2.1, hid.2.2.2.1⟩

#print axioms EndogenousFactorPriceClearing.slack_clearing_joint

/-- **Headline: prices and clearing derived from primitives.**
Given productivity, shares, factor quantities, input prices and
requirements with positive unit cost, and non-negative operator
capacities of positive total, there exist wage, rent, compute
price, quantity, split, household spending and a supply selection
clearing goods, labour and compute — slack at the unit-cost pin
with Stage 1174 joint clearing when firm demand at unit cost
fits capacity, binding at the unique scarcity price with full
capacity and positive rent when it does not. No price, spending
level or consistency clause is supplied; the regime is read off
supply against demand. -/
theorem endogenous_clearing_exists (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (hcap : ∀ j : J, 0 ≤ cap j)
    (hcapPos : 0 < ∑ j, cap j) :
    ∃ w r p C cons invG Mh : ℝ, ∃ x : J → ℝ,
      FactorPriceClearing A α γ K L q a cap w r p C cons invG
          Mh x ∧
        0 < C ∧
        ((p = JointComputeFactorChoice.unitCost q a ∧
            C ≤ ∑ j, cap j ∧
            JointGoodsLabourComputeClearing.JointClearing
              A α γ K L C w r p cons invG Mh q a) ∨
          (JointComputeFactorChoice.unitCost q a < p ∧
            C = ∑ j, cap j ∧ (∀ j : J, x j = cap j) ∧
            0 < (p - JointComputeFactorChoice.unitCost q a)
              * C)) := by
  by_cases hfit : FirmOptimalComputeDemand.Cstar A α γ K L
      (JointComputeFactorChoice.unitCost q a) ≤ ∑ j, cap j
  · -- Slack regime: price at unit cost, proportional fill.
    set C := FirmOptimalComputeDemand.Cstar A α γ K L
      (JointComputeFactorChoice.unitCost q a) with hCdef
    have hCpos : 0 < C :=
      FirmOptimalComputeDemand.cstar_pos A α γ K L
        (JointComputeFactorChoice.unitCost q a) hA hK hL hγ huc
    have hratio0 : 0 ≤ C / (∑ j, cap j) :=
      div_nonneg hCpos.le hcapPos.le
    have hratio1 : C / (∑ j, cap j) ≤ 1 :=
      (div_le_one hcapPos).mpr hfit
    set x : J → ℝ := fun j : J => cap j * (C / (∑ j, cap j))
      with hxdef
    have hxsum : (∑ j, x j) = C := by
      rw [hxdef]
      dsimp only
      rw [← Finset.sum_mul, mul_comm, div_mul_cancel₀ C
        hcapPos.ne']
    have hxbr : x ∈ OperatorBestResponseCorrespondence.supplyBR
        q (fun _ => a) cap
        (JointComputeFactorChoice.unitCost q a) := by
      refine (OperatorBestResponseCorrespondence.supplyBR_characterisation (J := J) (ι := κ) q
        (fun _ => a) cap
        (JointComputeFactorChoice.unitCost q a) x).mpr
        ⟨fun j => ⟨mul_nonneg (hcap j) hratio0, ?_⟩,
          fun j => ⟨fun hlt => absurd hlt (lt_irrefl _),
            fun hlt => absurd hlt (lt_irrefl _)⟩⟩
      calc x j = cap j * (C / (∑ j, cap j)) := rfl
        _ ≤ cap j * 1 :=
          mul_le_mul_of_nonneg_left hratio1 (hcap j)
        _ = cap j := mul_one _
    obtain ⟨w, r, cons, invG, Mh, hclear, -, -⟩ :=
      clearing_of_price A α γ K L q a cap
        (JointComputeFactorChoice.unitCost q a) x hA hK hL hγ hγ1
        huc le_rfl hxbr hxsum
    refine ⟨w, r, JointComputeFactorChoice.unitCost q a, C, cons,
      invG, Mh, x, hclear, hCpos, Or.inl ⟨rfl, hfit, ?_⟩⟩
    exact (slack_clearing_joint A α γ K L q a cap w r
      (JointComputeFactorChoice.unitCost q a) C cons invG Mh x
      hA hK hL hγ hγ1 hclear rfl).1
  · -- Binding regime: the scarcity price, full capacity.
    push Not at hfit
    obtain ⟨p, ⟨hp_gt, hp_eq⟩, -⟩ :=
      scarcity_price_exists A α γ K L q a cap hA hK hL hγ hγ1 huc
        hcapPos hfit
    have hp : 0 < p := lt_trans huc hp_gt
    have hxbr : cap ∈ OperatorBestResponseCorrespondence.supplyBR
        q (fun _ => a) cap p := by
      refine (OperatorBestResponseCorrespondence.supplyBR_characterisation (J := J) (ι := κ) q
        (fun _ => a) cap p cap).mpr
        ⟨fun j => ⟨hcap j, le_rfl⟩,
          fun j => ⟨fun _ => rfl, fun hlt => ?_⟩⟩
      exact absurd (lt_trans hp_gt hlt) (lt_irrefl _)
    obtain ⟨w, r, cons, invG, Mh, hclear, -, -⟩ :=
      clearing_of_price A α γ K L q a cap p cap hA hK hL hγ hγ1
        hp hp_gt.le hxbr hp_eq.symm
    refine ⟨w, r, p,
      FirmOptimalComputeDemand.Cstar A α γ K L p, cons, invG, Mh,
      cap, hclear,
      FirmOptimalComputeDemand.cstar_pos A α γ K L p hA hK hL hγ
        hp,
      Or.inr ⟨hp_gt, hp_eq, fun j => rfl, ?_⟩⟩
    exact mul_pos (by linarith)
      (FirmOptimalComputeDemand.cstar_pos A α γ K L p hA hK hL hγ
        hp)

#print axioms EndogenousFactorPriceClearing.endogenous_clearing_exists

/-- **Stage 1079 instance.** Network prices exist at a supplied
markup and supplied wage: Stage 1079 `network_equilibrium`,
cited. The wage and markup are inputs there; deriving the wage
from primitives is what `wageC` does in the clearing above, and
the next theorem records the gap exactly. -/
theorem network_instance (A : G → G → ℝ)
    (hA : ∀ g j : G, 0 ≤ A g j)
    (hP : SelfReproduction.Productive A) (π : ℝ) (hπ : 0 ≤ π)
    (hPπ : SelfReproduction.Productive
      (fun j g : G => (1 + π) * A g j))
    (w : ℝ) (hw : 0 ≤ w) (l : G → ℝ) (hl : ∀ j : G, 0 ≤ l j)
    (c : G → ℝ) (hc : ∀ g : G, 0 ≤ c g) :
    ∃ p : G → ℝ, (∀ j : G, 0 ≤ p j) ∧
      ∀ j : G, p j = (1 + π) * SelfReproduction.vecMul p A j
        + w * l j :=
  (IntegratedNetwork.network_equilibrium (G := G) (A := A)
    (π := π) (w := w) (l := l) (c := c) hA hP hπ hPπ hw hl
    hc).2

#print axioms EndogenousFactorPriceClearing.network_instance

/-- **NEGATIVE: Stage 1079 prices are not pinned by
technology.** A price vector solving the network price equation
at wage `w` doubles to a solution at wage `2 * w`, at unchanged
technology, labour requirements and markup; at any sector with
non-zero price the two solutions differ. Until the wage is
derived — here, `wageC` at the clearing quantity — network price
formation has a free scale supplied from outside. -/
theorem network_price_not_pinned_by_technology (A : G → G → ℝ)
    (π w : ℝ) (l p : G → ℝ)
    (hp : ∀ j : G, p j = (1 + π) * SelfReproduction.vecMul p A j
      + w * l j)
    (j0 : G) (hj0 : p j0 ≠ 0) :
    (∀ j : G, (fun k : G => 2 * p k) j
        = (1 + π) * SelfReproduction.vecMul
            (fun k : G => 2 * p k) A j + (2 * w) * l j) ∧
      (fun k : G => 2 * p k) j0 ≠ p j0 := by
  refine ⟨fun j => ?_, by dsimp only; intro h; apply hj0; linarith⟩
  have hvec : SelfReproduction.vecMul (fun k : G => 2 * p k) A j
      = 2 * SelfReproduction.vecMul p A j := by
    unfold SelfReproduction.vecMul
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  dsimp only
  rw [hvec, hp j]
  ring

#print axioms EndogenousFactorPriceClearing.network_price_not_pinned_by_technology

/-- The witness unit cost: one input, unit price, unit
requirement. -/
theorem witness_unit_cost :
    JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
  simp [JointComputeFactorChoice.unitCost]

#print axioms EndogenousFactorPriceClearing.witness_unit_cost

/-- **Non-vacuity witness, binding regime.** `A = 2`,
`α = 1 / 4`, `γ = 1 / 2`, `K = L = 1`, unit cost `1`, one
operator of capacity `1 / 4`: price `2` strictly above unit
cost, quantity `1 / 4` at full capacity, wage and rent `1 / 4`,
output `1`, household spending `1 / 2`, consumption `1 / 2`,
goods investment `1 / 4`, rent `1 / 4`. Firm demand at unit cost
would be `1`, four times capacity, so the scarcity price is the
price that occurs; the slack pin does not clear this economy. -/
theorem witness_clearing :
    FactorPriceClearing 2 (1 / 4) (1 / 2) 1 1
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 / 4 : ℝ))
        (1 / 4) (1 / 4) 2 (1 / 4) (1 / 2) (1 / 4) (1 / 2)
        (fun _ : Fin 1 => (1 / 4 : ℝ)) ∧
      (1 : ℝ) < 2 ∧
      (2 - JointComputeFactorChoice.unitCost
          (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ))) * (1 / 4) = 1 / 4 ∧
      ComputeAugmentedProduction.Y 2 (1 / 4) (1 / 2) 1 1
          (1 / 4) = 1 ∧
      FirmOptimalComputeDemand.Cstar 2 (1 / 4) (1 / 2) 1 1 1
        = 1 := by
  have hsqrt : (1 / 4 : ℝ) ^ ((1 / 2 : ℝ)) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by
      norm_num, Real.sqrt_sq (by norm_num)]
  have hY : ComputeAugmentedProduction.Y 2 (1 / 4) (1 / 2) 1 1
      (1 / 4) = 1 := by
    unfold ComputeAugmentedProduction.Y
    simp only [Real.one_rpow]
    rw [hsqrt]
    norm_num
  have hCstar2 : FirmOptimalComputeDemand.Cstar 2 (1 / 4) (1 / 2)
      1 1 2 = 1 / 4 := by
    unfold FirmOptimalComputeDemand.Cstar
      FirmOptimalComputeDemand.base
    simp only [Real.one_rpow]
    rw [show (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hCstar1 : FirmOptimalComputeDemand.Cstar 2 (1 / 4) (1 / 2)
      1 1 1 = 1 := by
    unfold FirmOptimalComputeDemand.Cstar
      FirmOptimalComputeDemand.base
    simp only [Real.one_rpow]
    rw [show (1 : ℝ) / (1 - 1 / 2) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hwage : ComputeAugmentedProduction.wageC 2 (1 / 4) (1 / 2)
      1 1 (1 / 4) = 1 / 4 := by
    unfold ComputeAugmentedProduction.wageC
    simp only [Real.one_rpow]
    rw [hsqrt]
    norm_num
  have hrent : ComputeAugmentedProduction.rentC 2 (1 / 4) (1 / 2)
      1 1 (1 / 4) = 1 / 4 := by
    unfold ComputeAugmentedProduction.rentC
    simp only [Real.one_rpow]
    rw [hsqrt]
    norm_num
  refine ⟨⟨⟨by norm_num, by norm_num, ?_⟩, hwage.symm,
    hrent.symm, by norm_num, hCstar2.symm, by norm_num, ?_, ?_⟩,
    by norm_num, by rw [witness_unit_cost]; norm_num, hY,
    hCstar1⟩
  · dsimp only [GoodsComputeResourceConstraint.resourceCostOf]
    rw [witness_unit_cost, hY]
    norm_num
  · refine (OperatorBestResponseCorrespondence.supplyBR_characterisation (J := Fin 1) (ι := Fin 1)
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ => fun _ : Fin 1 =>
        (1 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ)) 2
      (fun _ : Fin 1 => (1 / 4 : ℝ))).mpr
      ⟨fun j => ⟨by norm_num, le_refl _⟩, fun j => ⟨fun _ => rfl,
        fun hlt => ?_⟩⟩
    simp only [HeterogeneousComputeOperators.unitCostOp] at hlt
    rw [witness_unit_cost] at hlt
    norm_num at hlt
  · simp

#print axioms EndogenousFactorPriceClearing.witness_clearing

/-- **Headline witness, two operators.** Applying
`endogenous_clearing_exists` at capacities `1 / 4` and `1 / 2`
gives a clearing tuple with positive quantity. The price is at
unit cost `1` in the slack case. It is above `1` in the binding
case. -/
theorem endogenous_clearing_exists_witness :
    ∃ w r p C cons invG Mh : ℝ, ∃ x : Fin 2 → ℝ,
      FactorPriceClearing 2 (1 / 4) (1 / 2) 1 1
          (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ))
          (fun j : Fin 2 => if j = 0 then (1 / 4 : ℝ)
            else 1 / 2)
          w r p C cons invG Mh x ∧
        0 < C ∧ (p = 1 ∨ 1 < p) := by
  obtain ⟨w, r, p, C, cons, invG, Mh, x, hclear, hC, hor⟩ :=
    endogenous_clearing_exists 2 (1 / 4) (1 / 2) 1 1
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
      (fun j : Fin 2 => if j = 0 then (1 / 4 : ℝ) else 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (by rw [witness_unit_cost]; norm_num)
      (fun j => by fin_cases j <;> norm_num)
      (by rw [Fin.sum_univ_two]; norm_num)
  refine ⟨w, r, p, C, cons, invG, Mh, x, hclear, hC, ?_⟩
  rcases hor with ⟨hp, -, -⟩ | ⟨hp, -, -, -⟩
  · exact Or.inl (by rw [hp, witness_unit_cost])
  · exact Or.inr (by rwa [witness_unit_cost] at hp)

#print axioms
  EndogenousFactorPriceClearing.endogenous_clearing_exists_witness

end EndogenousFactorPriceClearing

end
