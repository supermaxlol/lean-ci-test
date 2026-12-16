/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousFactorPriceClearing
import EndogenousPriceDiscovery

/-!
# Endogenous price clearing, joint (Stage 1643)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1643:
`EndogenousPriceClearingJoint`. Separate draft; not integrated into
the formal library and not published. Classified COMPOSE by the
overlap audit: goods, labour, capital-service and claim prices
clearing simultaneously at one tuple is the new joint statement,
beyond the unit-cost price pin. This file defines no price, market
or clearing object. The headline composes, inside its proof,
`JointGoodsLabourComputeClearing.joint_clearing_consistent`
(Stage 1174, in the slack regime),
`EndogenousFactorPriceClearing.clearing_price_unique` (Stage 1320,
uniqueness of the capital-service price, quantity and household
spending at fixed primitives) and
`EndogenousPriceDiscovery.clearing_existence_uniqueness`
(Stage 1388, the claim price), together with the Stage 1320
`clearing_identities` and `clearing_regimes` at the same tuple.
The claim leg is tied to the tuple, not placed beside it: the
supplied identification `clearingQty m = invG` makes the claim
market clear exactly the goods-investment quantity of the clearing
tuple, so claim demand and claim supply at the formed claim price
both equal `invG`.

**Pin boundary.** In the slack regime the capital-service price is
the unit-cost pin `p = unitCost q a`, Stage 1174 `JointClearing`
holds, and no price formation beyond the pin is claimed there.
Price formation beyond the pin is exactly the binding regime:
`unitCost q a < p`, every operator at capacity, quantity equal to
total capacity and strictly positive rent. The NEGATIVE proves the
pin does not clear a binding tuple and no second clearing price
exists at the same primitives, using
`JointGoodsLabourComputeClearing.price_unique_slack` (Stage 1174)
and `EndogenousFactorPriceClearing.clearing_price_unique`
(Stage 1320). Claiming genuine price formation from the slack pin
alone would overclaim; this file does not.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives `A`, `α`, `γ`, factor quantities `K`, `L`, input prices `q`, common requirements `a`, capacities `cap`, positivity and `0 < unitCost q a` | Supplied; labour supply `L` is fixed, chosen labour is not claimed; operator technology is identical, input prices are not derived |
| Clearing tuple `w r p C cons invG Mh x` with `FactorPriceClearing` | Supplied hypothesis `h`; its construction from primitives is Stage 1320 `endogenous_clearing_exists`, not reproved here |
| Claim schedules `m`, positive demand/supply slopes, price and quantity positivity thresholds | Supplied (Stage 1388 `PriceMarket` fields and hypotheses) |
| Identification `clearingQty m = invG`: claims clear the goods-investment quantity | Supplied hypothesis `hclaimQty`; deriving it from derived saving and issuance is Stages 1638/1646, not here |
| Wage `w = wageC …`, rent `r = rentC …`, both positive; goods exhaustion `cons + invG + resourceCostOf q a C = Y …` | Derived (tuple fields and Stage 1320 `clearing_identities`) |
| Euler exhaustion, household spending `Mh = γ * Y …`, split `cons + invG = w * L + r * K + (p - unitCost q a) * C`, marginal product `rC … = p` | Derived (Stage 1320 `clearing_identities`); spending is pinned, not supplied |
| Slack-or-binding regime; in slack, Stage 1174 `JointClearing`, factor incomes exhaust net output, split divides factor incomes, priced input bill equals `Mh` | Derived (Stage 1320 `clearing_regimes`; Stage 1174 `joint_clearing_consistent`) |
| Uniqueness of `p`, `C`, `Mh` against every other clearing tuple at the same primitives | Derived (Stage 1320 `clearing_price_unique`) |
| Claim excess zero at `clearingPrice m`, claim demand and supply there equal `invG`, claim price and quantity positive, no second claim clearing price | Derived (Stage 1388 `clearing_existence_uniqueness` at the supplied identification) |
| Derivation of `invG`/`Mh` from derived saving `s_t`, fractions or non-labour income; derivation of the claim identification; common fixed point | Not claimed; Stages 1631/1636/1638 and 1646 |

**NEGATIVE.** `binding_price_not_slack_pin_NEGATIVE`: at a binding
tuple, no Stage 1174 slack `JointClearing` holds at the same
coordinates and every other clearing tuple has the same price,
quantity and spending. The unit-cost pin is a regime boundary,
not a universal clearing price.

**Non-vacuity.** `witness_concrete` reuses Stage 1320
`witness_clearing`: the binding tuple at `A = 2`, `α = 1 / 4`,
`γ = 1 / 2`, `K = L = 1`, unit cost `1`, capacity `1 / 4`, price
`2`, quantity `1 / 4`, goods investment `1 / 4`, together with a
claim market whose clearing quantity is `1 / 4`, so the headline
hypotheses, including the claim identification, are inhabited at
stated numbers. The witness is binding, not the slack pin.

**Status: PARTIAL (COMPOSE).** Simultaneous clearing of the four
prices at one tuple, with the claim quantity identified with goods
investment, is proved as stated from the named base theorems. It
is not the joint fixed point: the clearing tuple and the claim
identification are supplied hypotheses, derived saving does not
yet feed `invG` inside this file, and chosen labour, heterogeneous
operator technology and derived input prices remain outside.
-/

namespace EndogenousPriceClearingJoint

/-- **Headline (COMPOSE).** At one Stage 1320 clearing tuple, goods
exhaustion, the wage and rent at marginal products, the
capital-service price at the marginal product of compute with
household spending pinned to compute's Euler share, the
slack-or-binding regime (Stage 1174 joint clearing in slack,
scarcity rent in binding), uniqueness of price, quantity and
spending, and a claim price clearing exactly the goods-investment
quantity hold simultaneously. -/
theorem endogenous_price_clearing_joint {κ J : Type*}
    [Fintype κ] [Fintype J] [DecidableEq J]
    (A α γ K L : ℝ) (q a : κ → ℝ) (cap : J → ℝ)
    (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (m : EndogenousPriceDiscovery.PriceMarket)
    (hα : 0 < α) (hαγ : α + γ < 1)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (h : EndogenousFactorPriceClearing.FactorPriceClearing
      A α γ K L q a cap w r p C cons invG Mh x)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope)
    (hclaimPrice : m.supplyBase < m.demandIntercept)
    (hclaimQtyPos : 0 < m.supplySlope * m.demandIntercept
      + m.demandSlope * m.supplyBase)
    (hclaimQty : EndogenousPriceDiscovery.clearingQty m = invG) :
    cons + invG
        + GoodsComputeResourceConstraint.resourceCostOf q a C
      = ComputeAugmentedProduction.Y A α γ K L C ∧
      w = ComputeAugmentedProduction.wageC A α γ K L C ∧
      r = ComputeAugmentedProduction.rentC A α γ K L C ∧
      0 < w ∧ 0 < r ∧
      w * L + r * K + p * C
        = ComputeAugmentedProduction.Y A α γ K L C ∧
      Mh = γ * ComputeAugmentedProduction.Y A α γ K L C ∧
      cons + invG = w * L + r * K
        + (p - JointComputeFactorChoice.unitCost q a) * C ∧
      ComputeAugmentedProduction.rC A α γ K L C = p ∧
      ((p = JointComputeFactorChoice.unitCost q a ∧
          C ≤ ∑ j, cap j ∧
          JointGoodsLabourComputeClearing.JointClearing
            A α γ K L C w r p cons invG Mh q a ∧
          w * L + r * K
            = GoodsComputeResourceConstraint.netOutput
                A α γ K L C q a ∧
          cons + invG = w * L + r * K ∧
          NetOutputAfterComputeCosts.inputDiversion q a C = Mh) ∨
        (JointComputeFactorChoice.unitCost q a < p ∧
          (∀ j : J, x j = cap j) ∧ C = ∑ j, cap j ∧
          0 < (p - JointComputeFactorChoice.unitCost q a) * C)) ∧
      (∀ (w' r' p' C' cons' invG' Mh' : ℝ) (x' : J → ℝ),
        EndogenousFactorPriceClearing.FactorPriceClearing
            A α γ K L q a cap w' r' p' C' cons' invG' Mh' x' →
          p = p' ∧ C = C' ∧ Mh = Mh') ∧
      EndogenousPriceDiscovery.excess m
          (EndogenousPriceDiscovery.clearingPrice m) = 0 ∧
      EndogenousPriceDiscovery.demand m
          (EndogenousPriceDiscovery.clearingPrice m) = invG ∧
      EndogenousPriceDiscovery.supply m
          (EndogenousPriceDiscovery.clearingPrice m) = invG ∧
      (∀ pc : ℝ, EndogenousPriceDiscovery.excess m pc = 0 →
        pc = EndogenousPriceDiscovery.clearingPrice m) ∧
      0 < EndogenousPriceDiscovery.clearingPrice m ∧
      0 < EndogenousPriceDiscovery.clearingQty m := by
  obtain ⟨heuler, hMh, hsplit, hmarginal, hwpos, hrpos⟩ :=
    EndogenousFactorPriceClearing.clearing_identities
      A α γ K L q a cap w r p C cons invG Mh x
      hα hαγ hA hK hL hγ hγ1 h
  have hregime :=
    EndogenousFactorPriceClearing.clearing_regimes
      A α γ K L q a cap w r p C cons invG Mh x hA hK hL hγ h
  obtain ⟨hexcess, hdemand, hsupply, hclaimUnique,
    hclaimPriceIff, hclaimQtyIff⟩ :=
    EndogenousPriceDiscovery.clearing_existence_uniqueness m hb hd
  refine ⟨h.goods.exhausts, h.labour, h.capital, hwpos, hrpos,
    heuler, hMh, hsplit, hmarginal, ?_, ?_, hexcess,
    by rw [← hclaimQty]; exact hdemand,
    by rw [← hclaimQty]; exact hsupply, hclaimUnique,
    hclaimPriceIff.mpr hclaimPrice,
    hclaimQtyIff.mpr hclaimQtyPos⟩
  · rcases hregime with ⟨hp_eq, -, hCle⟩ | hbinding
    · have hjoint :
          JointGoodsLabourComputeClearing.JointClearing
            A α γ K L C w r p cons invG Mh q a :=
        ⟨h.goods, h.labour, h.capital, hp_eq, h.household,
          h.firm_optimal⟩
      obtain ⟨-, hnet, -, hsplitSlack, hbill⟩ :=
        JointGoodsLabourComputeClearing.joint_clearing_consistent
          (κ := κ) A α γ K L C w r p cons invG Mh q a
          hA hK hL hγ hγ1 h.price_pos hjoint
      exact Or.inl ⟨hp_eq, hCle, hjoint, hnet, hsplitSlack, hbill⟩
    · exact Or.inr hbinding
  · intro w' r' p' C' cons' invG' Mh' x' h'
    exact EndogenousFactorPriceClearing.clearing_price_unique
      A α γ K L q a cap w r p C cons invG Mh x
      w' r' p' C' cons' invG' Mh' x'
      hA hK hL hγ hγ1 huc h h'

/-- **NEGATIVE.** A binding tuple is not cleared by the slack
unit-cost pin: Stage 1174 `JointClearing` at the same coordinates
would force the price to unit cost, contradicting binding, and
every other clearing tuple at the same primitives has the same
price, quantity and household spending. -/
theorem binding_price_not_slack_pin_NEGATIVE {κ J : Type*}
    [Fintype κ] [Fintype J] [DecidableEq J]
    (A α γ K L : ℝ) (q a : κ → ℝ) (cap : J → ℝ)
    (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L)
    (hγ : 0 < γ) (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (h : EndogenousFactorPriceClearing.FactorPriceClearing
      A α γ K L q a cap w r p C cons invG Mh x)
    (hbinding : JointComputeFactorChoice.unitCost q a < p) :
    ¬ JointGoodsLabourComputeClearing.JointClearing
        A α γ K L C w r p cons invG Mh q a ∧
      ∀ (w' r' p' C' cons' invG' Mh' : ℝ) (x' : J → ℝ),
        EndogenousFactorPriceClearing.FactorPriceClearing
            A α γ K L q a cap w' r' p' C' cons' invG' Mh' x' →
          p = p' ∧ C = C' ∧ Mh = Mh' := by
  refine ⟨fun hjoint => ?_, fun w' r' p' C' cons' invG' Mh' x' h' =>
    EndogenousFactorPriceClearing.clearing_price_unique
      A α γ K L q a cap w r p C cons invG Mh x
      w' r' p' C' cons' invG' Mh' x'
      hA hK hL hγ hγ1 huc h h'⟩
  have hp_eq :=
    JointGoodsLabourComputeClearing.price_unique_slack
      A α γ K L C w r p cons invG Mh q a hjoint
  linarith

/-- **Non-vacuity witness.** Stage 1320 `witness_clearing` inhabits
the binding clearing tuple at price `2` with goods investment
`1 / 4`, and the exhibited claim market has positive slopes,
positive clearing price and quantity thresholds, and clearing
quantity `1 / 4`, so the claim identification holds there. -/
theorem witness_concrete :
    ∃ m : EndogenousPriceDiscovery.PriceMarket,
      0 < m.demandSlope ∧ 0 < m.supplySlope ∧
      m.supplyBase < m.demandIntercept ∧
      0 < m.supplySlope * m.demandIntercept
        + m.demandSlope * m.supplyBase ∧
      EndogenousPriceDiscovery.clearingQty m = 1 / 4 ∧
      EndogenousFactorPriceClearing.FactorPriceClearing
        2 (1 / 4) (1 / 2) 1 1
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 / 4 : ℝ))
        (1 / 4) (1 / 4) 2 (1 / 4) (1 / 2) (1 / 4) (1 / 2)
        (fun _ : Fin 1 => (1 / 4 : ℝ)) ∧
      0 < JointComputeFactorChoice.unitCost
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) := by
  refine ⟨⟨1 / 2, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩,
    by show (0 : ℝ) < 1; norm_num,
    by show (0 : ℝ) < 1; norm_num,
    by show (0 : ℝ) < 1 / 2; norm_num,
    by show (0 : ℝ) < 1 * (1 / 2) + 1 * 0; norm_num,
    by norm_num [EndogenousPriceDiscovery.clearingQty],
    EndogenousFactorPriceClearing.witness_clearing.1, ?_⟩
  rw [EndogenousFactorPriceClearing.witness_unit_cost]
  norm_num

end EndogenousPriceClearingJoint

#print axioms EndogenousPriceClearingJoint.endogenous_price_clearing_joint
#print axioms EndogenousPriceClearingJoint.binding_price_not_slack_pin_NEGATIVE
#print axioms EndogenousPriceClearingJoint.witness_concrete
