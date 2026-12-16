/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousFactorPriceClearing
import EndogenousPriceDiscovery
import EndogenousLabourAndHours

/-!
# Clearing with derived incomes (Stage 1675)

Roadmap Closure 1667--1716, Milestone 46, Stage 1675:
`ClearingWithDerivedIncomes`. Separate draft; not integrated and
not published. Classified COMPOSE by the overlap audit.

Stage 1643 joined price clearing at one tuple; Stage 1656 left
price at the unit-cost pin with clearing selection. This stage
states clearing with household income derived: at one Stage 1320
clearing tuple in the compute economy, goods exhaustion, wage and
rent at marginal products, factor exhaustion, household spending
pinned to compute's Euler share, the slack-or-binding regime
(Stage 1174 joint clearing in slack, scarcity rent in binding),
uniqueness of price/quantity/spending, and a claim price clearing
exactly the goods-investment quantity hold simultaneously
(`clearing_identities`, `clearing_regimes`,
`clearing_price_unique`, `joint_clearing_consistent`,
`clearing_existence_uniqueness`) — and at the same state derived
dividend income aggregates to the capital share of output with
rent and wage positive (Stage 1248 `wage_rent_consistency`), so
the income feeding household spending in clearing is derived
from ownership, not supplied.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, state `s`, quantities `L, C`, factor/claim data, clearing tuple hypothesis | Supplied |
| Goods exhaustion; wage/rent at marginal products; factor exhaustion | Derived (Stage 1320) |
| Household spending `= γ * Y`; spending identity with scarcity term | Derived (Stage 1320) |
| Slack joint clearing or binding scarcity rent | Derived (Stages 1320/1174) |
| Uniqueness of price, quantity, spending | Derived (Stage 1320) |
| Claim price clearing goods-investment quantity, unique, positive | Derived (price discovery) |
| Derived dividend aggregate `= α * Y`; rent/wage positive | Derived (Stage 1248) |
| Price formation beyond unit-cost pin / marginal products | Not claimed; M48 |
| Clearing tuple existence from primitives | Not here; supplied hypothesis, M50 |

**NEGATIVE.** `binding_price_not_slack_pin_NEGATIVE`: a binding
tuple is not cleared by the slack unit-cost pin — Stage 1174
`JointClearing` at the same coordinates would force price to unit
cost, contradicting binding — and every other clearing tuple has
the same price, quantity and spending.

**Non-vacuity.** `witness_concrete`: Stage 1320
`witness_clearing` inhabits the binding tuple at price `2`, and
the exhibited claim market clears quantity `1/4` at a positive
price.

**Status: PARTIAL (COMPOSE).** Clearing holds with derived
incomes at the same tuple, in both regimes, with uniqueness.
Price formation beyond the pin and existence from primitives
remain M48/M50.
-/

namespace ClearingWithDerivedIncomes

/-- **Headline (COMPOSE, PARTIAL).** Clearing with derived
incomes: exhaustion, marginal-product factor prices, Euler
spending share, slack-or-binding regime, uniqueness, claim
clearing, and derived dividend aggregate the capital share, all
at one tuple/state. -/
theorem clearing_with_derived_incomes_PARTIAL
    {I κ J P : Type*} [Fintype I] [Fintype κ] [Fintype J]
    [DecidableEq J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (s : DynamicComputeEquilibriumState.DynamicState I P)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (hparμ : ∀ i, 0 < par.μ i)
    (hxsimplex : VotedOwnership.Simplex s.x)
    (L C : ℝ) (hK : 0 < s.K) (hL : 0 < L) (hC : 0 < C)
    (q a : κ → ℝ) (cap : J → ℝ)
    (w r p cons invG Mh : ℝ) (x : J → ℝ)
    (m : EndogenousPriceDiscovery.PriceMarket)
    (hγ1 : par.γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (h : EndogenousFactorPriceClearing.FactorPriceClearing
      par.A par.α par.γ s.K L q a cap w r p C cons invG Mh x)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope)
    (hclaimPrice : m.supplyBase < m.demandIntercept)
    (hclaimQtyPos : 0 < m.supplySlope * m.demandIntercept
      + m.demandSlope * m.supplyBase)
    (hclaimQty : EndogenousPriceDiscovery.clearingQty m = invG) :
    cons + invG
        + GoodsComputeResourceConstraint.resourceCostOf q a C
      = ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C ∧
      w = ComputeAugmentedProduction.wageC par.A par.α par.γ s.K L
        C ∧
      r = ComputeAugmentedProduction.rentC par.A par.α par.γ s.K L
        C ∧
      0 < w ∧ 0 < r ∧
      w * L + r * s.K + p * C
        = ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C ∧
      Mh = par.γ
        * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L C ∧
      cons + invG = w * L + r * s.K
        + (p - JointComputeFactorChoice.unitCost q a) * C ∧
      ((p = JointComputeFactorChoice.unitCost q a ∧
          C ≤ ∑ j, cap j ∧
          JointGoodsLabourComputeClearing.JointClearing
            par.A par.α par.γ s.K L C w r p cons invG Mh q a ∧
          cons + invG = w * L + r * s.K) ∨
        (JointComputeFactorChoice.unitCost q a < p ∧
          (∀ j : J, x j = cap j) ∧ C = ∑ j, cap j ∧
          0 < (p - JointComputeFactorChoice.unitCost q a) * C)) ∧
      (∀ (w' r' p' C' cons' invG' Mh' : ℝ) (x' : J → ℝ),
        EndogenousFactorPriceClearing.FactorPriceClearing
            par.A par.α par.γ s.K L q a cap w' r' p' C' cons' invG'
            Mh' x' →
          p = p' ∧ C = C' ∧ Mh = Mh') ∧
      EndogenousPriceDiscovery.demand m
          (EndogenousPriceDiscovery.clearingPrice m) = invG ∧
      0 < EndogenousPriceDiscovery.clearingPrice m ∧
      0 < EndogenousPriceDiscovery.clearingQty m ∧
      (∑ i, par.μ i
          * EndogenousLabourAndHours.dividendIncome par s L C i
        = par.α
            * ComputeAugmentedProduction.Y par.A par.α par.γ s.K L
                C) := by
  have hα : 0 < par.α := V.toValid.hα
  have hαγ : par.α + par.γ < 1 := V.hαγ
  have hA : 0 < par.A := V.toValid.hA
  have hγ : 0 < par.γ := V.hγ
  obtain ⟨heuler, hMh, hsplit, -, hwpos, hrpos⟩ :=
    EndogenousFactorPriceClearing.clearing_identities
      par.A par.α par.γ s.K L q a cap w r p C cons invG Mh x
      hα hαγ hA hK hL hγ hγ1 h
  have hregime :=
    EndogenousFactorPriceClearing.clearing_regimes
      par.A par.α par.γ s.K L q a cap w r p C cons invG Mh x
      hA hK hL hγ h
  obtain ⟨-, hdemand, -, -, hclaimPriceIff, hclaimQtyIff⟩ :=
    EndogenousPriceDiscovery.clearing_existence_uniqueness m hb hd
  obtain ⟨-, -, -, haggdiv⟩ :=
    EndogenousLabourAndHours.wage_rent_consistency par s C L V
      hparμ hxsimplex hK hC hL
  refine ⟨h.goods.exhausts, h.labour, h.capital, hwpos, hrpos,
    heuler, hMh, hsplit, ?_, ?_,
    by rw [← hclaimQty]; exact hdemand,
    hclaimPriceIff.mpr hclaimPrice, hclaimQtyIff.mpr hclaimQtyPos,
    haggdiv⟩
  · rcases hregime with ⟨hp_eq, -, hCle⟩ | hbinding
    · have hjoint :
          JointGoodsLabourComputeClearing.JointClearing
            par.A par.α par.γ s.K L C w r p cons invG Mh q a :=
        ⟨h.goods, h.labour, h.capital, hp_eq, h.household,
          h.firm_optimal⟩
      obtain ⟨-, -, -, hsplitSlack, -⟩ :=
        JointGoodsLabourComputeClearing.joint_clearing_consistent
          (κ := κ) par.A par.α par.γ s.K L C w r p cons invG Mh q a
          hA hK hL hγ hγ1 h.price_pos hjoint
      exact Or.inl ⟨hp_eq, hCle, hjoint, hsplitSlack⟩
    · exact Or.inr hbinding
  · intro w' r' p' C' cons' invG' Mh' x' h'
    exact EndogenousFactorPriceClearing.clearing_price_unique
      par.A par.α par.γ s.K L q a cap w r p C cons invG Mh x
      w' r' p' C' cons' invG' Mh' x'
      hA hK hL hγ hγ1 huc h h'

/-- **NEGATIVE.** A binding tuple is not cleared by the slack
unit-cost pin, and clearing price/quantity/spending are unique. -/
theorem binding_price_not_slack_pin_NEGATIVE
    {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]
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

/-- **Non-vacuity witness.** Binding clearing tuple at price `2`
with goods investment `1/4`, claim market clearing quantity
`1/4` at positive price thresholds. -/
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

end ClearingWithDerivedIncomes

#print axioms ClearingWithDerivedIncomes.clearing_with_derived_incomes_PARTIAL
#print axioms ClearingWithDerivedIncomes.binding_price_not_slack_pin_NEGATIVE
#print axioms ClearingWithDerivedIncomes.witness_concrete
