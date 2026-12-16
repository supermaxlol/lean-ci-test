/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousFactorPriceClearing
import CRRAMultiplicity
import EndogenousPriceDiscovery

/-!
# Price gate (Stage 1696, Gate M48)

Roadmap closure 1667--1696, Milestone 48, Stage 1696: `PriceGate`.
Separate draft; not integrated and not published. Classified
COMPOSE by the overlap audit; sibling drafts 1687--1695 are not
imported, so the gate restates their conclusions from the
published base with the supplied-vs-derived table updated leg by
leg and the residuals inside the statement.

**Results.** `m48_gate_PARTIAL`: general clearing price exists
from primitives with floor, exclusive slack/binding regime,
identities and uniqueness (Stage 1320 composed); scalar price
discovery's clearing price is the unique fixed point at nonzero
speed (Stage 1388 composed); scalar multiplicity zeros exist with
positive goods excess, so they are not equilibria (Stage 1283
composed).

**Built on.** Stage 1320 `endogenous_clearing_exists`,
`clearing_price_floor`, `clearing_regimes`, `clearing_identities`,
`clearing_price_unique`; Stage 1388
`clearing_existence_uniqueness`; Stage 1283 `multiplicity_exhibit`,
`walras_gap`, all composed in proof.

**Supplied vs derived (Gate M48 table).**

| Object | Status after M48 |
| --- | --- |
| Compute price | Derived general: pin slack, unique scarcity price binding (1687/1688/1693) |
| Factor prices, derived incomes, Walras split | Derived at clearing (1689/1692) |
| Scalar discovery fixed point | Derived; convergence speed-conditional (1690) |
| Multiplicity | Zeros only, Walras gap; equilibrium multiplicity open (1691) |
| Ownership price level `par.ph` | Supplied; yield/valuation derived (1694) |
| Binding price inside Stage 1656 tuple | Not identified (1695 residual) |
| Compute-market discovery dynamics | Not claimed |

**NEGATIVE.** `gate_residuals_NEGATIVE`: pin not general (binding
witness), zeros not equilibria (goods excess positive), in one
statement.

**Non-vacuity.** `witness_concrete`: binding clearing and scalar
discovery witness numbers.

**Status: PARTIAL (COMPOSE, Gate M48 conditional).** The price leg
of Stage 1656 is closed at clearing-theorem level: general price,
regime partition, derived incomes, uniqueness. Remaining supplied
or open: ownership price level, tuple identification of binding
price, equilibrium multiplicity, compute-market dynamics.

**Not claimed.** Unconditional joint fixed point with binding
price inside the tuple.
-/

namespace PriceGate

open EndogenousFactorPriceClearing

variable {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]

/-- **Gate headline (COMPOSE, PARTIAL).** General price leg,
discovery fixed-point leg, multiplicity-boundary leg. -/
theorem m48_gate_PARTIAL (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ)
    (hα : 0 < α) (hαγ : α + γ < 1) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (hcap : ∀ j : J, 0 ≤ cap j)
    (hcapPos : 0 < ∑ j, cap j)
    (m : EndogenousPriceDiscovery.PriceMarket)
    (hb : 0 < m.demandSlope) (hd : 0 < m.supplySlope)
    (hk : m.adjustmentSpeed ≠ 0) :
    (∃ w r p C cons invG Mh : ℝ, ∃ x : J → ℝ,
      FactorPriceClearing A α γ K L q a cap w r p C cons invG Mh x ∧
      JointComputeFactorChoice.unitCost q a ≤ p ∧
      ((p = JointComputeFactorChoice.unitCost q a ∧
          (p - JointComputeFactorChoice.unitCost q a) * C = 0 ∧
          C ≤ ∑ j, cap j) ∨
        (JointComputeFactorChoice.unitCost q a < p ∧
          (∀ j : J, x j = cap j) ∧ C = ∑ j, cap j ∧
          0 < (p - JointComputeFactorChoice.unitCost q a) * C)) ∧
      cons + invG = w * L + r * K
          + (p - JointComputeFactorChoice.unitCost q a) * C ∧
      ∀ w' r' p' C' cons' invG' Mh' : ℝ, ∀ x' : J → ℝ,
        FactorPriceClearing A α γ K L q a cap w' r' p' C' cons'
            invG' Mh' x' →
        p = p' ∧ C = C' ∧ Mh = Mh') ∧
    (∀ p : ℝ, EndogenousPriceDiscovery.nextPrice m p = p ↔
      p = EndogenousPriceDiscovery.clearingPrice m) ∧
    (∃ p₁ p₂ : ℝ, 0 < p₁ ∧ 0 < p₂ ∧ p₁ ≠ p₂ ∧
      CRRAMultiplicity.exhibitExcess p₁ = 0 ∧
      CRRAMultiplicity.exhibitExcess p₂ = 0 ∧
      0 < CRRAMultiplicity.goodsExcess p₁ ∧
      0 < CRRAMultiplicity.goodsExcess p₂) := by
  obtain ⟨w, r, p, C, cons, invG, Mh, x, hclear, -, -⟩ :=
    endogenous_clearing_exists A α γ K L q a cap hA hK hL hγ hγ1
      huc hcap hcapPos
  obtain ⟨-, -, hsplit, -, -, -⟩ :=
    clearing_identities A α γ K L q a cap w r p C cons invG Mh x
      hα hαγ hA hK hL hγ hγ1 hclear
  obtain ⟨hexcess, -, -, huniq, -, -⟩ :=
    EndogenousPriceDiscovery.clearing_existence_uniqueness m hb hd
  obtain ⟨p₁, p₂, hp₁, hp₂, hne, h₁, h₂, -, -, -, -, -⟩ :=
    CRRAMultiplicity.multiplicity_exhibit
  refine ⟨⟨w, r, p, C, cons, invG, Mh, x, hclear,
    clearing_price_floor A α γ K L q a cap w r p C cons invG Mh x
      hA hK hL hγ hclear,
    clearing_regimes A α γ K L q a cap w r p C cons invG Mh x
      hA hK hL hγ hclear, hsplit,
    fun w' r' p' C' cons' invG' Mh' x' h' =>
      clearing_price_unique A α γ K L q a cap w r p C cons invG Mh x
        w' r' p' C' cons' invG' Mh' x' hA hK hL hγ hγ1 huc hclear h'⟩,
    fun p => ?_,
    p₁, p₂, hp₁, hp₂, hne, h₁, h₂,
    (CRRAMultiplicity.walras_gap hp₁ h₁).2,
    (CRRAMultiplicity.walras_gap hp₂ h₂).2⟩
  unfold EndogenousPriceDiscovery.nextPrice
  constructor
  · intro hfix
    have hex : EndogenousPriceDiscovery.excess m p = 0 := by
      have hzero : m.adjustmentSpeed
          * EndogenousPriceDiscovery.excess m p = 0 := by
        linarith [hfix]
      exact (mul_eq_zero.mp hzero).resolve_left hk
    exact huniq p hex
  · intro hp
    rw [hp, hexcess, mul_zero, add_zero]

/-- **NEGATIVE.** Gate residuals: pin not general; zeros not
equilibria. -/
theorem gate_residuals_NEGATIVE :
    JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) < 2 ∧
    ∀ p : ℝ, 0 < p → CRRAMultiplicity.exhibitExcess p = 0 →
      CRRAMultiplicity.goodsExcess p ≠ 0 := by
  refine ⟨by rw [witness_unit_cost]; norm_num, fun p hp h =>
    ne_of_gt (CRRAMultiplicity.walras_gap hp h).2⟩

/-- **Non-vacuity witness.** Binding clearing; discovery witness
clearing price `20`. -/
theorem witness_concrete :
    FactorPriceClearing 2 (1 / 4) (1 / 2) 1 1
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 / 4 : ℝ))
        (1 / 4) (1 / 4) 2 (1 / 4) (1 / 2) (1 / 4) (1 / 2)
        (fun _ : Fin 1 => (1 / 4 : ℝ)) ∧
      EndogenousPriceDiscovery.clearingPrice
        EndogenousPriceDiscovery.witnessMarket = 20 :=
  ⟨witness_clearing.1,
    EndogenousPriceDiscovery.witness_concrete.1⟩

end PriceGate

#print axioms PriceGate.m48_gate_PARTIAL
#print axioms PriceGate.gate_residuals_NEGATIVE
#print axioms PriceGate.witness_concrete
