/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousFactorPriceClearing

/-!
# Compute price general (Stage 1693)

Roadmap closure 1667--1696, Milestone 48, Stage 1693:
`ComputePriceGeneral`. Separate draft; not integrated and not
published. Classified COMPOSE by the overlap audit. The Stage 1656
price leg is the unit-cost pin. Stage 1320 proves the general
compute price: floor at unit cost, slack pin or unique scarcity
price above it rationing demand to capacity. This stage states
that as the general price theorem replacing the pin.

**Results.** `compute_price_general`: a clearing price exists, is
unique, lies at or above unit cost, and is either the pin (slack)
or strictly above it with quantity at total capacity (binding).
`scarcity_price_unique`: when demand at unit cost exceeds
capacity, exactly one price above unit cost equates demand to
capacity (Stage 1320 `scarcity_price_exists` composed).

**Built on.** Stage 1320 `endogenous_clearing_exists`,
`clearing_price_floor`, `clearing_regimes`,
`clearing_price_unique`, `scarcity_price_exists`,
`witness_clearing`, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives, capacities, positivity | Supplied |
| Clearing price, its floor, regime, uniqueness | Derived |
| Scarcity price under binding demand | Derived, unique |
| Price at a Stage 1321 tuple date in binding | Not identified here; Stage 1695 |
| Price dynamics / discovery in compute market | Not claimed (1690 is scalar) |

**NEGATIVE.** `pin_not_general_NEGATIVE`: binding witness price
`2` strictly above unit cost `1`; the pin is not the general
price.

**Non-vacuity.** `witness_concrete`: binding witness clearing with
quantity at capacity `1 / 4`.

**Status: PROVED (COMPOSE).** The compute price is general:
pin in slack, unique scarcity price in binding. The Stage 1656
unit-cost-pin residual is closed at the level of the clearing
theorem; identification with tuple dates remains Stage 1695's
named join.

**Not claimed.** That every Stage 1321 date is slack, or a price
path.
-/

namespace ComputePriceGeneral

open EndogenousFactorPriceClearing

variable {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]

/-- **Headline (COMPOSE).** General compute price: exists, unique,
floored at unit cost, pin or scarcity price. -/
theorem compute_price_general (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (hcap : ∀ j : J, 0 ≤ cap j)
    (hcapPos : 0 < ∑ j, cap j) :
    ∃ p C : ℝ, JointComputeFactorChoice.unitCost q a ≤ p ∧
      ((p = JointComputeFactorChoice.unitCost q a ∧ C ≤ ∑ j, cap j) ∨
        (JointComputeFactorChoice.unitCost q a < p ∧
          C = ∑ j, cap j)) ∧
      ∀ p' C' : ℝ,
        (∃ w' r' cons' invG' Mh' : ℝ, ∃ x' : J → ℝ,
          FactorPriceClearing A α γ K L q a cap w' r' p' C' cons'
            invG' Mh' x') →
        p = p' ∧ C = C' := by
  obtain ⟨w, r, p, C, cons, invG, Mh, x, hclear, -, -⟩ :=
    endogenous_clearing_exists A α γ K L q a cap hA hK hL hγ hγ1
      huc hcap hcapPos
  have hfloor := clearing_price_floor A α γ K L q a cap w r p C cons
    invG Mh x hA hK hL hγ hclear
  have hregime := clearing_regimes A α γ K L q a cap w r p C cons
    invG Mh x hA hK hL hγ hclear
  refine ⟨p, C, hfloor, ?_, fun p' C' ⟨w', r', cons', invG', Mh',
    x', h'⟩ => ?_⟩
  · rcases hregime with ⟨hp, -, hCle⟩ | ⟨hp, -, hCeq, -⟩
    · exact Or.inl ⟨hp, hCle⟩
    · exact Or.inr ⟨hp, hCeq⟩
  · obtain ⟨hp, hC, -⟩ := clearing_price_unique A α γ K L q a cap
      w r p C cons invG Mh x w' r' p' C' cons' invG' Mh' x'
      hA hK hL hγ hγ1 huc hclear h'
    exact ⟨hp, hC⟩

omit [DecidableEq J] in
/-- **Scarcity price, unique** (Stage 1320 composed). -/
theorem scarcity_price_unique (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (hcap : 0 < ∑ j, cap j)
    (hbind : (∑ j, cap j)
      < FirmOptimalComputeDemand.Cstar A α γ K L
          (JointComputeFactorChoice.unitCost q a)) :
    ∃! p : ℝ, JointComputeFactorChoice.unitCost q a < p ∧
      FirmOptimalComputeDemand.Cstar A α γ K L p = ∑ j, cap j :=
  scarcity_price_exists A α γ K L q a cap hA hK hL hγ hγ1 huc hcap
    hbind

/-- **NEGATIVE.** The pin is not general: binding price `2 > 1`. -/
theorem pin_not_general_NEGATIVE :
    JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) < 2 := by
  rw [witness_unit_cost]
  norm_num

/-- **Non-vacuity witness.** Binding clearing, quantity at
capacity. -/
theorem witness_concrete :
    FactorPriceClearing 2 (1 / 4) (1 / 2) 1 1
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 / 4 : ℝ))
        (1 / 4) (1 / 4) 2 (1 / 4) (1 / 2) (1 / 4) (1 / 2)
        (fun _ : Fin 1 => (1 / 4 : ℝ)) :=
  witness_clearing.1

end ComputePriceGeneral

#print axioms ComputePriceGeneral.compute_price_general
#print axioms ComputePriceGeneral.scarcity_price_unique
#print axioms ComputePriceGeneral.pin_not_general_NEGATIVE
#print axioms ComputePriceGeneral.witness_concrete
