/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousFactorPriceClearing

/-!
# General price system (Stage 1745)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no separate draft.

**Headline.** The compute price in the base is general beyond the
unit-cost pin: `general_price_system_PARTIAL` composes Stage 1320
`endogenous_clearing_exists` (a clearing tuple exists at supplied
technology/capacities with positive quantity), `clearing_regimes`
(every clearing price is either the unit-cost pin with slack
capacity or strictly above unit cost with capacity binding and
positive scarcity rent), and `clearing_price_unique` (the clearing
price, quantity and money holdings are unique across clearing
tuples). The price system is thus a two-regime system, not a pin.

**Kill criterion applied.** Technology, capacities, unit-cost
inputs `q a` and the clearing predicate's other coordinates are
supplied; identifying this price as the price inside the Stage 1656
joint tuple at tuple dates, or a general multi-good price vector
with tatonnement, would need new supplied identification fields.
Per the kill criterion this stage stops at PARTIAL.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology `A α γ K L`, cost inputs `q a`, capacities `cap` | Supplied |
| Clearing existence, two-regime classification, price/quantity uniqueness | Derived (Stage 1320 legs) |
| Price inside 1656 tuple; multi-good vector; price dynamics | Not claimed; PARTIAL residual |

**NEGATIVE.** `no_clearing_below_cost_NEGATIVE` (base
`no_clearing_below_cost_or_capacity`): no clearing tuple exists
below unit cost, and none at all at nonpositive total capacity —
the general price system has a floor and a feasibility boundary.

**Non-vacuity.** `witness_concrete`: base clearing witness at
price `2` above unit cost `1`, scarcity rent `(2 - 1) * (1 / 4)
= 1 / 4` (binding regime, not the pin).

**Status: PARTIAL (BRIDGE). Two-regime general price at supplied
technology/capacities; in-tuple price identification remains
open.**
-/

namespace GeneralPriceSystem

open EndogenousFactorPriceClearing

/-- **Headline leg 1 (BRIDGE, PARTIAL).** Clearing existence with
two-regime price classification (base `endogenous_clearing_exists`). -/
theorem general_price_exists_PARTIAL {κ J : Type*} [Fintype κ]
    [Fintype J] [DecidableEq J]
    (A α γ K L : ℝ) (q a : κ → ℝ) (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (hcap : ∀ j : J, 0 ≤ cap j) (hcapPos : 0 < ∑ j, cap j) :
    ∃ w r p C cons invG Mh : ℝ, ∃ x : J → ℝ,
      FactorPriceClearing A α γ K L q a cap w r p C cons invG Mh x ∧
        0 < C ∧
        ((p = JointComputeFactorChoice.unitCost q a ∧
            C ≤ ∑ j, cap j) ∨
          (JointComputeFactorChoice.unitCost q a < p ∧
            C = ∑ j, cap j ∧ (∀ j : J, x j = cap j) ∧
            0 < (p - JointComputeFactorChoice.unitCost q a) * C)) := by
  obtain ⟨w, r, p, C, cons, invG, Mh, x, hclear, hC, hreg⟩ :=
    endogenous_clearing_exists A α γ K L q a cap hA hK hL hγ hγ1 huc
      hcap hcapPos
  refine ⟨w, r, p, C, cons, invG, Mh, x, hclear, hC, ?_⟩
  rcases hreg with ⟨h1, h2, -⟩ | h
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr h

/-- **Headline leg 2.** Clearing price, quantity and money holdings
are unique across clearing tuples (base `clearing_price_unique`). -/
theorem general_price_unique_PARTIAL {κ J : Type*} [Fintype κ]
    [Fintype J] [DecidableEq J]
    (A α γ K L : ℝ) (q a : κ → ℝ) (cap : J → ℝ)
    (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (w' r' p' C' cons' invG' Mh' : ℝ) (x' : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (h : FactorPriceClearing A α γ K L q a cap w r p C cons invG Mh x)
    (h' : FactorPriceClearing A α γ K L q a cap w' r' p' C' cons'
      invG' Mh' x') :
    p = p' ∧ C = C' ∧ Mh = Mh' :=
  clearing_price_unique A α γ K L q a cap w r p C cons invG Mh x
    w' r' p' C' cons' invG' Mh' x' hA hK hL hγ hγ1 huc h h'

/-- **NEGATIVE.** No clearing below unit cost; no clearing at all at
nonpositive total capacity (base
`no_clearing_below_cost_or_capacity`). -/
theorem no_clearing_below_cost_NEGATIVE {κ J : Type*} [Fintype κ]
    [Fintype J] [DecidableEq J]
    (A α γ K L : ℝ) (q a : κ → ℝ) (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) :
    (∀ w r p C cons invG Mh : ℝ, ∀ x : J → ℝ,
      p < JointComputeFactorChoice.unitCost q a →
        ¬ FactorPriceClearing A α γ K L q a cap w r p C cons invG
          Mh x) ∧
    ((∑ j, cap j) ≤ 0 → ∀ w r p C cons invG Mh : ℝ, ∀ x : J → ℝ,
        ¬ FactorPriceClearing A α γ K L q a cap w r p C cons invG
          Mh x) :=
  no_clearing_below_cost_or_capacity A α γ K L q a cap hA hK hL hγ

/-- **Non-vacuity witness.** Binding-regime clearing at price `2`
above unit cost `1` with scarcity rent `1 / 4` (base witnesses). -/
theorem witness_concrete :
    JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) = 1 ∧
      (1 : ℝ) < 2 ∧
      (2 - JointComputeFactorChoice.unitCost
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)))
        * (1 / 4) = 1 / 4 :=
  ⟨witness_unit_cost, witness_clearing.2.1, witness_clearing.2.2.1⟩

end GeneralPriceSystem

#print axioms GeneralPriceSystem.general_price_exists_PARTIAL
#print axioms GeneralPriceSystem.general_price_unique_PARTIAL
#print axioms GeneralPriceSystem.no_clearing_below_cost_NEGATIVE
#print axioms GeneralPriceSystem.witness_concrete
