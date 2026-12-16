/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GeneralProductionEquilibrium
import EndogenousFactorPriceClearing

/-!
# Regime comparison atlas (Stage 1747)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no separate draft.

**Headline.** The atlas compares regimes leg by leg; it does not
conjoin them into one tuple. Production regimes at identical demand
data: CRS price `2` / quantity `8` versus Leontief price `6` /
quantity `4`, with DRS strictly between (`crs_vs_drs_vs_leontief`,
base `class_decides_equilibrium_NEGATIVE` + `witness_concrete`).
Price regimes at identical technology/capacities: every clearing
price is the unit-cost pin with slack capacity or above unit cost
with capacity binding (`slack_vs_binding`, base `clearing_regimes`).
Ownership regimes are already atlased at Stages 1724/1662
(post-wage) and 1744 (pro-rata vs equalising) and are not restated.

**Kill criterion applied.** Comparing regimes is not identifying
them: a single tuple simultaneously CRS, DRS, Leontief, slack and
binding, or a welfare ranking across regimes, would need new
supplied selection/identification fields. Per the kill criterion
this stage stops at PARTIAL and keeps every leg separately
quantified.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Demand data `a b unitCost capacity`; technology/capacities for price leg | Supplied |
| CRS/DRS/Leontief price-quantity comparisons; slack-vs-binding disjunction | Derived (base legs) |
| Cross-regime identification or welfare ranking; regime selection | Not claimed; PARTIAL residual |

**NEGATIVE.** `class_decides_NEGATIVE` (base): the production class
alone moves price from `2` to `6` at identical data — no
regime-free price exists. `discontinuous_supply_NEGATIVE` (base):
with discontinuous supply no equilibrium price exists at all.

**Non-vacuity.** `witness_concrete`: witness economy prices
`2 < 10 / 3 < 6` across CRS/DRS/Leontief by computation from base
values.

**Status: PARTIAL (ATLAS). Regime comparisons leg by leg; no joint
tuple, no selection, no ranking claimed.**
-/

namespace RegimeComparisonAtlas

open GeneralProductionEquilibrium

/-- **Atlas leg 1 (PARTIAL).** CRS vs Leontief at identical data:
price `2` vs `6`, quantity `8` vs `4` (base
`class_decides_equilibrium_NEGATIVE`). -/
theorem crs_vs_leontief_PARTIAL {e : EquilibriumEconomy}
    (ha : e.a = 10) (hb : e.b = 1) (hc : e.unitCost = 2)
    (hcap : e.capacity = 4) :
    crsPrice e = 2 ∧ crsQuantity e = 8 ∧ leontiefPrice e = 6 ∧
      leontiefQuantity e = 4 ∧ crsPrice e < leontiefPrice e ∧
      leontiefQuantity e < crsQuantity e := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ :=
    class_decides_equilibrium_NEGATIVE ha hb hc hcap
  exact ⟨h1, h2, h3, h4, by rw [h1, h3]; norm_num,
    by rw [h2, h4]; norm_num⟩

/-- **Atlas leg 2 (PARTIAL).** Slack vs binding price regimes at
identical technology/capacities (base `clearing_regimes`). -/
theorem slack_vs_binding_PARTIAL {κ J : Type*} [Fintype κ]
    [Fintype J] [DecidableEq J]
    (A α γ K L : ℝ) (q a : κ → ℝ) (cap : J → ℝ)
    (w r p C cons invG Mh : ℝ) (x : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ)
    (h : EndogenousFactorPriceClearing.FactorPriceClearing
      A α γ K L q a cap w r p C cons invG Mh x) :
    (p = JointComputeFactorChoice.unitCost q a ∧ C ≤ ∑ j, cap j) ∨
      (JointComputeFactorChoice.unitCost q a < p ∧
        C = ∑ j, cap j ∧
        0 < (p - JointComputeFactorChoice.unitCost q a) * C) := by
  rcases EndogenousFactorPriceClearing.clearing_regimes A α γ K L q a
      cap w r p C cons invG Mh x hA hK hL hγ h with
    ⟨h1, -, h3⟩ | ⟨h1, -, h3, h4⟩
  · exact Or.inl ⟨h1, h3⟩
  · exact Or.inr ⟨h1, h3, h4⟩

/-- **NEGATIVE.** Discontinuous supply admits no equilibrium price
(base `discontinuous_supply_no_equilibrium_NEGATIVE`). -/
theorem discontinuous_supply_NEGATIVE :
    ¬ ∃ p : ℝ, 6 - p = (if p < 2 then (0 : ℝ) else 10) :=
  discontinuous_supply_no_equilibrium_NEGATIVE.1

/-- **Non-vacuity witness.** Witness economy: CRS `2` < DRS `10 / 3`
< Leontief `6` (base `witness_concrete`). -/
theorem witness_concrete :
    crsPrice witnessEconomy = 2 ∧ drsPrice witnessEconomy = 10 / 3 ∧
      leontiefPrice witnessEconomy = 6 ∧
      crsPrice witnessEconomy < drsPrice witnessEconomy ∧
      drsPrice witnessEconomy < leontiefPrice witnessEconomy := by
  obtain ⟨h1, -, -, h4, -, -, -, -, h7, -⟩ :=
    GeneralProductionEquilibrium.witness_concrete
  exact ⟨h1, h4, h7, by rw [h1, h4]; norm_num,
    by rw [h4, h7]; norm_num⟩

end RegimeComparisonAtlas

#print axioms RegimeComparisonAtlas.crs_vs_leontief_PARTIAL
#print axioms RegimeComparisonAtlas.slack_vs_binding_PARTIAL
#print axioms RegimeComparisonAtlas.discontinuous_supply_NEGATIVE
#print axioms RegimeComparisonAtlas.witness_concrete
