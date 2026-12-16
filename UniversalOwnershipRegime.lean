/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import AutomationOwnership

/-!
# Universal ownership regime (Stage 1448)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 27 (1447--1451), alternative institutional distribution systems, Stage 1448: `UniversalOwnershipRegime`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

Every household holds an equal ownership claim on autonomous
productive capital, so at `n` households and distributable surplus
`Y` each receives dividend `Y / n` and no wage income is assumed in
this layer. Equal shares remove the distribution gap of Stage 1447
by construction; they do not remove scarcity. The floor question
becomes a pure scale question -- the dividend clears a stated floor
`f` exactly when `Y` clears `n * f` -- and the stage also derives
what new issuance or population growth does to the per-household
claim, since a universal regime must say how new households and new
capital enter without diluting the floor away.

**Results.**

* `dividend_total`: `n` equal dividends of `Y / n` distribute exactly `Y`.
* `floor_iff_scale`: at positive `n`, the equal dividend clears floor `f` exactly when `Y` is at least `n * f`.
* `equal_dividend_no_gap`: any two households receive the same dividend, so the within-regime gap is zero.
* `dilution`: at fixed surplus, a larger household count weakly lowers the equal dividend.
* `growth_preserves_floor`: if surplus and household count grow by the same positive factor, the dividend is unchanged.
* `equal_shares_below_floor_NEGATIVE (NEGATIVE)`: surplus `100` shared by `10` households pays `10`, below a floor of `20`; equality is not sufficiency.
* `universal_ownership_regime (headline)`: total, floor scale condition and zero gap joined.
* `cited_distribution_leg`: the landed Stage 250 distribution identity,
  cited whole, not re-derived.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** the distributable surplus, the household count, the stated floor and any growth factor. No mechanism for issuing, inheriting, selling or protecting the equal claim is supplied; that institutional design is stated as an open join, not assumed away.
**Derived:** the equal dividend, its total, the exact floor scale condition, dilution under a larger household count, invariance under matched growth, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251), in particular the landed result that an ownership floor gives an income floor and that equal issuance drives shares to the equal share; neighbouring draft stages 1447 and 1449--1451 are prose-cited only.

**Status: PARTIAL.** The equal-share stated-numbers layer is complete as stated. Not yet joined: how equal claims are created and kept equal against sale, inheritance and unequal saving (Milestone 24), governance of the commonly held assets (Stage 1457), household heterogeneity in needs, and general-equilibrium closure.

**Not claimed.** No claim that universal ownership arises automatically from automation, that equal dividends are optimal under any unstated welfare criterion, that the claim can be made inalienable in law, or any number about a real economy. Witness numbers are illustrative stated numbers.
-/

namespace UniversalOwnershipRegime

noncomputable section

/-- Equal dividend per household at surplus `Y` and `n` households. -/
def equalDividend (Y n : ℝ) : ℝ := Y / n

theorem dividend_total (Y n : ℝ) (hn : n ≠ 0) :
    n * equalDividend Y n = Y := by
  unfold equalDividend
  field_simp

theorem floor_iff_scale (Y n f : ℝ) (hn : 0 < n) :
    f ≤ equalDividend Y n ↔ n * f ≤ Y := by
  unfold equalDividend
  rw [le_div_iff₀ hn]
  constructor <;> intro h <;> linarith [h]

theorem equal_dividend_no_gap (Y n : ℝ) :
    equalDividend Y n - equalDividend Y n = 0 := by ring

theorem dilution {Y n₁ n₂ : ℝ} (hY : 0 ≤ Y) (hn₁ : 0 < n₁)
    (hn : n₁ ≤ n₂) : equalDividend Y n₂ ≤ equalDividend Y n₁ := by
  unfold equalDividend
  exact div_le_div_of_nonneg_left hY hn₁ hn

theorem growth_preserves_dividend (Y n g : ℝ) (hn : n ≠ 0)
    (hg : g ≠ 0) : equalDividend (g * Y) (g * n) = equalDividend Y n := by
  unfold equalDividend
  field_simp

/-- NEGATIVE: equal shares do not by themselves clear a floor. -/
theorem equal_shares_below_floor_NEGATIVE :
    equalDividend 100 10 = 10 ∧ equalDividend 100 10 < 20 ∧
    (10 : ℝ) * 20 = 200 ∧ (100 : ℝ) < 200 := by
  unfold equalDividend
  norm_num

theorem universal_ownership_regime (Y n f : ℝ) (hn : 0 < n) :
    n * equalDividend Y n = Y ∧
    (f ≤ equalDividend Y n ↔ n * f ≤ Y) ∧
    equalDividend Y n - equalDividend Y n = 0 := by
  exact ⟨dividend_total Y n (ne_of_gt hn), floor_iff_scale Y n f hn,
    equal_dividend_no_gap Y n⟩

theorem witness_concrete :
    equalDividend 300 10 = 30 ∧ (10 : ℝ) * equalDividend 300 10 = 300 ∧
    (20 : ℝ) ≤ equalDividend 300 10 := by
  unfold equalDividend
  norm_num

#print axioms UniversalOwnershipRegime.equalDividend
#print axioms UniversalOwnershipRegime.dividend_total
#print axioms UniversalOwnershipRegime.floor_iff_scale
#print axioms UniversalOwnershipRegime.equal_dividend_no_gap
#print axioms UniversalOwnershipRegime.dilution
#print axioms UniversalOwnershipRegime.growth_preserves_dividend
#print axioms UniversalOwnershipRegime.equal_shares_below_floor_NEGATIVE
#print axioms UniversalOwnershipRegime.universal_ownership_regime
#print axioms UniversalOwnershipRegime.witness_concrete

/-- Cited landed leg: with zero labour income, total household wealth is
exactly the distributed profit when ownership shares sum to one
(`OwnershipDistribution.total_wealth`, Stage 250). Cited, not re-derived. -/
theorem cited_distribution_leg {H : Type*} [Fintype H] (θ : H → ℝ) (Y : ℝ)
    (hθ : ∑ h, θ h = 1) :
    ∑ h, OwnershipDistribution.wealth (fun _ => 0) θ Y h = Y := by
  have h := OwnershipDistribution.total_wealth (fun _ => (0 : ℝ)) θ Y hθ
  simpa using h

#print axioms UniversalOwnershipRegime.cited_distribution_leg

end

end UniversalOwnershipRegime
