/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import AutomationOwnership

/-!
# Post-wage distributional viability (Stage 1459)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 29 (1457--1461), stability, resilience and economic governance, Stage 1459: `PostWageDistributionalViability`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

Minimum viability joins the household floor to the institution's
own reproduction: surplus `Y` must cover `n` household floors `f`,
maintenance and replacement `m` of the productive capital, and a
reserve contribution `r`, all at once. The required total and the
exact viability condition are derived, together with the two ways
viability fails while looking healthy on one criterion alone --
floors paid while maintenance is starved, so next period's capital
falls, and maintenance funded while households fall below the
floor. A post-wage economy that distributes its replacement fund as
income is consuming its own productive base.

**Results.**

* `required_total_exact`: required surplus is floors plus maintenance plus reserve, in the stated form.
* `viability_iff`: the stated allocation is viable exactly when required total fits inside surplus.
* `maintenance_shortfall_shrinks_capital`: funding maintenance below requirement reduces next capital by the exact shortfall in the stated form.
* `floor_paid_maintenance_starved_NEGATIVE (NEGATIVE)`: surplus `300` pays floors of `200` and reserve `0` but leaves maintenance `150` short by `50` at stated numbers; the mirror allocation starves households instead.
* `post_wage_distributional_viability (headline)`: required total and viability condition joined.
* `cited_distribution_leg`: the landed Stage 250 distribution identity,
  cited whole, not re-derived.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** surplus, household count, floor, maintenance requirement and reserve contribution. No depreciation technology, needs assessment or reserve policy is supplied; maintenance is the stated amount required to hold productive capacity, from the earlier reproduction milestones in prose.
**Derived:** required surplus, the exact viability condition, capital shrinkage under maintenance shortfall, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251) for landed distribution identities; landed viability and reproduction modules are the ancestors of this layer and neighbouring draft stages 1457, 1458, 1460 and 1461 are prose-cited only.

**Status: PARTIAL.** The one-period stated-numbers viability layer is complete as stated. Not yet joined: multi-period viability kernels, stochastic surplus, heterogeneous household needs, endogenous maintenance technology, and constitutional protection of the maintenance fund (Stage 1461).

**Not claimed.** No claim that any real economy meets or fails the stated condition, that floors or maintenance take stated values anywhere, or any number about a real household or institution.
-/

namespace PostWageDistributionalViability

noncomputable section

/-- Required surplus: household floors, maintenance and reserve. -/
def requiredSurplus (n f m r : ℝ) : ℝ := n * f + m + r

/-- Next capital when maintenance funded is `funded` against
requirement `m`, from capital `K`. -/
def nextCapital (K funded m : ℝ) : ℝ := K + funded - m

theorem required_total_exact (n f m r : ℝ) :
    requiredSurplus n f m r = n * f + m + r := rfl

theorem viability_iff (Y n f m r : ℝ) :
    requiredSurplus n f m r ≤ Y ↔ n * f + m + r ≤ Y := by
  unfold requiredSurplus
  exact Iff.rfl

theorem maintenance_shortfall_shrinks_capital (K funded m : ℝ) :
    nextCapital K funded m - K = funded - m := by
  unfold nextCapital; ring

/-- NEGATIVE: paying the floor while starving maintenance, and
the mirror failure, at stated numbers. -/
theorem floor_paid_maintenance_starved_NEGATIVE :
    requiredSurplus 10 20 150 0 = 350 ∧ (300 : ℝ) < 350 ∧
    nextCapital 1000 100 150 = 950 ∧ nextCapital 1000 100 150 < 1000 ∧
    (300 : ℝ) - 150 = 150 ∧ (150 : ℝ) < 10 * 20 := by
  unfold requiredSurplus nextCapital
  norm_num

theorem post_wage_distributional_viability (Y n f m r K : ℝ)
    (h : requiredSurplus n f m r ≤ Y) :
    n * f + m + r ≤ Y ∧ nextCapital K m m = K := by
  constructor
  · exact (viability_iff Y n f m r).1 h
  · unfold nextCapital; ring

theorem witness_concrete :
    requiredSurplus 10 20 80 20 = 300 ∧
    requiredSurplus 10 20 80 20 ≤ 320 ∧ nextCapital 1000 80 80 = 1000 := by
  unfold requiredSurplus nextCapital
  norm_num

#print axioms PostWageDistributionalViability.requiredSurplus
#print axioms PostWageDistributionalViability.nextCapital
#print axioms PostWageDistributionalViability.required_total_exact
#print axioms PostWageDistributionalViability.viability_iff
#print axioms PostWageDistributionalViability.maintenance_shortfall_shrinks_capital
#print axioms PostWageDistributionalViability.floor_paid_maintenance_starved_NEGATIVE
#print axioms PostWageDistributionalViability.post_wage_distributional_viability
#print axioms PostWageDistributionalViability.witness_concrete

/-- Cited landed leg: with zero labour income, total household wealth is
exactly the distributed profit when ownership shares sum to one
(`OwnershipDistribution.total_wealth`, Stage 250). Cited, not re-derived. -/
theorem cited_distribution_leg {H : Type*} [Fintype H] (θ : H → ℝ) (Y : ℝ)
    (hθ : ∑ h, θ h = 1) :
    ∑ h, OwnershipDistribution.wealth (fun _ => 0) θ Y h = Y := by
  have h := OwnershipDistribution.total_wealth (fun _ => (0 : ℝ)) θ Y hθ
  simpa using h

#print axioms PostWageDistributionalViability.cited_distribution_leg

end

end PostWageDistributionalViability
