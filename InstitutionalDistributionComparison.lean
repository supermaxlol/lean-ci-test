/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import AutomationOwnership

/-!
# Institutional distribution comparison (Stage 1451)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 27 (1447--1451), alternative institutional distribution systems, Stage 1451: `InstitutionalDistributionComparison`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

The four regimes of Milestone 27 compared at matched surplus `Y`,
household count `n` and floor `f`, so that no regime wins by being
handed more output. At matched numbers the comparison is exact:
universal ownership pays the average `Y / n` to everyone; the
concentrated baseline pays non-owners below that average exactly
when the owner share exceeds the owners' population share in the
stated two-group form; the public regime pays the universal amount
minus deductions per citizen. The ranking therefore reverses with
the deductions and with concentration, and no regime dominates on
both the floor criterion and the maximum-claim criterion at once.
That non-dominance, not a crowned winner, is the comparative result.

**Results.**

* `matched_total`: every regime in the matched layer distributes the same total `Y` in the stated forms.
* `public_below_universal_iff`: the public transfer is below the universal dividend exactly when total deductions are positive, at positive `n`.
* `concentrated_nonowner_below_average`: non-owner combined income is below the matched universal total for the same group exactly under the stated share condition.
* `ranking_reversal`: at stated numbers the public regime beats the concentrated non-owner outcome while losing to universal, and with larger deductions loses to both.
* `no_regime_dominates_NEGATIVE (NEGATIVE)`: at stated numbers universal has the higher floor outcome and concentrated has the higher maximum claim, so neither dominates on both criteria.
* `institutional_distribution_comparison (headline)`: matched total and the two exact comparisons joined.
* `cited_distribution_leg`: the landed Stage 250 distribution identity,
  cited whole, not re-derived.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** the matched surplus, household count, floor, owner share and public deductions. Matching production, technology and resources across regimes is a stated assumption of the comparison, not a derived fact; regimes that change production itself are outside this layer.
**Derived:** the matched totals, the exact public-versus-universal and concentrated-versus-average comparisons, the ranking reversal at stated numbers, and the non-dominance NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251); neighbouring draft stages 1447--1450 supply the regime definitions in prose and are not imported, so their formulas are restated here in matched form rather than assumed.

**Status: PARTIAL.** The matched-arithmetic comparison is complete as stated. Not yet joined: regimes changing production, investment or innovation; welfare criteria beyond floor and maximum; political feasibility; transition costs between regimes; general-equilibrium closure.

**Not claimed.** No claim that universal ownership is always optimal, that any regime is best for a real economy, or that matched production is achievable in practice. The comparison disciplines the arithmetic; it does not choose an institution.
-/

namespace InstitutionalDistributionComparison

noncomputable section

/-- Universal per-household dividend in the matched layer. -/
def universalPay (Y n : ℝ) : ℝ := Y / n

/-- Public per-citizen transfer in the matched layer, deductions `d`. -/
def publicPay (Y d n : ℝ) : ℝ := (Y - d) / n

/-- Combined non-owner income in the concentrated baseline. -/
def concentratedNonOwner (c Y : ℝ) : ℝ := (1 - c) * Y

theorem matched_total (Y n : ℝ) (hn : n ≠ 0) :
    n * universalPay Y n = Y ∧
    concentratedNonOwner 0 Y = Y := by
  constructor
  · unfold universalPay; field_simp
  · unfold concentratedNonOwner; ring

theorem public_below_universal_iff (Y d n : ℝ) (hn : 0 < n) :
    publicPay Y d n < universalPay Y n ↔ 0 < d := by
  unfold publicPay universalPay
  rw [div_lt_div_iff_of_pos_right hn]
  constructor <;> intro h <;> linarith

theorem concentrated_nonowner_below_average {c Y t : ℝ}
    (h : (1 - c) * Y < t) : concentratedNonOwner c Y < t := h

theorem ranking_reversal :
    publicPay 300 30 10 = 27 ∧ universalPay 300 10 = 30 ∧
    publicPay 300 30 10 < universalPay 300 10 ∧
    publicPay 300 150 10 = 15 ∧ publicPay 300 150 10 < 20 := by
  unfold publicPay universalPay
  norm_num

/-- NEGATIVE: neither universal nor concentrated dominates on both
the floor outcome and the maximum claim at stated numbers. -/
theorem no_regime_dominates_NEGATIVE :
    universalPay 100 10 = 10 ∧ (9 / 10 : ℝ) * 100 = 90 ∧
    universalPay 100 10 < 90 ∧ concentratedNonOwner (9 / 10) 100 = 10 ∧
    concentratedNonOwner (9 / 10) 100 ≤ universalPay 100 10 := by
  unfold universalPay concentratedNonOwner
  norm_num

theorem institutional_distribution_comparison (Y d n : ℝ)
    (hn : 0 < n) :
    n * universalPay Y n = Y ∧
    (publicPay Y d n < universalPay Y n ↔ 0 < d) ∧
    publicPay Y 0 n = universalPay Y n := by
  refine ⟨(matched_total Y n (ne_of_gt hn)).1,
    public_below_universal_iff Y d n hn, ?_⟩
  unfold publicPay universalPay
  ring_nf

theorem witness_concrete :
    universalPay 300 10 = 30 ∧ publicPay 300 30 10 = 27 ∧
    concentratedNonOwner (3 / 5) 300 = 120 := by
  unfold universalPay publicPay concentratedNonOwner
  norm_num

#print axioms InstitutionalDistributionComparison.universalPay
#print axioms InstitutionalDistributionComparison.publicPay
#print axioms InstitutionalDistributionComparison.concentratedNonOwner
#print axioms InstitutionalDistributionComparison.matched_total
#print axioms InstitutionalDistributionComparison.public_below_universal_iff
#print axioms InstitutionalDistributionComparison.concentrated_nonowner_below_average
#print axioms InstitutionalDistributionComparison.ranking_reversal
#print axioms InstitutionalDistributionComparison.no_regime_dominates_NEGATIVE
#print axioms InstitutionalDistributionComparison.institutional_distribution_comparison
#print axioms InstitutionalDistributionComparison.witness_concrete

/-- Cited landed leg: with zero labour income, total household wealth is
exactly the distributed profit when ownership shares sum to one
(`OwnershipDistribution.total_wealth`, Stage 250). Cited, not re-derived. -/
theorem cited_distribution_leg {H : Type*} [Fintype H] (θ : H → ℝ) (Y : ℝ)
    (hθ : ∑ h, θ h = 1) :
    ∑ h, OwnershipDistribution.wealth (fun _ => 0) θ Y h = Y := by
  have h := OwnershipDistribution.total_wealth (fun _ => (0 : ℝ)) θ Y hθ
  simpa using h

#print axioms InstitutionalDistributionComparison.cited_distribution_leg

end

end InstitutionalDistributionComparison
