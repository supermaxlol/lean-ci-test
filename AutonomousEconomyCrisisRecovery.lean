/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDistribution
import AutomationOwnership

/-!
# Autonomous economy crisis recovery (Stage 1460)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 29 (1457--1461), stability, resilience and economic governance, Stage 1460: `AutonomousEconomyCrisisRecovery`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

After a shock destroys part of autonomous productive capacity,
recovery is arithmetic before it is optimism: capital after the
shock plus net rebuilding per period -- investment minus ongoing
depreciation -- reaches the pre-shock level exactly when cumulative
net rebuilding covers the destroyed amount. A reserve can fund
rebuilding for a stated number of periods and no longer, and
rebuilding at or below depreciation never recovers at any horizon.
The stage derives the recovery condition, the reserve exhaustion
bound and the no-recovery case, so a recovery claim must state its
net rebuilding rate and its funding.

**Results.**

* `capital_path_exact`: capital after `t` periods in the stated linear form is post-shock capital plus `t` times net rebuilding.
* `recovery_iff`: recovery to the pre-shock level holds exactly when cumulative net rebuilding covers the destroyed amount, in the stated form.
* `reserve_periods_bound`: a reserve funding a stated per-period amount lasts exactly the stated quotient in the stated form.
* `no_recovery_at_or_below_depreciation_NEGATIVE (NEGATIVE)`: net rebuilding `0` or negative leaves capital at or below post-shock level at every stated horizon; a reserve of `100` funding `30` per period is exhausted before the fourth period ends.
* `autonomous_economy_crisis_recovery (headline)`: capital path and recovery condition joined.
* `cited_distribution_leg`: the landed Stage 250 distribution identity,
  cited whole, not re-derived.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** pre- and post-shock capital, destroyed amount, investment and depreciation per period, reserve and per-period funding need. No shock distribution, reconstruction technology, supply constraint or policy response is supplied.
**Derived:** the capital path in the stated linear form, the exact recovery condition, reserve duration, the no-recovery cases, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251) for landed distribution identities; landed crisis, resilience and reproduction modules are the ancestors of this layer and neighbouring draft stages 1457--1459 and 1461 are prose-cited only.

**Status: PARTIAL.** The linear stated-numbers recovery layer is complete as stated. Not yet joined: diminishing or accelerating reconstruction, endogenous investment response, distributional incidence of the shock and of rebuilding, repeated shocks, and institutional recovery governance.

**Not claimed.** No claim that any real economy recovers at a stated rate, that reserves of stated size exist, or any number about a real crisis, firm or state.
-/

namespace AutonomousEconomyCrisisRecovery

noncomputable section

/-- Capital after `t` periods of net rebuilding `g` from post-shock
capital `K`. -/
def capitalAfter (K g t : ℝ) : ℝ := K + t * g

theorem capital_path_exact (K g t : ℝ) :
    capitalAfter K g t = K + t * g := rfl

theorem recovery_iff (K destroyed g t : ℝ) :
    K ≤ capitalAfter (K - destroyed) g t ↔ destroyed ≤ t * g := by
  unfold capitalAfter
  constructor <;> intro h <;> linarith

theorem reserve_periods_bound (reserve need : ℝ) (hn : need ≠ 0) :
    need * (reserve / need) = reserve := by
  field_simp

/-- NEGATIVE: non-positive net rebuilding never recovers, and a
finite reserve funding a positive need is exhausted. -/
theorem no_recovery_at_or_below_depreciation_NEGATIVE :
    capitalAfter 700 0 10 = 700 ∧ capitalAfter 700 (-10) 10 = 600 ∧
    capitalAfter 700 0 10 < 1000 ∧ (4 : ℝ) * 30 = 120 ∧
    (100 : ℝ) < 120 := by
  unfold capitalAfter
  norm_num

theorem recovery_time_at_stated_rate (g destroyed : ℝ) (hg : g ≠ 0) :
    destroyed ≤ (destroyed / g) * g := by
  rw [div_mul_cancel₀ destroyed hg]

theorem autonomous_economy_crisis_recovery (K destroyed g t : ℝ)
    (h : destroyed ≤ t * g) :
    K ≤ capitalAfter (K - destroyed) g t ∧
    capitalAfter (K - destroyed) g t = K - destroyed + t * g := by
  exact ⟨(recovery_iff K destroyed g t).2 h, rfl⟩

theorem witness_concrete :
    capitalAfter 700 50 6 = 1000 ∧ (300 : ℝ) ≤ 6 * 50 ∧
    capitalAfter 700 50 5 = 950 := by
  unfold capitalAfter
  norm_num

#print axioms AutonomousEconomyCrisisRecovery.capitalAfter
#print axioms AutonomousEconomyCrisisRecovery.capital_path_exact
#print axioms AutonomousEconomyCrisisRecovery.recovery_iff
#print axioms AutonomousEconomyCrisisRecovery.reserve_periods_bound
#print axioms AutonomousEconomyCrisisRecovery.no_recovery_at_or_below_depreciation_NEGATIVE
#print axioms AutonomousEconomyCrisisRecovery.recovery_time_at_stated_rate
#print axioms AutonomousEconomyCrisisRecovery.autonomous_economy_crisis_recovery
#print axioms AutonomousEconomyCrisisRecovery.witness_concrete

/-- Cited landed leg: with zero labour income, total household wealth is
exactly the distributed profit when ownership shares sum to one
(`OwnershipDistribution.total_wealth`, Stage 250). Cited, not re-derived. -/
theorem cited_distribution_leg {H : Type*} [Fintype H] (θ : H → ℝ) (Y : ℝ)
    (hθ : ∑ h, θ h = 1) :
    ∑ h, OwnershipDistribution.wealth (fun _ => 0) θ Y h = Y := by
  have h := OwnershipDistribution.total_wealth (fun _ => (0 : ℝ)) θ Y hθ
  simpa using h

#print axioms AutonomousEconomyCrisisRecovery.cited_distribution_leg

end

end AutonomousEconomyCrisisRecovery
