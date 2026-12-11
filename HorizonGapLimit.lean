/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import HorizonGap

/-!
# The horizon gaps vanish (Stage 902)

Stage 889 bounded how far the finite-horizon plan sits from the infinite-horizon plan. Here we
show both gaps go to zero.

* `holding_gap_tendsto`: at any date `t`, the holdings gap goes to zero as the remaining horizon
  `d` grows. The bound `a₀ β^d / (1 - β)` does not depend on `t`, so the speed is the same at
  every date.
* `consumption_gap_nonneg`: the finite-horizon plan never consumes less than the infinite one.
* `consumption_gap_tendsto`: the consumption gap goes to zero as the horizon `N` grows.

These hold at the stationary prices of Stage 878 only.

**Not claimed.** A finite-horizon clearing price sequence.
-/

noncomputable section

open Filter Topology

namespace HorizonGapLimit

open HorizonConvergence HorizonGap

theorem holding_gap_tendsto {β R : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R)
    (ha₀ : 0 ≤ a₀) (t : ℕ) :
    Tendsto (fun d : ℕ => a₀ - aH R a₀ (t + d) t) atTop (𝓝 0) := by
  have hβ1 := beta_lt_one hβ0 hβR hR1
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).div_const (1 - β)).const_mul a₀
  rw [zero_div, mul_zero] at h
  exact squeeze_zero (fun d => holding_gap_nonneg a₀ hβ0 hβR hR1 ha₀ t d)
    (fun d => holding_gap_le a₀ hβ0 hβR hR1 ha₀ t d) h

theorem consumption_gap_nonneg {β R P y : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1)
    (hR1 : 1 < R) (hP : 0 < P) (ha₀ : 0 ≤ a₀) (N : ℕ) :
    0 ≤ cH P R y a₀ N - (y + (R - 1) * a₀) / P := by
  have hβ1 := beta_lt_one hβ0 hβR hR1
  rw [consumption_gap a₀ hβ0 hβR hR1 hP N]
  have hB : β ^ (N + 1) ≤ 1 := pow_le_one₀ hβ0.le hβ1.le
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) ha₀) (pow_nonneg hβ0.le _))
    (mul_nonneg (by linarith) hP.le)

theorem consumption_gap_tendsto {β R P y : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1)
    (hR1 : 1 < R) (hP : 0 < P) (ha₀ : 0 ≤ a₀) :
    Tendsto (fun N : ℕ => cH P R y a₀ N - (y + (R - 1) * a₀) / P) atTop (𝓝 0) := by
  have hβ1 := beta_lt_one hβ0 hβR hR1
  have h1 : Tendsto (fun N : ℕ => β ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).comp (tendsto_add_atTop_nat 1)
  have h := (h1.const_mul ((R - 1) * a₀)).div_const ((1 - β) * P)
  rw [mul_zero, zero_div] at h
  exact squeeze_zero (fun N => consumption_gap_nonneg a₀ hβ0 hβR hR1 hP ha₀ N)
    (fun N => consumption_gap_le a₀ hβ0 hβR hR1 hP ha₀ N) h

end HorizonGapLimit

end

#print axioms HorizonGapLimit.holding_gap_tendsto
#print axioms HorizonGapLimit.consumption_gap_nonneg
#print axioms HorizonGapLimit.consumption_gap_tendsto
