/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import HorizonConvergence

/-!
# The finite-horizon gap, exactly, and how fast it closes (Stage 889)

Stage 886 proved that the horizon-`N` plans converge to the long-run plans as `N` grows. It
gave no rate. Here we give the gap exactly. Prices are the Stage 878 stationary prices, with
`β R = 1`, `R > 1`.

Write `N = t + d`, so `d` dates remain after date `t`, and `B = β^(t+d+1)`.

* `holding_gap`: `a₀ - aH = a₀ (β^d - B) / (1 - B)`. Holdings fall short of `a₀` by this much.
* `holding_gap_nonneg`, `holding_gap_le`: `0 ≤ a₀ - aH ≤ a₀ β^d / (1 - β)`. The gap shrinks
  geometrically in the number of dates left.
* `aggregate_gap`: the same formula for total holdings against the stock `K = Σ a₀`.
  This is the exact amount by which the horizon plans fail to hold the stock at date `t`.
* `consumption_gap`, `consumption_gap_le`: horizon consumption exceeds the long-run level by
  `(R - 1) a₀ β^(N+1) / ((1 - β^(N+1)) P)`, at most `(R - 1) a₀ β^(N+1) / ((1 - β) P)`.

**Not claimed.** A price sequence that clears the stock at every finite horizon, and its limit.
-/

noncomputable section

open Finset

namespace HorizonGap

open HorizonConvergence

theorem beta_lt_one {β R : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R) : β < 1 := by
  nlinarith

theorem holding_gap {β R : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R)
    (t d : ℕ) :
    a₀ - aH R a₀ (t + d) t = a₀ * (β ^ d - β ^ (t + d + 1)) / (1 - β ^ (t + d + 1)) := by
  have hβ1 := beta_lt_one hβ0 hβR hR1
  have hB : β ^ (t + d + 1) < 1 := pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero _)
  have hden : (1 : ℝ) - β ^ (t + d + 1) ≠ 0 := by linarith
  have key : β ^ (t + d + 1) * R ^ (t + 1) = β ^ d := by
    have : β ^ (t + d + 1) = β ^ d * β ^ (t + 1) := by rw [← pow_add]; ring_nf
    rw [this, mul_assoc, ← mul_pow, hβR, one_pow, mul_one]
  unfold aH
  rw [kH_eq a₀ hβ0 hβR hR1, ← key]
  field_simp
  ring

theorem holding_gap_nonneg {β R : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R)
    (ha₀ : 0 ≤ a₀) (t d : ℕ) : 0 ≤ a₀ - aH R a₀ (t + d) t := by
  have hβ1 := beta_lt_one hβ0 hβR hR1
  have hB : β ^ (t + d + 1) < 1 := pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero _)
  have hle : β ^ (t + d + 1) ≤ β ^ d := pow_le_pow_of_le_one hβ0.le hβ1.le (by omega)
  rw [holding_gap a₀ hβ0 hβR hR1]
  exact div_nonneg (mul_nonneg ha₀ (by linarith)) (by linarith)

/-- **Geometric rate in the dates left.** -/
theorem holding_gap_le {β R : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R)
    (ha₀ : 0 ≤ a₀) (t d : ℕ) : a₀ - aH R a₀ (t + d) t ≤ a₀ * (β ^ d / (1 - β)) := by
  have hβ1 := beta_lt_one hβ0 hβR hR1
  have hBβ : β ^ (t + d + 1) ≤ β := by
    have := pow_le_pow_of_le_one hβ0.le hβ1.le (show 1 ≤ t + d + 1 by omega)
    simpa using this
  have hB0 : 0 ≤ β ^ (t + d + 1) := pow_nonneg hβ0.le _
  rw [holding_gap a₀ hβ0 hβR hR1, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ ha₀
  exact div_le_div₀ (pow_nonneg hβ0.le _) (by linarith) (by linarith) (by linarith)

theorem aggregate_gap {G : Type*} [Fintype G] {β R : ℝ} (a₀ : G → ℝ) (hβ0 : 0 < β)
    (hβR : β * R = 1) (hR1 : 1 < R) (t d : ℕ) :
    ∑ h, a₀ h - ∑ h, aH R (a₀ h) (t + d) t
      = (∑ h, a₀ h) * (β ^ d - β ^ (t + d + 1)) / (1 - β ^ (t + d + 1)) := by
  rw [← sum_sub_distrib, sum_mul, sum_div]
  exact sum_congr rfl fun h _ => holding_gap (a₀ h) hβ0 hβR hR1 t d

theorem aggregate_gap_le {G : Type*} [Fintype G] {β R : ℝ} (a₀ : G → ℝ) (hβ0 : 0 < β)
    (hβR : β * R = 1) (hR1 : 1 < R) (ha₀ : ∀ h, 0 ≤ a₀ h) (t d : ℕ) :
    ∑ h, a₀ h - ∑ h, aH R (a₀ h) (t + d) t ≤ (∑ h, a₀ h) * (β ^ d / (1 - β)) := by
  rw [← sum_sub_distrib, sum_mul]
  exact sum_le_sum fun h _ => holding_gap_le (a₀ h) hβ0 hβR hR1 (ha₀ h) t d

theorem consumption_gap {β R P y : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R)
    (hP : 0 < P) (N : ℕ) :
    cH P R y a₀ N - (y + (R - 1) * a₀) / P
      = (R - 1) * a₀ * β ^ (N + 1) / ((1 - β ^ (N + 1)) * P) := by
  have hβ1 := beta_lt_one hβ0 hβR hR1
  have hB : β ^ (N + 1) < 1 := pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero _)
  have hden : (1 : ℝ) - β ^ (N + 1) ≠ 0 := by linarith
  unfold cH
  rw [kH_eq a₀ hβ0 hβR hR1]
  field_simp
  ring

theorem consumption_gap_le {β R P y : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1)
    (hR1 : 1 < R) (hP : 0 < P) (ha₀ : 0 ≤ a₀) (N : ℕ) :
    cH P R y a₀ N - (y + (R - 1) * a₀) / P
      ≤ (R - 1) * a₀ * β ^ (N + 1) / ((1 - β) * P) := by
  have hβ1 := beta_lt_one hβ0 hβR hR1
  have hBβ : β ^ (N + 1) ≤ β := by
    have := pow_le_pow_of_le_one hβ0.le hβ1.le (show 1 ≤ N + 1 by omega)
    simpa using this
  rw [consumption_gap a₀ hβ0 hβR hR1 hP]
  apply div_le_div_of_nonneg_left
  · exact mul_nonneg (mul_nonneg (by linarith) ha₀) (pow_nonneg hβ0.le _)
  · exact mul_pos (by linarith) hP
  · exact mul_le_mul_of_nonneg_right (by linarith) hP.le

end HorizonGap

end

#print axioms HorizonGap.beta_lt_one
#print axioms HorizonGap.holding_gap
#print axioms HorizonGap.holding_gap_nonneg
#print axioms HorizonGap.holding_gap_le
#print axioms HorizonGap.aggregate_gap
#print axioms HorizonGap.aggregate_gap_le
#print axioms HorizonGap.consumption_gap
#print axioms HorizonGap.consumption_gap_le
