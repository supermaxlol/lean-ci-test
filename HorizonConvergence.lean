/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryOwnershipEquilibrium

/-!
# Finite horizons converge to the stationary plan (Stage 886)

Stage 878 found a stationary ownership equilibrium at prices with `β R = 1`. Stage 874 found
equilibria with a finite horizon. This stage asks whether long finite horizons approach the
stationary paths. It answers at the household level, at the Stage 878 prices.

Take a household with log utility, patience `β`, gross return `R > 1` with `β R = 1`, ownership
price `P`, labour income `y > 0` and initial ownership `a₀ ≥ 0`. Its budget at each date is
`P z_t + a_t ≤ y + R a_{t-1}`, with `a_{-1} = a₀`. With horizon `N` it must end with `a_N ≥ 0`.

**Part A. The horizon plan.** Let `K_N = R^{N+1} a₀ / (R^{N+1} - 1)`. The plan consumes
`c_N = (y + (R - 1) K_N) / P` at every date and holds `a_t = K_N + R^{t+1} (a₀ - K_N)`.
* `horizon_budget0`, `horizon_budget`: it meets every budget with equality.
* `horizon_terminal`: it ends with `a_N = 0`. `horizon_nonneg`: holdings are non-negative up to `N`.
* `horizon_optimal`: every plan meeting the budgets with `a_N ≥ 0` has discounted log utility
  up to `N` at most that of the horizon plan.

**Part B. Passing capital on.** `bequest_stationary_optimal`: if the plan must end holding at
least `a₀`, the Stage 878 stationary plan is optimal at every horizon.

**Part C. Convergence.** As `N → ∞`:
* `kH_tendsto`: `K_N → a₀`.
* `consumption_converges`: `c_N → (y + (R - 1) a₀) / P`, the stationary consumption of 878.
* `holdings_converge`: for each fixed date `t`, the horizon holdings tend to `a₀`.
* `aggregate_converges`: summed over households, holdings at each date tend to total initial
  ownership. So at the Stage 878 prices, the ownership market's clearing gap at any fixed date
  vanishes as the horizon grows.

**Not claimed.** That the Stage 874 equilibrium prices, which come from a fixed-point argument
with general utilities, converge to the Stage 878 prices. Here prices are held at their
stationary values.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace HorizonConvergence

/-! ## Part A. The horizon plan -/

/-- The level that holdings are drawn towards under the horizon plan. -/
def kH (R a₀ : ℝ) (N : ℕ) : ℝ := R ^ (N + 1) * a₀ / (R ^ (N + 1) - 1)

/-- Consumption under the horizon plan. -/
def cH (P R y a₀ : ℝ) (N : ℕ) : ℝ := (y + (R - 1) * kH R a₀ N) / P

/-- Holdings at the end of date `t` under the horizon plan. -/
def aH (R a₀ : ℝ) (N t : ℕ) : ℝ := kH R a₀ N + R ^ (t + 1) * (a₀ - kH R a₀ N)

theorem denom_pos {R : ℝ} (hR1 : 1 < R) (N : ℕ) : 0 < R ^ (N + 1) - 1 := by
  have : 1 < R ^ (N + 1) := one_lt_pow₀ hR1 (by omega)
  linarith

theorem kH_mul {R : ℝ} (a₀ : ℝ) (hR1 : 1 < R) (N : ℕ) :
    kH R a₀ N * (R ^ (N + 1) - 1) = R ^ (N + 1) * a₀ := by
  unfold kH
  exact div_mul_cancel₀ _ (denom_pos hR1 N).ne'

theorem kH_nonneg {R a₀ : ℝ} (hR1 : 1 < R) (ha₀ : 0 ≤ a₀) (N : ℕ) : 0 ≤ kH R a₀ N :=
  div_nonneg (mul_nonneg (pow_pos (by linarith) _).le ha₀) (denom_pos hR1 N).le

theorem P_cH {P R y a₀ : ℝ} (hP : 0 < P) (N : ℕ) :
    P * cH P R y a₀ N = y + (R - 1) * kH R a₀ N := by
  unfold cH
  exact mul_div_cancel₀ _ hP.ne'

theorem cH_pos {P R y a₀ : ℝ} (hP : 0 < P) (hR1 : 1 < R) (hy : 0 < y) (ha₀ : 0 ≤ a₀) (N : ℕ) :
    0 < cH P R y a₀ N := by
  unfold cH
  exact div_pos (by nlinarith [kH_nonneg hR1 ha₀ N]) hP

theorem horizon_budget0 {P R y a₀ : ℝ} (hP : 0 < P) (N : ℕ) :
    P * cH P R y a₀ N + aH R a₀ N 0 = y + R * a₀ := by
  rw [P_cH hP]
  unfold aH
  ring

theorem horizon_budget {P R y a₀ : ℝ} (hP : 0 < P) (N t : ℕ) :
    P * cH P R y a₀ N + aH R a₀ N (t + 1) = y + R * aH R a₀ N t := by
  rw [P_cH hP]
  unfold aH
  ring

theorem horizon_terminal {R a₀ : ℝ} (hR1 : 1 < R) (N : ℕ) : aH R a₀ N N = 0 := by
  have hk := kH_mul a₀ hR1 N
  unfold aH
  linear_combination (-1 : ℝ) * hk

theorem horizon_nonneg {R a₀ : ℝ} (hR1 : 1 < R) (ha₀ : 0 ≤ a₀) (N t : ℕ) (ht : t ≤ N) :
    0 ≤ aH R a₀ N t := by
  have hk := kH_mul a₀ hR1 N
  have hD := denom_pos hR1 N
  have e : aH R a₀ N t * (R ^ (N + 1) - 1) = a₀ * (R ^ (N + 1) - R ^ (t + 1)) := by
    unfold aH
    linear_combination (1 - R ^ (t + 1)) * hk
  have hpow : R ^ (t + 1) ≤ R ^ (N + 1) := pow_le_pow_right₀ hR1.le (by omega)
  have hr : 0 ≤ a₀ * (R ^ (N + 1) - R ^ (t + 1)) := mul_nonneg ha₀ (sub_nonneg.2 hpow)
  by_contra hneg
  have := mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hD
  linarith

theorem kH_identity {β R : ℝ} (a₀ : ℝ) (hβR : β * R = 1) (hR1 : 1 < R) (N : ℕ) :
    R * (a₀ - kH R a₀ N) + β ^ N * kH R a₀ N = 0 := by
  have hk := kH_mul a₀ hR1 N
  have hD := denom_pos hR1 N
  have key : β ^ N * R ^ (N + 1) = R := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, hβR, one_pow, one_mul]
  have h : (R * (a₀ - kH R a₀ N) + β ^ N * kH R a₀ N) * (R ^ (N + 1) - 1) = 0 := by
    linear_combination (β ^ N - R) * hk + a₀ * key
  exact (mul_eq_zero.1 h).resolve_right hD.ne'

/-- **The horizon plan is optimal** among plans that meet the budgets and end with `a_N ≥ 0`. -/
theorem horizon_optimal {β R P y a₀ : ℝ} (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R)
    (hP : 0 < P) (hy : 0 < y) (ha₀ : 0 ≤ a₀) (N : ℕ) (z a : ℕ → ℝ) (hz : ∀ t, 0 < z t)
    (h0 : P * z 0 + a 0 ≤ y + R * a₀)
    (hs : ∀ t, P * z (t + 1) + a (t + 1) ≤ y + R * a t) (haN : 0 ≤ a N) :
    ∑ t ∈ range (N + 1), β ^ t * (Real.log (z t) - Real.log (cH P R y a₀ N)) ≤ 0 := by
  set c := cH P R y a₀ N with hcdef
  set K := kH R a₀ N with hKdef
  have hc : 0 < c := cH_pos hP hR1 hy ha₀ N
  have hPc : P * c = y + (R - 1) * K := P_cH hP N
  have hPz : 0 < P * c := mul_pos hP hc
  have hlog : ∀ t, Real.log (z t) - Real.log c ≤ (z t - c) / c := by
    intro t
    have h := Real.log_le_sub_one_of_pos (div_pos (hz t) hc)
    rw [Real.log_div (hz t).ne' hc.ne'] at h
    have he : z t / c - 1 = (z t - c) / c := by rw [sub_div, div_self hc.ne']
    linarith
  have hS : ∀ n : ℕ, ∑ t ∈ range (n + 1), β ^ t * (P * (z t - c)) ≤
      R * (a₀ - K) - β ^ n * (a n - K) := by
    intro n
    induction n with
    | zero =>
      simp only [zero_add, sum_range_one, pow_zero, one_mul]
      nlinarith [h0, hPc]
    | succ n ih =>
      rw [sum_range_succ]
      have hstep : P * (z (n + 1) - c) ≤ R * (a n - K) - (a (n + 1) - K) := by
        nlinarith [hs n, hPc]
      have hb : 0 < β ^ (n + 1) := pow_pos hβ0 _
      have hpow : β ^ (n + 1) * R = β ^ n := by rw [pow_succ, mul_assoc, hβR, mul_one]
      calc _ ≤ R * (a₀ - K) - β ^ n * (a n - K) +
            β ^ (n + 1) * (R * (a n - K) - (a (n + 1) - K)) :=
            add_le_add ih (mul_le_mul_of_nonneg_left hstep hb.le)
        _ = R * (a₀ - K) - β ^ (n + 1) * (a (n + 1) - K) := by
            linear_combination (a n - K) * hpow
  have hid := kH_identity a₀ hβR hR1 N
  have hsum : ∑ t ∈ range (N + 1), β ^ t * (P * (z t - c)) ≤ 0 := by
    have h1 := hS N
    have e : β ^ N * (a N - K) = β ^ N * a N - β ^ N * K := by ring
    have h2 : 0 ≤ β ^ N * a N := mul_nonneg (pow_pos hβ0 N).le haN
    linarith
  calc ∑ t ∈ range (N + 1), β ^ t * (Real.log (z t) - Real.log c)
      ≤ ∑ t ∈ range (N + 1), β ^ t * (P * (z t - c)) / (P * c) := by
        refine sum_le_sum fun t _ => ?_
        have hb : 0 ≤ β ^ t := (pow_pos hβ0 t).le
        rw [mul_div_assoc, mul_div_mul_left _ _ hP.ne']
        exact mul_le_mul_of_nonneg_left (hlog t) hb
    _ = (∑ t ∈ range (N + 1), β ^ t * (P * (z t - c))) / (P * c) := by rw [sum_div]
    _ ≤ 0 := div_nonpos_iff.2 (Or.inr ⟨hsum, hPz.le⟩)

/-! ## Part B. Passing capital on -/

theorem bequest_stationary_optimal {β R P y a₀ zs : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) (hP : 0 < P) (hzs : 0 < zs) (hbud : P * zs = y + (R - 1) * a₀)
    (z a : ℕ → ℝ) (hz : ∀ t, 0 < z t) (ha : ∀ t, 0 ≤ a t)
    (h0 : P * z 0 + a 0 ≤ y + R * a₀)
    (hs : ∀ t, P * z (t + 1) + a (t + 1) ≤ y + R * a t) (N : ℕ) (hbeq : a₀ ≤ a N) :
    ∑ t ∈ range (N + 1), β ^ t * (Real.log (z t) - Real.log zs) ≤ 0 := by
  have h := (StationaryOwnershipEquilibrium.stationary_dominance hβ0 hβ1 hβR hP hzs hbud z a hz
    ha h0 hs).1 N
  have h1 : 0 ≤ β ^ N / (P * zs) := div_nonneg (pow_pos hβ0 N).le (mul_pos hP hzs).le
  have h2 : β ^ N / (P * zs) * (a₀ - a N) ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨h1, by linarith⟩)
  linarith

/-! ## Part C. Convergence as the horizon grows -/

theorem kH_eq {β R : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R) (N : ℕ) :
    kH R a₀ N = a₀ / (1 - β ^ (N + 1)) := by
  have hβ1 : β < 1 := by nlinarith
  have hb : β ^ (N + 1) < 1 := pow_lt_one₀ hβ0.le hβ1 (Nat.succ_ne_zero N)
  have hbR : β ^ (N + 1) * R ^ (N + 1) = 1 := by rw [← mul_pow, hβR, one_pow]
  unfold kH
  rw [div_eq_div_iff (denom_pos hR1 N).ne' (by linarith)]
  linear_combination (-a₀) * hbR

theorem kH_tendsto {β R : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R) :
    Tendsto (fun N : ℕ => kH R a₀ N) atTop (𝓝 a₀) := by
  have hβ1 : β < 1 := by nlinarith
  have h1 : Tendsto (fun N : ℕ => β ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ => a₀ / (1 - β ^ (N + 1))) atTop (𝓝 (a₀ / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub h1) (by norm_num)
  rw [sub_zero, div_one] at h2
  exact h2.congr fun N => (kH_eq a₀ hβ0 hβR hR1 N).symm

theorem consumption_converges {β R P y : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1)
    (hR1 : 1 < R) :
    Tendsto (fun N : ℕ => cH P R y a₀ N) atTop (𝓝 ((y + (R - 1) * a₀) / P)) :=
  ((tendsto_const_nhds.add (tendsto_const_nhds.mul (kH_tendsto a₀ hβ0 hβR hR1))).div_const P :)

theorem holdings_converge {β R : ℝ} (a₀ : ℝ) (hβ0 : 0 < β) (hβR : β * R = 1) (hR1 : 1 < R)
    (t : ℕ) : Tendsto (fun N : ℕ => aH R a₀ N t) atTop (𝓝 a₀) := by
  have hK := kH_tendsto a₀ hβ0 hβR hR1
  have h := hK.add ((tendsto_const_nhds (x := R ^ (t + 1))).mul
    ((tendsto_const_nhds (x := a₀)).sub hK))
  rw [sub_self, mul_zero, add_zero] at h
  exact h

theorem aggregate_converges {G : Type*} [Fintype G] {β R : ℝ} (a₀ : G → ℝ) (hβ0 : 0 < β)
    (hβR : β * R = 1) (hR1 : 1 < R) (t : ℕ) :
    Tendsto (fun N : ℕ => ∑ h, aH R (a₀ h) N t) atTop (𝓝 (∑ h, a₀ h)) :=
  tendsto_finset_sum _ fun h _ => holdings_converge (a₀ h) hβ0 hβR hR1 t

end HorizonConvergence

end

#print axioms HorizonConvergence.denom_pos
#print axioms HorizonConvergence.kH_mul
#print axioms HorizonConvergence.kH_nonneg
#print axioms HorizonConvergence.P_cH
#print axioms HorizonConvergence.cH_pos
#print axioms HorizonConvergence.horizon_budget0
#print axioms HorizonConvergence.horizon_budget
#print axioms HorizonConvergence.horizon_terminal
#print axioms HorizonConvergence.horizon_nonneg
#print axioms HorizonConvergence.kH_identity
#print axioms HorizonConvergence.horizon_optimal
#print axioms HorizonConvergence.bequest_stationary_optimal
#print axioms HorizonConvergence.kH_eq
#print axioms HorizonConvergence.kH_tendsto
#print axioms HorizonConvergence.consumption_converges
#print axioms HorizonConvergence.holdings_converge
#print axioms HorizonConvergence.aggregate_converges
