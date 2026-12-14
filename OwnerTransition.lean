/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# A log owner saves the share β along any return path (Stage 1116)

An owner holds wealth `W_t` at date `t`, consumes `c_t`, and owns the rest, `W_t - c_t ≥ 0`,
which returns `R_{t+1} > 0` gross at the next date: `W_{t+1} = R_{t+1} (W_t - c_t)`. The returns
are any positive sequence: they may rise and fall along a transition. Borrowing is not allowed.
Utility is `∑ β^t log c_t` with `0 < β < 1`.

**Results.**
* `budget`: every plan meets `∑_{t<n} c_t / D_t + W_n / D_n = W_0`, where `D_t` is the product of
  the returns up to `t`.
* `policy_plan`, `policy_wealth`: consuming `(1 - β) W_t` and owning `β W_t` is a plan, with
  `W_t = β^t D_t W_0`.
* `policy_euler`: it meets the Euler equation `c_{t+1} = β R_{t+1} c_t` at every date.
* `gain_bound`: every other plan gains at most `β^n / (1 - β)` in discounted log utility up to
  date `n`.
* `policy_optimal`: so if both utilities converge, no plan beats the policy.

**What this closes.** Stage 670 and Stage 671 show the rate `1 - β` only as the limit of
finite-horizon rates. Stage 947 shows optimality for the planner's path with full depreciation.
Here the owner's rule is optimal on the infinite horizon against every plan, for every positive
return path, with no link to a technology. This is what a saving owner faces off the stationary
state, where Stage 1106 pinned saving only at the stationary state.

**Built on.** The method of Stage 947 (telescoping `log x - log y ≤ (x - y) / y` against the
budget). Its lemmas are stated for the planner's path with full depreciation and do not cover a
general return path, so the short argument is written for this case. Stage 671 gives the
finite-horizon rate that this stage takes to the infinite horizon.

Status: **PROVED.**

**Not claimed here.** Labour income during the transition (the owner here lives on returns).
Uncertain returns along the path. Other utilities.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace OwnerTransition

/-- Product of the returns from date 1 to date `t`. -/
def D (R : ℕ → ℝ) (t : ℕ) : ℝ := ∏ j ∈ range t, R (j + 1)

theorem D_succ (R : ℕ → ℝ) (t : ℕ) : D R (t + 1) = D R t * R (t + 1) := by
  unfold D; rw [prod_range_succ]

theorem D_pos {R : ℕ → ℝ} (hR : ∀ t, 0 < R t) (t : ℕ) : 0 < D R t :=
  prod_pos fun j _ => hR (j + 1)

/-- A feasible plan from wealth `W0`. -/
structure Plan (R : ℕ → ℝ) (W0 : ℝ) (W c : ℕ → ℝ) : Prop where
  w0 : W 0 = W0
  law : ∀ t, W (t + 1) = R (t + 1) * (W t - c t)
  pos : ∀ t, 0 < c t
  nb : ∀ t, c t ≤ W t

theorem Plan.wealth_nonneg {R : ℕ → ℝ} (hR : ∀ t, 0 < R t) {W0 : ℝ} (hW0 : 0 < W0)
    {W c : ℕ → ℝ} (P : Plan R W0 W c) : ∀ t, 0 ≤ W t
  | 0 => by rw [P.w0]; exact hW0.le
  | t + 1 => by rw [P.law t]; exact mul_nonneg (hR _).le (by linarith [P.nb t])

/-- **The budget in present value.** -/
theorem budget {R : ℕ → ℝ} (hR : ∀ t, 0 < R t) {W0 : ℝ} {W c : ℕ → ℝ} (P : Plan R W0 W c) :
    ∀ n, ∑ t ∈ range n, c t / D R t + W n / D R n = W0 := by
  intro n
  induction n with
  | zero => simp [D, P.w0]
  | succ n ih =>
    rw [sum_range_succ, P.law n, D_succ]
    have h1 := D_pos hR n
    have h2 := hR (n + 1)
    rw [← ih]
    field_simp
    ring

/-- The owner's rule: wealth `β^t D_t W0`. -/
def polW (β W0 : ℝ) (R : ℕ → ℝ) (t : ℕ) : ℝ := β ^ t * D R t * W0

/-- The owner's rule: consume `(1 - β)` of wealth. -/
def polC (β W0 : ℝ) (R : ℕ → ℝ) (t : ℕ) : ℝ := (1 - β) * polW β W0 R t

theorem policy_plan {R : ℕ → ℝ} (hR : ∀ t, 0 < R t) {β W0 : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hW0 : 0 < W0) : Plan R W0 (polW β W0 R) (polC β W0 R) where
  w0 := by simp [polW, D]
  law t := by unfold polC polW; rw [D_succ, pow_succ]; ring
  pos t := mul_pos (by linarith) (mul_pos (mul_pos (pow_pos hβ t) (D_pos hR t)) hW0)
  nb t := by
    unfold polC
    have := mul_pos (mul_pos (pow_pos hβ t) (D_pos hR t)) hW0
    unfold polW
    nlinarith

theorem policy_euler (β W0 : ℝ) (R : ℕ → ℝ) (t : ℕ) :
    polC β W0 R (t + 1) = β * R (t + 1) * polC β W0 R t := by
  unfold polC polW; rw [D_succ, pow_succ]; ring

/-- **No plan gains more than `β^n / (1 - β)` up to date `n`.** -/
theorem gain_bound {R : ℕ → ℝ} (hR : ∀ t, 0 < R t) {β W0 : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hW0 : 0 < W0) {W c : ℕ → ℝ} (P : Plan R W0 W c) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c t) - Real.log (polC β W0 R t)) ≤ β ^ n / (1 - β) := by
  have h1 : 0 < 1 - β := by linarith
  have Q := policy_plan hR hβ hβ1 hW0
  have hterm : ∀ t, β ^ t * (Real.log (c t) - Real.log (polC β W0 R t)) ≤
      (c t / D R t - polC β W0 R t / D R t) / ((1 - β) * W0) := by
    intro t
    have hp := Q.pos t
    have hD := D_pos hR t
    have hl : Real.log (c t) - Real.log (polC β W0 R t) ≤ c t / polC β W0 R t - 1 := by
      rw [← Real.log_div (P.pos t).ne' hp.ne']
      exact Real.log_le_sub_one_of_pos (div_pos (P.pos t) hp)
    have hb := pow_pos hβ t
    calc β ^ t * (Real.log (c t) - Real.log (polC β W0 R t))
        ≤ β ^ t * (c t / polC β W0 R t - 1) := mul_le_mul_of_nonneg_left hl hb.le
      _ = (c t / D R t - polC β W0 R t / D R t) / ((1 - β) * W0) := by
          unfold polC polW
          field_simp
  calc ∑ t ∈ range n, β ^ t * (Real.log (c t) - Real.log (polC β W0 R t))
      ≤ ∑ t ∈ range n, (c t / D R t - polC β W0 R t / D R t) / ((1 - β) * W0) :=
        sum_le_sum fun t _ => hterm t
    _ = ((∑ t ∈ range n, c t / D R t) - ∑ t ∈ range n, polC β W0 R t / D R t) /
          ((1 - β) * W0) := by rw [← sum_div, sum_sub_distrib]
    _ = (polW β W0 R n / D R n - W n / D R n) / ((1 - β) * W0) := by
        have e1 := budget hR P n
        have e2 := budget hR Q n
        congr 1
        linarith
    _ ≤ (polW β W0 R n / D R n) / ((1 - β) * W0) := by
        apply div_le_div_of_nonneg_right _ (mul_pos h1 hW0).le
        have := div_nonneg (P.wealth_nonneg hR hW0 n) (D_pos hR n).le
        linarith
    _ = β ^ n / (1 - β) := by
        unfold polW
        have := D_pos hR n
        field_simp

/-- **The owner's rule is optimal.** If both discounted utilities converge, no plan beats it. -/
theorem policy_optimal {R : ℕ → ℝ} (hR : ∀ t, 0 < R t) {β W0 : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hW0 : 0 < W0) {W c : ℕ → ℝ} (P : Plan R W0 W c) {U U' : ℝ}
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (polC β W0 R t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (c t)) atTop (𝓝 U')) :
    U' ≤ U := by
  have h1 : 0 < 1 - β := by linarith
  have hg : Tendsto (fun n => β ^ n / (1 - β)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).div_const (1 - β)
    rwa [zero_div] at this
  have hd := hU'.sub hU
  have hle : U' - U ≤ 0 := by
    refine le_of_tendsto_of_tendsto hd hg (Eventually.of_forall fun n => ?_)
    have := gain_bound hR hβ hβ1 hW0 P n
    simp only [mul_sub, sum_sub_distrib] at this
    exact this
  linarith

end OwnerTransition

#print axioms OwnerTransition.budget
#print axioms OwnerTransition.policy_euler
#print axioms OwnerTransition.gain_bound
#print axioms OwnerTransition.policy_optimal
