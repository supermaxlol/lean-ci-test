/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseyConcave

/-!
# Euler plus transversality is enough for optimality, with partial depreciation (Stage 980)

Resources `f(K) = A K^α + (1-δ)K` (Stage 979), log utility, discount `0 < β < 1`. A path of
capital `k` from `K_0` gives consumption `c_t = f(k_t) - k_{t+1}`.

Take a candidate path `k^p` with positive capital and consumption that satisfies the Euler
equation `c^p_{t+1} = β R(k^p_{t+1}) c^p_t`. Take any other path `k` from the same `K_0` with
positive capital and consumption.

* `gain_bound`: the discounted utility gain of `k` over `k^p` up to `T` is at most
  `-β^T (k_{T+1} - k^p_{T+1}) / c^p_T`.
* `gain_le_tail`: so it is at most `β^T k^p_{T+1} / c^p_T`.
* `optimal`: if also `β^T k^p_{T+1} / c^p_T → 0` (transversality) and both utility sums
  converge, no other path does better.

This is the sufficiency half of the Ramsey problem with partial depreciation. Unlike Stage 947
(full depreciation), it does not need a closed-form path.

**Not claimed here.** That an Euler path with transversality exists from every `K_0`.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace RamseySufficient
open ModifiedGoldenRule DepreciationGolden TransitionOptimal RamseyConcave

def cons (α A δ : ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ := fK α A δ (k t) - k (t + 1)

theorem gain_bound (α A β δ K0 : ℝ) (kp kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hkp0 : kp 0 = K0) (hkk0 : kk 0 = K0) (hkp : ∀ t, 0 < kp t)
    (hkk : ∀ t, 0 < kk t) (hcp : ∀ t, 0 < cons α A δ kp t) (hcc : ∀ t, 0 < cons α A δ kk t)
    (heu : ∀ t, cons α A δ kp (t + 1) = β * rgross α A δ (kp (t + 1)) * cons α A δ kp t)
    (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t *
        (Real.log (cons α A δ kk t) - Real.log (cons α A δ kp t)) ≤
      -(β ^ T * (kk (T + 1) - kp (T + 1)) / cons α A δ kp T) := by
  induction T with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul]
    have hl := log_diff_le _ _ (hcc 0) (hcp 0)
    have key : cons α A δ kk 0 - cons α A δ kp 0 = -(kk 1 - kp 1) := by
      show fK α A δ (kk 0) - kk 1 - (fK α A δ (kp 0) - kp 1) = _
      rw [hkk0, hkp0]; ring
    rw [key, neg_div] at hl
    exact hl
  | succ T ih =>
    rw [sum_range_succ]
    have hx := hcp T
    have hy := hcp (T + 1)
    have hbp : 0 ≤ β ^ (T + 1) := pow_nonneg hβ.le _
    have hR : 0 < rgross α A δ (kp (T + 1)) := by
      by_contra hneg
      have h0 := not_lt.1 hneg
      have : β * rgross α A δ (kp (T + 1)) * cons α A δ kp T ≤ 0 := by
        nlinarith [mul_pos hβ hx]
      rw [← heu T] at this
      linarith
    have hconc := fK_concave α A δ (kk (T + 1)) (kp (T + 1)) hα hα1 hA (hkk _) (hkp _)
    have hdiff : cons α A δ kk (T + 1) - cons α A δ kp (T + 1) ≤
        rgross α A δ (kp (T + 1)) * (kk (T + 1) - kp (T + 1)) -
          (kk (T + 1 + 1) - kp (T + 1 + 1)) := by
      unfold cons; linarith
    have hl := log_diff_le _ _ (hcc (T + 1)) hy
    have h1 : β ^ (T + 1) * (Real.log (cons α A δ kk (T + 1)) -
        Real.log (cons α A δ kp (T + 1))) ≤
        β ^ (T + 1) * ((rgross α A δ (kp (T + 1)) * (kk (T + 1) - kp (T + 1)) -
          (kk (T + 1 + 1) - kp (T + 1 + 1))) / cons α A δ kp (T + 1)) :=
      mul_le_mul_of_nonneg_left (hl.trans (div_le_div_of_nonneg_right hdiff hy.le)) hbp
    have h2 : β ^ (T + 1) * ((rgross α A δ (kp (T + 1)) * (kk (T + 1) - kp (T + 1)) -
          (kk (T + 1 + 1) - kp (T + 1 + 1))) / cons α A δ kp (T + 1)) =
        β ^ T * (kk (T + 1) - kp (T + 1)) / cons α A δ kp T -
          β ^ (T + 1) * (kk (T + 1 + 1) - kp (T + 1 + 1)) / cons α A δ kp (T + 1) := by
      have h3 := hR.ne'
      have h4 := hx.ne'
      have h5 := hβ.ne'
      rw [heu T]
      field_simp
      ring
    linarith

theorem gain_le_tail (α A β δ K0 : ℝ) (kp kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hkp0 : kp 0 = K0) (hkk0 : kk 0 = K0) (hkp : ∀ t, 0 < kp t)
    (hkk : ∀ t, 0 < kk t) (hcp : ∀ t, 0 < cons α A δ kp t) (hcc : ∀ t, 0 < cons α A δ kk t)
    (heu : ∀ t, cons α A δ kp (t + 1) = β * rgross α A δ (kp (t + 1)) * cons α A δ kp t)
    (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t *
        (Real.log (cons α A δ kk t) - Real.log (cons α A δ kp t)) ≤
      β ^ T * kp (T + 1) / cons α A δ kp T := by
  have hg := gain_bound α A β δ K0 kp kk hα hα1 hA hβ hkp0 hkk0 hkp hkk hcp hcc heu T
  have hpos : 0 ≤ β ^ T * kk (T + 1) / cons α A δ kp T :=
    div_nonneg (mul_nonneg (pow_nonneg hβ.le _) (hkk _).le) (hcp T).le
  have e : -(β ^ T * (kk (T + 1) - kp (T + 1)) / cons α A δ kp T) =
      β ^ T * kp (T + 1) / cons α A δ kp T - β ^ T * kk (T + 1) / cons α A δ kp T := by ring
  linarith

theorem optimal (α A β δ K0 : ℝ) (kp kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hkp0 : kp 0 = K0) (hkk0 : kk 0 = K0) (hkp : ∀ t, 0 < kp t)
    (hkk : ∀ t, 0 < kk t) (hcp : ∀ t, 0 < cons α A δ kp t) (hcc : ∀ t, 0 < cons α A δ kk t)
    (heu : ∀ t, cons α A δ kp (t + 1) = β * rgross α A δ (kp (t + 1)) * cons α A δ kp t)
    (htvc : Tendsto (fun T : ℕ => β ^ T * kp (T + 1) / cons α A δ kp T) atTop (𝓝 0))
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (cons α A δ kp t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (cons α A δ kk t)) atTop (𝓝 U')) :
    U' ≤ U := by
  have hD : Tendsto (fun T : ℕ => ∑ t ∈ range (T + 1), β ^ t *
      (Real.log (cons α A δ kk t) - Real.log (cons α A δ kp t))) atTop (𝓝 (U' - U)) := by
    have h := (hU'.comp (tendsto_add_atTop_nat 1)).sub (hU.comp (tendsto_add_atTop_nat 1))
    refine h.congr (fun T => ?_)
    simp only [Function.comp, ← sum_sub_distrib, mul_sub]
  have := le_of_tendsto_of_tendsto' hD htvc
    (fun T => gain_le_tail α A β δ K0 kp kk hα hα1 hA hβ hkp0 hkk0 hkp hkk hcp hcc heu T)
  linarith

end RamseySufficient

#print axioms RamseySufficient.gain_bound
#print axioms RamseySufficient.gain_le_tail
#print axioms RamseySufficient.optimal
