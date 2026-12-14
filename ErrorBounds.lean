/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ContribContraction
import WealthSavingContraction

/-!
# Error bounds (Stage 1091)

A map `T` on a metric space is a contraction with factor `K < 1` and has a fixed point `xs`.

* `a_posteriori`: for any point `x`, `dist x xs ≤ dist x (T x) / (1 - K)`. One step of the
  algorithm, observed, bounds the remaining error.
* `a_priori`: after `n` steps, `dist (T^[n] x) xs ≤ K ^ n * dist x xs`.
* `steps_suffice`: given a tolerance `ε > 0`, some number of steps brings the error below it.

**Built on earlier stages.** The ownership-share map contracts in one step (Stage 608,
`contract_608`). Wealth-dependent saving has a unique, globally attracting fixed point (Stage 376).

**Not claimed here.** That a particular economic map has a known contraction factor; each use must
supply `K`.
-/

noncomputable section
open Filter Topology

namespace ErrorBounds

variable {X : Type*} [MetricSpace X]

theorem a_posteriori {T : X → X} {K : ℝ} (hK : K < 1)
    (hT : ∀ x y, dist (T x) (T y) ≤ K * dist x y) {xs : X} (hxs : T xs = xs) (x : X) :
    dist x xs ≤ dist x (T x) / (1 - K) := by
  have h1 : dist x xs ≤ dist x (T x) + dist (T x) xs := dist_triangle _ _ _
  have h2 : dist (T x) xs ≤ K * dist x xs := by simpa [hxs] using hT x xs
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem a_priori {T : X → X} {K : ℝ} (hT : ∀ x y, dist (T x) (T y) ≤ K * dist x y)
    (hK0 : 0 ≤ K) {xs : X} (hxs : T xs = xs) (x : X) (n : ℕ) :
    dist (T^[n] x) xs ≤ K ^ n * dist x xs := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc dist (T (T^[m] x)) xs = dist (T (T^[m] x)) (T xs) := by rw [hxs]
      _ ≤ K * dist (T^[m] x) xs := hT _ _
      _ ≤ K * (K ^ m * dist x xs) := mul_le_mul_of_nonneg_left ih hK0
      _ = K ^ m * K * dist x xs := by ring

theorem steps_suffice {T : X → X} {K : ℝ} (hT : ∀ x y, dist (T x) (T y) ≤ K * dist x y)
    (hK0 : 0 ≤ K) (hK : K < 1) {xs : X} (hxs : T xs = xs) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, dist (T^[n] x) xs < ε := by
  have hp : Tendsto (fun n : ℕ => K ^ n * dist x xs) atTop (𝓝 (0 * dist x xs)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK).mul_const _
  rw [zero_mul] at hp
  obtain ⟨n, hn⟩ := (hp.eventually (gt_mem_nhds hε)).exists
  exact ⟨n, lt_of_le_of_lt (a_priori hT hK0 hxs x n) hn⟩

alias contract_608 := ContribContraction.contract

end ErrorBounds

#print axioms ErrorBounds.a_posteriori
#print axioms ErrorBounds.a_priori
#print axioms ErrorBounds.steps_suffice
