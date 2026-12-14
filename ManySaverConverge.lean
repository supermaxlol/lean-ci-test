/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverStable

/-!
# Many savers: the share path reaches the stationary split from any start (Stage 988)

Setting of Stages 984–987: `n` households save fixed fractions `κ_i > 0`, new issuance grows the
share base by `γ > 0`, and the part `1 - λ > 0` of it is shared equally. Let `f = c / (1 + γ)`
be the equal-issuance floor of Stage 985 and `ρ < 1` the factor of Stage 986.

* `path_shift`: the path from `x_0` read from date `k` on is the path from `x_k`.
* `global_rate`: from every starting split on the simplex, including splits where some households
  hold nothing, `|x_{t+1,i} - s*_i| ≤ ρ^t (1/f² - 1) s*_i` at every date. The bound does not depend
  on the start.
* `converges`: so every share converges to its stationary value.
* `converges_unique`: there is exactly one stationary split, and every path on the simplex
  converges to it.
* `three_converges`: the case of three households.

This answers the question left open by Stages 964 and 969: with any number of savers, the unique
stationary split is reached from any start, at a geometric rate. The two-saver result of Stage 964
is the case `n = 2`.

**Not claimed here.** Convergence when saving fractions change over time (Stage 991), when some
household saves nothing, or when `γ = 0` or `λ = 1` (Stage 989 shows what fails there).
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ManySaverConverge
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverMap ManySaverInvariant
  ManySaverRatio ManySaverStable

variable {I : Type*} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem path_shift (γ lam : ℝ) (κ s0 : I → ℝ) (k t : ℕ) :
    path γ lam κ s0 (t + k) = path γ lam κ (path γ lam κ s0 k) t := by
  induction t with
  | zero => simp [path, pathK]
  | succ t ih =>
    rw [show t + 1 + k = (t + k) + 1 by ring, path_succ, ih, path_succ]

omit [Nonempty I] in
theorem le_one_of_simplex (s : I → ℝ) (hs : Simplex s) (i : I) : s i ≤ 1 := by
  have := single_le_sum (fun j _ => hs.1 j) (mem_univ i)
  rwa [hs.2] at this

theorem global_rate (γ lam : ℝ) (κ ss s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γ lam κ ss = ss)
    (hs0 : Simplex s0) (t : ℕ) (i : I) :
    |path γ lam κ s0 (t + 1) i - ss i| ≤
      rate γ lam κ (∑ j, κ j * ss j) ^ t * (1 / (cc I γ lam / (1 + γ)) ^ 2 - 1) * ss i := by
  set f := cc I γ lam / (1 + γ) with hf_def
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have hfpos : 0 < f := div_pos (cc_pos γ lam hγ hl1) hb
  have hfl : ∀ i, f ≤ ss i := fixed_floor γ lam κ ss hγ.le hl0 hκ hss hf
  set s1 := path γ lam κ s0 1 with hs1_def
  have hs1 : Simplex s1 := path_simplex γ lam κ s0 hγ.le hl0 hl1.le hκ hs0 1
  have hs1f : ∀ j, f ≤ s1 j := fun j => path_floor γ lam κ s0 hγ.le hl0 hl1.le hκ hs0 0 j
  have hlo : ∀ j, f * ss j ≤ s1 j := fun j =>
    le_trans (mul_le_of_le_one_right hfpos.le (le_one_of_simplex ss hss j)) (hs1f j)
  have hhi : ∀ j, s1 j ≤ (1 / f) * ss j := fun j => by
    have h1 : 1 ≤ (1 / f) * ss j := by
      rw [one_div, ← div_eq_inv_mul, one_le_div hfpos]; exact hfl j
    exact (le_one_of_simplex s1 hs1 j).trans h1
  have h := interior_rate γ lam κ ss s1 hγ hl0 hl1 hκ hss hf hs1 f (1 / f) hfpos hlo hhi t i
  rw [← path_shift] at h
  have e : 1 / f / f = 1 / f ^ 2 := by ring
  rwa [e] at h

theorem converges (γ lam : ℝ) (κ ss s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γ lam κ ss = ss)
    (hs0 : Simplex s0) (i : I) :
    Tendsto (fun t => path γ lam κ s0 t i) atTop (𝓝 (ss i)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  set C := (1 / (cc I γ lam / (1 + γ)) ^ 2 - 1) * ss i
  set ρ := rate γ lam κ (∑ j, κ j * ss j)
  have hρ0 := rate_pos γ lam κ ss hγ hl0 hκ hss
  have hρ1 := rate_lt_one γ lam κ ss hγ hl1 hκ hss hf
  have hlim : Tendsto (fun t : ℕ => ρ ^ t * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hlim
  rw [Real.norm_eq_abs]
  have := global_rate γ lam κ ss s0 hγ hl0 hl1 hκ hss hf hs0 t i
  calc |path γ lam κ s0 (t + 1) i - ss i| ≤ _ := this
    _ = ρ ^ t * C := by ring

theorem converges_unique (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    ∃! ss : I → ℝ, Simplex ss ∧ stepK γ lam κ ss = ss ∧
      ∀ s0 : I → ℝ, Simplex s0 → ∀ i, Tendsto (fun t => path γ lam κ s0 t i) atTop (𝓝 (ss i)) := by
  obtain ⟨ss, ⟨hss, hf⟩, huniq⟩ := exists_unique_fixed γ lam κ hγ hl0 hl1 hκ
  exact ⟨ss, ⟨hss, hf, fun s0 hs0 i => converges γ lam κ ss s0 hγ hl0 hl1 hκ hss hf hs0 i⟩,
    fun s' h' => huniq s' ⟨h'.1, h'.2.1⟩⟩

theorem three_converges (γ lam : ℝ) (κ : Fin 3 → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) :
    ∃! ss : Fin 3 → ℝ, Simplex ss ∧ stepK γ lam κ ss = ss ∧
      ∀ s0 : Fin 3 → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => path γ lam κ s0 t i) atTop (𝓝 (ss i)) :=
  converges_unique γ lam κ hγ hl0 hl1 hκ

end ManySaverConverge

#print axioms ManySaverConverge.path_shift
#print axioms ManySaverConverge.le_one_of_simplex
#print axioms ManySaverConverge.global_rate
#print axioms ManySaverConverge.converges
#print axioms ManySaverConverge.converges_unique
#print axioms ManySaverConverge.three_converges
