/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverRatio

/-!
# Many savers: the stationary split is stable, with a geometric bound near it (Stage 987)

Setting of Stage 986: `κ_i > 0`, `γ > 0`, `0 ≤ λ < 1`, the stationary split `s*` with mass `M*`,
and the factor `ρ < 1`.

* `ratio_path`: if the starting split satisfies `lo s*_i ≤ x_i ≤ hi s*_i` with `lo > 0`, then at
  every date `t` the path satisfies such bounds with `hi_t/lo_t - 1 ≤ ρ^t (hi/lo - 1)`.
* `err_le`: on the simplex, bounds `lo s*_i ≤ x_i ≤ hi s*_i` give
  `|x_i - s*_i| ≤ (hi/lo - 1) s*_i`.
* `interior_rate`: so from such a start, `|x_{t,i} - s*_i| ≤ ρ^t (hi/lo - 1) s*_i` at every date.
* `stable`: the stationary split is stable. For every `ε > 0` there is `δ > 0` such that a path
  starting within `δ` of `s*` in every share stays within `ε` of `s*` in every share at every date.

So the stationary split is locally stable, and the distance to it falls geometrically at the rate
`ρ`. Global convergence from every starting split, including splits with zero shares, is Stage 988.

**Not claimed here.** Convergence from starts on the boundary of the simplex (Stage 988).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverStable
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverMap ManySaverInvariant
  ManySaverRatio

variable {I : Type*} [Fintype I] [Nonempty I]

theorem ratio_path (γ lam : ℝ) (κ ss s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γ lam κ ss = ss)
    (lo hi : ℝ) (hlo : 0 < lo) (hb_lo : ∀ i, lo * ss i ≤ s0 i) (hb_hi : ∀ i, s0 i ≤ hi * ss i) :
    ∀ t : ℕ, ∃ lo' hi' : ℝ, 0 < lo' ∧ (∀ i, lo' * ss i ≤ path γ lam κ s0 t i) ∧
      (∀ i, path γ lam κ s0 t i ≤ hi' * ss i) ∧
      hi' / lo' - 1 ≤ rate γ lam κ (∑ j, κ j * ss j) ^ t * (hi / lo - 1) := by
  have hρ0 := rate_pos γ lam κ ss hγ hl0 hκ hss
  intro t
  induction t with
  | zero => exact ⟨lo, hi, hlo, hb_lo, hb_hi, by simp⟩
  | succ t ih =>
    obtain ⟨l, h, hl, hbl, hbh, hr⟩ := ih
    have hnn : ∀ i, 0 ≤ path γ lam κ s0 t i := fun i =>
      le_trans (mul_nonneg hl.le (hss.1 i)) (hbl i)
    obtain ⟨l', h', hl', hbl', hbh', hr'⟩ :=
      ratio_step γ lam κ ss _ hγ hl0 hl1 hκ hss hf hnn l h hl hbl hbh
    refine ⟨l', h', hl', hbl', hbh', ?_⟩
    rw [pow_succ]
    calc h' / l' - 1 ≤ rate γ lam κ (∑ j, κ j * ss j) * (h / l - 1) := hr'
      _ ≤ rate γ lam κ (∑ j, κ j * ss j) *
            (rate γ lam κ (∑ j, κ j * ss j) ^ t * (hi / lo - 1)) :=
          mul_le_mul_of_nonneg_left hr hρ0.le
      _ = _ := by ring

omit [Nonempty I] in
theorem err_le (ss s : I → ℝ) (hss : Simplex ss) (hs : Simplex s) (lo hi : ℝ) (hlo : 0 < lo)
    (hb_lo : ∀ i, lo * ss i ≤ s i) (hb_hi : ∀ i, s i ≤ hi * ss i) (i : I) :
    |s i - ss i| ≤ (hi / lo - 1) * ss i := by
  have hlo1 : lo ≤ 1 := by
    have h : ∑ j, lo * ss j ≤ ∑ j, s j := sum_le_sum (fun j _ => hb_lo j)
    rw [← mul_sum, hss.2, hs.2, mul_one] at h
    exact h
  have hhi1 : 1 ≤ hi := by
    have h : ∑ j, s j ≤ ∑ j, hi * ss j := sum_le_sum (fun j _ => hb_hi j)
    rw [← mul_sum, hss.2, hs.2, mul_one] at h
    exact h
  have hssi := hss.1 i
  have hgap : hi - lo ≤ hi / lo - 1 := by
    rw [div_sub_one hlo.ne', le_div_iff₀ hlo]
    nlinarith
  rw [abs_le]
  constructor
  · nlinarith [hb_lo i, mul_le_mul_of_nonneg_right hgap hssi]
  · nlinarith [hb_hi i, mul_le_mul_of_nonneg_right hgap hssi]

theorem interior_rate (γ lam : ℝ) (κ ss s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γ lam κ ss = ss)
    (hs0 : Simplex s0) (lo hi : ℝ) (hlo : 0 < lo) (hb_lo : ∀ i, lo * ss i ≤ s0 i)
    (hb_hi : ∀ i, s0 i ≤ hi * ss i) (t : ℕ) (i : I) :
    |path γ lam κ s0 t i - ss i| ≤
      rate γ lam κ (∑ j, κ j * ss j) ^ t * (hi / lo - 1) * ss i := by
  obtain ⟨l, h, hl, hbl, hbh, hr⟩ :=
    ratio_path γ lam κ ss s0 hγ hl0 hl1 hκ hss hf lo hi hlo hb_lo hb_hi t
  have hp := path_simplex γ lam κ s0 hγ.le hl0 hl1.le hκ hs0 t
  exact (err_le ss _ hss hp l h hl hbl hbh i).trans
    (mul_le_mul_of_nonneg_right hr (hss.1 i))

theorem stable (γ lam : ℝ) (κ ss : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γ lam κ ss = ss) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s0 : I → ℝ, Simplex s0 → (∀ i, |s0 i - ss i| ≤ δ) →
      ∀ t i, |path γ lam κ s0 t i - ss i| ≤ ε := by
  set f := cc I γ lam / (1 + γ) with hf_def
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have hfpos : 0 < f := div_pos (cc_pos γ lam hγ hl1) hb
  have hfl : ∀ i, f ≤ ss i := fixed_floor γ lam κ ss hγ.le hl0 hκ hss hf
  have hss1 : ∀ i, ss i ≤ 1 := fun i => by
    have := single_le_sum (fun j _ => hss.1 j) (mem_univ i)
    rw [hss.2] at this
    exact this
  have hρ0 := rate_pos γ lam κ ss hγ hl0 hκ hss
  have hρ1 := rate_lt_one γ lam κ ss hγ hl1 hκ hss hf
  refine ⟨min (f / 2) (ε * f / 4), lt_min (by linarith) (by positivity), ?_⟩
  intro s0 hs0 hd t i
  set δ := min (f / 2) (ε * f / 4) with hδ_def
  have hδ1 : δ ≤ f / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε * f / 4 := min_le_right _ _
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  set u := δ / f with hu_def
  have hu0 : 0 < u := div_pos hδ0 hfpos
  have hu1 : u ≤ 1 / 2 := by rw [hu_def, div_le_iff₀ hfpos]; linarith
  have hu2 : u ≤ ε / 4 := by rw [hu_def, div_le_iff₀ hfpos]; linarith
  -- `δ ≤ u s*_j` for every `j`.
  have hδu : ∀ j, δ ≤ u * ss j := fun j => by
    have : u * f ≤ u * ss j := mul_le_mul_of_nonneg_left (hfl j) hu0.le
    rw [hu_def, div_mul_cancel₀ δ hfpos.ne'] at this
    exact this
  have hlo : ∀ j, (1 - u) * ss j ≤ s0 j := fun j => by
    have := (abs_le.1 (hd j)).1
    nlinarith [hδu j]
  have hhi : ∀ j, s0 j ≤ (1 + u) * ss j := fun j => by
    have := (abs_le.1 (hd j)).2
    nlinarith [hδu j]
  have hlo0 : 0 < 1 - u := by linarith
  have h := interior_rate γ lam κ ss s0 hγ hl0 hl1 hκ hss hf hs0 (1 - u) (1 + u) hlo0 hlo hhi t i
  have hq : (1 + u) / (1 - u) - 1 ≤ ε := by
    rw [div_sub_one hlo0.ne', div_le_iff₀ hlo0]
    nlinarith
  have hq0 : 0 ≤ (1 + u) / (1 - u) - 1 := by
    rw [div_sub_one hlo0.ne']; exact div_nonneg (by linarith) hlo0.le
  have hρt : rate γ lam κ (∑ j, κ j * ss j) ^ t ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  calc |path γ lam κ s0 t i - ss i|
      ≤ rate γ lam κ (∑ j, κ j * ss j) ^ t * ((1 + u) / (1 - u) - 1) * ss i := h
    _ ≤ 1 * ε * 1 := by
        apply mul_le_mul (mul_le_mul hρt hq hq0 zero_le_one) (hss1 i) (hss.1 i)
        positivity
    _ = ε := by ring

end ManySaverStable

#print axioms ManySaverStable.ratio_path
#print axioms ManySaverStable.err_le
#print axioms ManySaverStable.interior_rate
#print axioms ManySaverStable.stable
