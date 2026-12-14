/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverConverge

/-!
# Many savers with saving fractions that change over time: paths forget where they started (Stage 991)

Setting of Stages 984 to 990, except that the saving fractions may change from date to date:
`κ_t : I → ℝ`, with `0 < κmin ≤ κ_{t,i} ≤ κmax` at every date. There may be no stationary split at
all. The question is whether two paths that face the same fractions forget their starting splits.

* `pair_step`: one step of the map with any positive fractions. If two splits `x`, `y` on the
  simplex satisfy `lo y_i ≤ x_i ≤ hi y_i`, the next splits satisfy such bounds with
  `hi'/lo' - 1 ≤ (1 - η)(hi/lo - 1)`, for any `η` in `[0, 1]` that bounds the weight on a
  household's own share.
* `eta_uniform`: the number `η = c κmin / ((1 + λγ) κmax + c κmin)`, with `c = (1 - λ)γ/n`, works
  for every split on the simplex and every date. It lies in `(0, 1)` when `γ > 0` and `λ < 1`.
* `path_simplex`: the path stays on the simplex with changing fractions.
* `pair_path`: from bounds at a date `t0`, the bounds at date `t0 + t` satisfy
  `hi/lo - 1 ≤ (1 - η)^t` times the starting value.
* `forget_rate`: for any two starting splits on the simplex,
  `|x_{t+1,i} - y_{t+1,i}| ≤ (1 - η)^t (1/f^2 - 1)` with `f = c/(1 + γ)`.
* `forget`: so the gap between the two paths tends to zero in every share.

So with bounded saving fractions the distribution of ownership forgets its starting point at a
geometric rate, even when the fractions keep moving and no stationary split exists. With constant
fractions this gives back the convergence of Stage 988.

**Not claimed here.** Convergence of each path to a limit when the fractions do not settle down.
Fractions that tend to zero or grow without bound. Saving fractions chosen by households (Stage
992).
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ManySaverForget
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverMap ManySaverInvariant
  ManySaverStable ManySaverConverge

variable {I : Type*} [Fintype I] [Nonempty I]

theorem pair_step (γ lam : ℝ) (κ x y : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hκ : ∀ i, 0 < κ i) (hx : Simplex x) (hy : Simplex y) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ i, η * ((1 + lam * γ) * κ i * y i) ≤ (1 - η) * (cc I γ lam * ∑ j, κ j * y j))
    (lo hi : ℝ) (hlo : 0 < lo) (hb_lo : ∀ i, lo * y i ≤ x i) (hb_hi : ∀ i, x i ≤ hi * y i) :
    ∃ lo' hi', 0 < lo' ∧ (∀ i, lo' * stepK γ lam κ y i ≤ stepK γ lam κ x i) ∧
      (∀ i, stepK γ lam κ x i ≤ hi' * stepK γ lam κ y i) ∧
      hi' / lo' - 1 ≤ (1 - η) * (hi / lo - 1) := by
  have hMx := mass_pos κ x hκ hx
  have hMy := mass_pos κ y hκ hy
  have hMx0 := hMx
  have hMy0 := hMy
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have ha0 : 0 ≤ 1 + lam * γ := by have := mul_nonneg hl0 hγ; linarith
  obtain ⟨Mx, hMxdef⟩ : ∃ m, m = ∑ j, κ j * x j := ⟨_, rfl⟩
  obtain ⟨My, hMydef⟩ : ∃ m, m = ∑ j, κ j * y j := ⟨_, rfl⟩
  rw [← hMxdef] at hMx
  rw [← hMydef] at hMy hη
  have hqlo : lo * My ≤ Mx := by
    rw [hMydef, hMxdef, mul_sum]
    exact sum_le_sum (fun j _ => by nlinarith [mul_le_mul_of_nonneg_left (hb_lo j) (hκ j).le])
  have hqhi : Mx ≤ hi * My := by
    rw [hMydef, hMxdef, mul_sum]
    exact sum_le_sum (fun j _ => by nlinarith [mul_le_mul_of_nonneg_left (hb_hi j) (hκ j).le])
  have hlohi : lo ≤ hi := by nlinarith
  have hA : lo * My ≤ (1 - η) * lo * My + η * Mx := by
    nlinarith [mul_le_mul_of_nonneg_left hqlo hη0]
  have hApos : 0 < (1 - η) * lo * My + η * Mx := lt_of_lt_of_le (mul_pos hlo hMy) hA
  refine ⟨((1 - η) * lo * My + η * Mx) / Mx, ((1 - η) * hi * My + η * Mx) / Mx,
    div_pos hApos hMx, fun i => ?_, fun i => ?_, ?_⟩
  · have hai : 0 ≤ (1 + lam * γ) * κ i := mul_nonneg ha0 (hκ i).le
    have key : ((1 - η) * lo * My + η * Mx) * lin γ lam κ y i ≤ My * lin γ lam κ x i := by
      unfold lin
      rw [← hMxdef, ← hMydef]
      nlinarith [mul_nonneg (sub_nonneg.2 hqlo) (sub_nonneg.2 (hη i)),
        mul_le_mul_of_nonneg_left (hb_lo i) (mul_nonneg hai hMy.le)]
    rw [step_lin γ lam κ y hγ hMy0, step_lin γ lam κ x hγ hMx0, ← hMxdef,
      ← hMydef, div_mul_div_comm,
      div_le_div_iff₀ (mul_pos hMx (mul_pos hb hMy)) (mul_pos hb hMx)]
    nlinarith [mul_le_mul_of_nonneg_right key (mul_pos hb hMx).le]
  · have hai : 0 ≤ (1 + lam * γ) * κ i := mul_nonneg ha0 (hκ i).le
    have key : My * lin γ lam κ x i ≤ ((1 - η) * hi * My + η * Mx) * lin γ lam κ y i := by
      unfold lin
      rw [← hMxdef, ← hMydef]
      nlinarith [mul_nonneg (sub_nonneg.2 hqhi) (sub_nonneg.2 (hη i)),
        mul_le_mul_of_nonneg_left (hb_hi i) (mul_nonneg hai hMy.le)]
    rw [step_lin γ lam κ y hγ hMy0, step_lin γ lam κ x hγ hMx0, ← hMxdef,
      ← hMydef, div_mul_div_comm,
      div_le_div_iff₀ (mul_pos hb hMx) (mul_pos hMx (mul_pos hb hMy))]
    nlinarith [mul_le_mul_of_nonneg_right key (mul_pos hb hMx).le]
  · have e : ((1 - η) * hi * My + η * Mx) / Mx / (((1 - η) * lo * My + η * Mx) / Mx) =
        ((1 - η) * hi * My + η * Mx) / ((1 - η) * lo * My + η * Mx) := by
      have hMxne := hMx.ne'
      have hAne := hApos.ne'
      exact div_div_div_cancel_right₀ hMxne _ _
    rw [e, div_sub_one hApos.ne', div_le_iff₀ hApos]
    have hD0 : 0 ≤ (1 - η) * (hi / lo - 1) := by
      apply mul_nonneg (by linarith)
      rw [sub_nonneg, le_div_iff₀ hlo]
      linarith
    have hh : hi / lo * lo = hi := by
      exact div_mul_cancel₀ hi hlo.ne'
    have hD : (1 - η) * (hi / lo - 1) * (lo * My) = (1 - η) * (hi - lo) * My := by
      calc (1 - η) * (hi / lo - 1) * (lo * My) = (1 - η) * (hi / lo * lo - lo) * My := by ring
        _ = (1 - η) * (hi - lo) * My := by rw [hh]
    nlinarith [mul_le_mul_of_nonneg_left hA hD0]

theorem eta_uniform (γ lam : ℝ) (κ y : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (kmin kmax : ℝ) (hk0 : 0 < kmin) (hlo : ∀ i, kmin ≤ κ i) (hhi : ∀ i, κ i ≤ kmax)
    (hy : Simplex y) (i : I) :
    cc I γ lam * kmin / ((1 + lam * γ) * kmax + cc I γ lam * kmin) *
        ((1 + lam * γ) * κ i * y i) ≤
      (1 - cc I γ lam * kmin / ((1 + lam * γ) * kmax + cc I γ lam * kmin)) *
        (cc I γ lam * ∑ j, κ j * y j) := by
  have hc := cc_nonneg (I := I) γ lam hγ hl1
  have ha : 1 ≤ 1 + lam * γ := by have := mul_nonneg hl0 hγ; linarith
  have hkmax : kmin ≤ kmax := (hlo i).trans (hhi i)
  have hD : 0 < (1 + lam * γ) * kmax + cc I γ lam * kmin := by
    have : 0 < (1 + lam * γ) * kmax := mul_pos (by linarith) (by linarith)
    nlinarith [mul_nonneg hc hk0.le]
  have hy1 := le_one_of_simplex y hy i
  have hki : κ i * y i ≤ kmax := by
    nlinarith [mul_le_mul_of_nonneg_left hy1 (hk0.trans_le (hlo i)).le, hy.1 i, hhi i]
  have hM : kmin ≤ ∑ j, κ j * y j := by
    have h : ∑ j, kmin * y j ≤ ∑ j, κ j * y j :=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hlo j) (hy.1 j))
    rwa [← mul_sum, hy.2, mul_one] at h
  rw [div_mul_eq_mul_div, one_sub_div hD.ne', div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hD]
  have h1 := mul_le_mul_of_nonneg_left hki
    (mul_nonneg (mul_nonneg hc hk0.le) (by linarith : (0 : ℝ) ≤ 1 + lam * γ))
  have h2 := mul_le_mul_of_nonneg_left hM
    (mul_nonneg (mul_nonneg hc (by linarith : (0 : ℝ) ≤ 1 + lam * γ)) (by linarith : 0 ≤ kmax))
  nlinarith

theorem eta_mem (γ lam : ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (kmin kmax : ℝ) (hk0 : 0 < kmin) (hkmax : kmin ≤ kmax) :
    0 < cc I γ lam * kmin / ((1 + lam * γ) * kmax + cc I γ lam * kmin) ∧
      cc I γ lam * kmin / ((1 + lam * γ) * kmax + cc I γ lam * kmin) < 1 := by
  have hc := cc_pos (I := I) γ lam hγ hl1
  have ha : 0 < (1 + lam * γ) * kmax :=
    mul_pos (by nlinarith [mul_nonneg hl0 hγ.le]) (by linarith)
  have hck : 0 < cc I γ lam * kmin := mul_pos hc hk0
  refine ⟨div_pos hck (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

omit [Nonempty I] in
theorem pathK_succ' (γ lam : ℝ) (κ : ℕ → I → ℝ) (s0 : I → ℝ) (t : ℕ) :
    pathK γ lam κ s0 (t + 1) = stepK γ lam (κ t) (pathK γ lam κ s0 t) := rfl

theorem path_simplex (γ lam : ℝ) (κ : ℕ → I → ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hκ : ∀ t i, 0 < κ t i) (hs0 : Simplex s0) :
    ∀ t, Simplex (pathK γ lam κ s0 t) := by
  intro t
  induction t with
  | zero => exact hs0
  | succ n ih =>
    rw [pathK_succ']
    exact step_simplex γ lam (κ n) _ hγ hl0 hl1 (hκ n) ih

theorem pair_path (γ lam : ℝ) (κ : ℕ → I → ℝ) (x0 y0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hκ : ∀ t i, 0 < κ t i) (hx0 : Simplex x0) (hy0 : Simplex y0)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : ∀ t (y : I → ℝ), Simplex y → ∀ i,
      η * ((1 + lam * γ) * κ t i * y i) ≤ (1 - η) * (cc I γ lam * ∑ j, κ t j * y j))
    (t0 : ℕ) (lo hi : ℝ) (hlo : 0 < lo)
    (hb_lo : ∀ i, lo * pathK γ lam κ y0 t0 i ≤ pathK γ lam κ x0 t0 i)
    (hb_hi : ∀ i, pathK γ lam κ x0 t0 i ≤ hi * pathK γ lam κ y0 t0 i) :
    ∀ t, ∃ lo' hi', 0 < lo' ∧
      (∀ i, lo' * pathK γ lam κ y0 (t0 + t) i ≤ pathK γ lam κ x0 (t0 + t) i) ∧
      (∀ i, pathK γ lam κ x0 (t0 + t) i ≤ hi' * pathK γ lam κ y0 (t0 + t) i) ∧
      hi' / lo' - 1 ≤ (1 - η) ^ t * (hi / lo - 1) := by
  intro t
  induction t with
  | zero => exact ⟨lo, hi, hlo, hb_lo, hb_hi, by simp⟩
  | succ n ih =>
    obtain ⟨lo1, hi1, hlo1, h1, h2, hr⟩ := ih
    have hx := path_simplex γ lam κ x0 hγ hl0 hl1 hκ hx0 (t0 + n)
    have hy := path_simplex γ lam κ y0 hγ hl0 hl1 hκ hy0 (t0 + n)
    obtain ⟨lo2, hi2, hlo2, h3, h4, hr2⟩ := pair_step γ lam (κ (t0 + n)) _ _ hγ hl0
      (hκ (t0 + n)) hx hy η hη0 hη1 (hη (t0 + n) _ hy) lo1 hi1 hlo1 h1 h2
    refine ⟨lo2, hi2, hlo2, fun i => ?_, fun i => ?_, ?_⟩
    · exact h3 i
    · exact h4 i
    · have h1η : 0 ≤ 1 - η := by linarith
      calc hi2 / lo2 - 1 ≤ (1 - η) * (hi1 / lo1 - 1) := hr2
        _ ≤ (1 - η) * ((1 - η) ^ n * (hi / lo - 1)) := mul_le_mul_of_nonneg_left hr h1η
        _ = (1 - η) ^ (n + 1) * (hi / lo - 1) := by ring

theorem forget_rate (γ lam : ℝ) (κ : ℕ → I → ℝ) (x0 y0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (kmin kmax : ℝ) (hk0 : 0 < kmin) (hklo : ∀ t i, kmin ≤ κ t i)
    (hkhi : ∀ t i, κ t i ≤ kmax) (hx0 : Simplex x0) (hy0 : Simplex y0) (t : ℕ) (i : I) :
    |pathK γ lam κ x0 (t + 1) i - pathK γ lam κ y0 (t + 1) i| ≤
      (1 - cc I γ lam * kmin / ((1 + lam * γ) * kmax + cc I γ lam * kmin)) ^ t *
        (1 / (cc I γ lam / (1 + γ)) ^ 2 - 1) := by
  have hκ : ∀ t i, 0 < κ t i := fun t i => hk0.trans_le (hklo t i)
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have hkmax : kmin ≤ kmax := (hklo 0 (Classical.arbitrary I)).trans (hkhi 0 _)
  set η := cc I γ lam * kmin / ((1 + lam * γ) * kmax + cc I γ lam * kmin)
  obtain ⟨hη0, hη1⟩ := eta_mem (I := I) γ lam hγ hl0 hl1 kmin kmax hk0 hkmax
  set f := cc I γ lam / (1 + γ)
  have hf : 0 < f := div_pos (cc_pos (I := I) γ lam hγ hl1) hb
  have hx1 := path_simplex γ lam κ x0 hγ.le hl0 hl1.le hκ hx0 1
  have hy1 := path_simplex γ lam κ y0 hγ.le hl0 hl1.le hκ hy0 1
  have fx : ∀ j, f ≤ pathK γ lam κ x0 1 j := fun j =>
    step_floor γ lam (κ 0) x0 hγ.le hl0 (hκ 0) hx0 j
  have fy : ∀ j, f ≤ pathK γ lam κ y0 1 j := fun j =>
    step_floor γ lam (κ 0) y0 hγ.le hl0 (hκ 0) hy0 j
  have blo : ∀ j, f * pathK γ lam κ y0 1 j ≤ pathK γ lam κ x0 1 j := fun j => by
    nlinarith [mul_le_mul_of_nonneg_left (le_one_of_simplex _ hy1 j) hf.le, fx j]
  have bhi : ∀ j, pathK γ lam κ x0 1 j ≤ (1 / f) * pathK γ lam κ y0 1 j := fun j => by
    have h1 := le_one_of_simplex _ hx1 j
    have h2 : 1 ≤ (1 / f) * pathK γ lam κ y0 1 j := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hf, one_mul]; exact fy j
    linarith
  obtain ⟨lo, hi, hlo, h1, h2, hr⟩ := pair_path γ lam κ x0 y0 hγ.le hl0 hl1.le hκ hx0 hy0 η
    hη0.le hη1.le (fun s y hy j => eta_uniform γ lam (κ s) y hγ.le hl0 hl1.le kmin kmax hk0
      (hklo s) (hkhi s) hy j) 1 f (1 / f) hf blo bhi t
  have hxt := path_simplex γ lam κ x0 hγ.le hl0 hl1.le hκ hx0 (1 + t)
  have hyt := path_simplex γ lam κ y0 hγ.le hl0 hl1.le hκ hy0 (1 + t)
  have herr := err_le _ _ hyt hxt lo hi hlo h1 h2 i
  have hyi1 := le_one_of_simplex _ hyt i
  have hgap0 : 0 ≤ hi / lo - 1 := by
    have hsum_lo : lo ≤ 1 := by
      have h : ∑ j, lo * pathK γ lam κ y0 (1 + t) j ≤ ∑ j, pathK γ lam κ x0 (1 + t) j :=
        sum_le_sum (fun j _ => h1 j)
      rw [← mul_sum, hyt.2, hxt.2, mul_one] at h
      exact h
    have hsum_hi : 1 ≤ hi := by
      have h : ∑ j, pathK γ lam κ x0 (1 + t) j ≤ ∑ j, hi * pathK γ lam κ y0 (1 + t) j :=
        sum_le_sum (fun j _ => h2 j)
      rw [← mul_sum, hyt.2, hxt.2, mul_one] at h
      exact h
    have : 1 ≤ hi / lo := by rw [le_div_iff₀ hlo]; linarith
    linarith
  have e1 : (1 / f) / f = 1 / f ^ 2 := by rw [div_div, sq]
  rw [show t + 1 = 1 + t from add_comm t 1]
  calc |pathK γ lam κ x0 (1 + t) i - pathK γ lam κ y0 (1 + t) i|
      ≤ (hi / lo - 1) * pathK γ lam κ y0 (1 + t) i := herr
    _ ≤ (hi / lo - 1) * 1 := mul_le_mul_of_nonneg_left hyi1 hgap0
    _ = hi / lo - 1 := mul_one _
    _ ≤ (1 - η) ^ t * ((1 / f) / f - 1) := hr
    _ = (1 - η) ^ t * (1 / f ^ 2 - 1) := by rw [e1]

theorem forget (γ lam : ℝ) (κ : ℕ → I → ℝ) (x0 y0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (kmin kmax : ℝ) (hk0 : 0 < kmin) (hklo : ∀ t i, kmin ≤ κ t i)
    (hkhi : ∀ t i, κ t i ≤ kmax) (hx0 : Simplex x0) (hy0 : Simplex y0) (i : I) :
    Tendsto (fun t => pathK γ lam κ x0 t i - pathK γ lam κ y0 t i) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hkmax : kmin ≤ kmax := (hklo 0 (Classical.arbitrary I)).trans (hkhi 0 _)
  obtain ⟨hη0, hη1⟩ := eta_mem (I := I) γ lam hγ hl0 hl1 kmin kmax hk0 hkmax
  set η := cc I γ lam * kmin / ((1 + lam * γ) * kmax + cc I γ lam * kmin)
  set C := 1 / (cc I γ lam / (1 + γ)) ^ 2 - 1
  have hlim : Tendsto (fun t : ℕ => (1 - η) ^ t * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const C
  refine squeeze_zero_norm (fun t => ?_) hlim
  rw [Real.norm_eq_abs]
  exact forget_rate γ lam κ x0 y0 hγ hl0 hl1 kmin kmax hk0 hklo hkhi hx0 hy0 t i

end ManySaverForget

#print axioms ManySaverForget.pair_step
#print axioms ManySaverForget.eta_uniform
#print axioms ManySaverForget.eta_mem
#print axioms ManySaverForget.pathK_succ'
#print axioms ManySaverForget.path_simplex
#print axioms ManySaverForget.pair_path
#print axioms ManySaverForget.forget_rate
#print axioms ManySaverForget.forget
