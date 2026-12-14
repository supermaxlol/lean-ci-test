import ShareForgetting
import IntermittentContrib

/-! Stage 616 (draft): households that contribute only some of the time still make shares forget their start.

Stage 611 contracts the ratio oscillation in every period, but needs every household to contribute every period.
Stage 610 handles intermittent contributors (at least `ε` in every window of `D` periods) but only gives a share
floor. Here the two are combined.

Write `r_h = x_h / y_h` for two share paths driven by the same returns and contributions. In rescaled coordinates
`w_t = S_t · r_t` (`S` = product of the ratios of the two normalisers, `bridge`), one period is
`w' h = C + Θ_h (w h − C)`, where `C = ∑ y_h w_h` is a weighted average of the current ratios and
`Θ_h = g y_h / (g y_h + e_h) ∈ [0, 1]`. A household that does not contribute has `Θ_h = 1`: it keeps its ratio. A
contributor has `Θ_h ≤ θ̄ = G/(G + ε)`: it moves towards `C`.

(i)   `upper_inv`, `lower_inv`: the range `[m, M]` of the ratios never widens (contributions or not).
(ii)  `avg_le_final`: if every weight `y_h ≥ φ`, then in any period `t ≤ D` the average `C_t` lies at least
      `φ (M − w_D k)` below the top, for every household `k` (the current minimum is a lower bound up to time `D`).
(iii) `upper_gap`: once a household has contributed in the window, its ratio stays at least
      `a (M − w_D k)` below the top, `a = (1 − θ̄) φ`. `lower_gap` is the mirror image (by negation, `Pull.neg`).
(iv)  `block`: if every household contributes at least once in the first `D` periods,
      `(1 + a)(w_D i − w_D k) ≤ (1 − a)(M − m)`: the range shrinks by `κ = (1 − a)/(1 + a) < 1` per window.
(v)   `forget_block`, `forget_iter`: for share paths, every ratio of ratios is at most `1 + κ^n (R − 1)` after `n`
      windows, with returns `g ∈ [g_min, G]`, `g_min > 0`, contributions `e ≥ 0` and at least `ε` from each
      household in every window, and a share floor `φ` on the reference path (stage 610 gives
      `φ = (ε/D')(g_min/D')^(K−1)` after `K` periods).

As in 611, the returns may be random with any dependence or adversarial: forgetting holds path by path. With i.i.d.
states, the stationary-law argument of 612–615 then applies to windows of `D` periods. Unbounded gaps between
contributions remain OPEN.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset

namespace IntermittentForgetting
open ShareDynamics ContribContraction ShareForgetting IntermittentContrib

variable {H : Type*} [Fintype H] [Nonempty H]

/-- Weighted average of `w` with weights `y`. -/
def avg (y w : H → ℝ) : ℝ := ∑ k, y k * w k

omit [Nonempty H] in
theorem avg_neg (y w : H → ℝ) : avg y (fun h => -w h) = -avg y w := by
  unfold avg
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by ring

omit [Nonempty H] in
theorem avg_le {y w : H → ℝ} (hy : ∀ h, 0 ≤ y h) (hy1 : ∑ k, y k = 1) {M : ℝ} (hM : ∀ h, w h ≤ M)
    (j : H) : avg y w ≤ M - y j * (M - w j) := by
  have hsplit : avg y w = M - ∑ k, y k * (M - w k) := by
    have : ∑ k, y k * (M - w k) = M * ∑ k, y k - ∑ k, y k * w k := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    unfold avg
    rw [this, hy1]
    ring
  have : y j * (M - w j) ≤ ∑ k, y k * (M - w k) :=
    single_le_sum (f := fun k => y k * (M - w k)) (fun k _ => mul_nonneg (hy k) (by linarith [hM k]))
      (mem_univ j)
  linarith

omit [Nonempty H] in
theorem avg_le_of {y w : H → ℝ} (hy : ∀ h, 0 ≤ y h) (hy1 : ∑ k, y k = 1) {u : ℝ} (hu : ∀ h, w h ≤ u) :
    avg y w ≤ u := by
  unfold avg
  calc ∑ k, y k * w k ≤ ∑ k, y k * u := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hu k) (hy k)
    _ = u := by rw [← sum_mul, hy1, one_mul]

omit [Nonempty H] in
theorem le_avg {y w : H → ℝ} (hy : ∀ h, 0 ≤ y h) (hy1 : ∑ k, y k = 1) {ℓ : ℝ} (hℓ : ∀ h, ℓ ≤ w h) :
    ℓ ≤ avg y w := by
  unfold avg
  calc ℓ = ∑ k, y k * ℓ := by rw [← sum_mul, hy1, one_mul]
    _ ≤ ∑ k, y k * w k := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hℓ k) (hy k)

theorem comb_le {C v θ T : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hC : C ≤ T) (hv : v ≤ T) :
    C + θ * (v - C) ≤ T := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hC), mul_nonneg h0 (sub_nonneg.2 hv)]

theorem le_comb {C v θ ℓ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hC : ℓ ≤ C) (hv : ℓ ≤ v) :
    ℓ ≤ C + θ * (v - C) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hC), mul_nonneg h0 (sub_nonneg.2 hv)]

/-- One period in rescaled ratio coordinates: every ratio is pulled towards the weighted average by `1 − Θ`. -/
structure Pull (w y θ : ℕ → H → ℝ) (φ : ℝ) : Prop where
  hφ : 0 ≤ φ
  hy : ∀ t h, φ ≤ y t h
  hy1 : ∀ t, ∑ k, y t k = 1
  hθ0 : ∀ t h, 0 ≤ θ t h
  hθ1 : ∀ t h, θ t h ≤ 1
  step : ∀ t h, w (t + 1) h = avg (y t) (w t) + θ t h * (w t h - avg (y t) (w t))

variable {w y θ : ℕ → H → ℝ} {φ : ℝ}

omit [Nonempty H] in
theorem Pull.ynn (P : Pull w y θ φ) (t : ℕ) (h : H) : 0 ≤ y t h := P.hφ.trans (P.hy t h)

omit [Nonempty H] in
/-- The mirror image: negating every ratio gives again a pull. -/
theorem Pull.neg (P : Pull w y θ φ) : Pull (fun t h => -w t h) y θ φ where
  hφ := P.hφ
  hy := P.hy
  hy1 := P.hy1
  hθ0 := P.hθ0
  hθ1 := P.hθ1
  step := fun t h => by
    show -w (t + 1) h = avg (y t) (fun h => -w t h) + θ t h * (-w t h - avg (y t) (fun h => -w t h))
    rw [avg_neg, P.step t h]
    ring

omit [Nonempty H] in
/-- (i) The range never widens: upper bounds persist. -/
theorem upper_inv (P : Pull w y θ φ) {u : ℝ} {t : ℕ} (hu : ∀ h, w t h ≤ u) :
    ∀ n h, w (t + n) h ≤ u := by
  intro n
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    intro h
    rw [← add_assoc, P.step]
    exact comb_le (P.hθ0 _ _) (P.hθ1 _ _) (avg_le_of (P.ynn _) (P.hy1 _) ih) (ih h)

omit [Nonempty H] in
/-- (i) Lower bounds persist. -/
theorem lower_inv (P : Pull w y θ φ) {ℓ : ℝ} {t : ℕ} (hℓ : ∀ h, ℓ ≤ w t h) :
    ∀ n h, ℓ ≤ w (t + n) h := by
  intro n
  induction n with
  | zero => simpa using hℓ
  | succ n ih =>
    intro h
    rw [← add_assoc, P.step]
    exact le_comb (P.hθ0 _ _) (P.hθ1 _ _) (le_avg (P.ynn _) (P.hy1 _) ih) (ih h)

/-- (ii) Before the end of the window, the average sits at least `φ (M − w_D k)` below the top. -/
theorem avg_le_final (P : Pull w y θ φ) {M : ℝ} (hM : ∀ t h, w t h ≤ M) {t D : ℕ} (htD : t ≤ D)
    (k : H) : avg (y t) (w t) ≤ M - φ * (M - w D k) := by
  obtain ⟨j, hj⟩ := Finite.exists_min (w t)
  have h1 := avg_le (P.ynn t) (P.hy1 t) (hM t) j
  have hL : w t j ≤ w D k := by
    have := lower_inv P (t := t) hj (D - t) k
    rwa [Nat.add_sub_of_le htD] at this
  have hMj : 0 ≤ M - w t j := by linarith [hM t j]
  nlinarith [mul_le_mul_of_nonneg_right (P.hy t j) hMj, mul_nonneg P.hφ (sub_nonneg.2 hL)]

/-- (iii) After contributing, a household's ratio stays `a (M − w_D k)` below the top until the window ends. -/
theorem upper_gap (P : Pull w y θ φ) {M θb : ℝ} (hθb : 0 ≤ θb) (hM : ∀ t h, w t h ≤ M) {D : ℕ} {h : H}
    (hwin : ∃ s, s < D ∧ θ s h ≤ θb) (k : H) :
    w D h ≤ M - (1 - θb) * φ * (M - w D k) := by
  obtain ⟨s, hsD, hθs⟩ := hwin
  have hd : 0 ≤ M - w D k := by linarith [hM D k]
  have hφd : 0 ≤ φ * (M - w D k) := mul_nonneg P.hφ hd
  have claim : ∀ n, s + 1 + n ≤ D → w (s + 1 + n) h ≤ M - (1 - θb) * φ * (M - w D k) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [add_zero, P.step]
      have hC := avg_le_final P hM hsD.le k
      have hw := hM s h
      nlinarith [mul_nonneg (sub_nonneg.2 (P.hθ1 s h)) (sub_nonneg.2 hC),
        mul_nonneg (P.hθ0 s h) (sub_nonneg.2 hw), mul_nonneg (sub_nonneg.2 hθs) hφd]
    | succ n ih =>
      intro hn
      rw [show s + 1 + (n + 1) = (s + 1 + n) + 1 by omega, P.step]
      have hC := avg_le_final P hM (t := s + 1 + n) (D := D) (by omega) k
      refine comb_le (P.hθ0 _ _) (P.hθ1 _ _) ?_ (ih (by omega))
      nlinarith [mul_nonneg hθb hφd]
  have := claim (D - s - 1) (by omega)
  rwa [show s + 1 + (D - s - 1) = D by omega] at this

/-- (iii) Mirror image: after contributing, a ratio stays `a (w_D k − m)` above the bottom. -/
theorem lower_gap (P : Pull w y θ φ) {m θb : ℝ} (hθb : 0 ≤ θb) (hm : ∀ t h, m ≤ w t h) {D : ℕ} {h : H}
    (hwin : ∃ s, s < D ∧ θ s h ≤ θb) (k : H) :
    m + (1 - θb) * φ * (w D k - m) ≤ w D h := by
  have := upper_gap P.neg (M := -m) hθb (fun t h => show -w t h ≤ -m by linarith [hm t h]) hwin k
  linarith

/-- (iv) A window in which every household contributes shrinks the range by `κ = (1 − a)/(1 + a)`. -/
theorem block (P : Pull w y θ φ) {m M θb : ℝ} (hθb : 0 ≤ θb) (hm : ∀ h, m ≤ w 0 h)
    (hM : ∀ h, w 0 h ≤ M) {D : ℕ} (hwin : ∀ h, ∃ s, s < D ∧ θ s h ≤ θb) (i k : H) :
    (1 + (1 - θb) * φ) * (w D i - w D k) ≤ (1 - (1 - θb) * φ) * (M - m) := by
  have hM' : ∀ t h, w t h ≤ M := fun t h => by simpa using upper_inv P hM t h
  have hm' : ∀ t h, m ≤ w t h := fun t h => by simpa using lower_inv P hm t h
  have U := upper_gap P hθb hM' (hwin i) k
  have L := lower_gap P hθb hm' (hwin k) i
  nlinarith [U, L]

/-! The bridge from share paths to rescaled ratios. -/

variable (x yy g e : ℕ → H → ℝ)

/-- Accumulated ratio of the two normalisers. -/
def S : ℕ → ℝ
  | 0 => 1
  | t + 1 => S t * ((∑ k, raw (x t) (g t) (e t) k) / ∑ k, raw (yy t) (g t) (e t) k)

/-- Rescaled ratios. -/
def W (t : ℕ) (h : H) : ℝ := S x yy g e t * (x t h / yy t h)

/-- Pull factors. -/
def Θ (t : ℕ) (h : H) : ℝ := g t h * yy t h / (g t h * yy t h + e t h)

variable {x yy g e}

omit [Nonempty H] in
theorem S_succ (t : ℕ) : S x yy g e (t + 1)
    = S x yy g e t * ((∑ k, raw (x t) (g t) (e t) k) / ∑ k, raw (yy t) (g t) (e t) k) := rfl

omit [Nonempty H] in
/-- (v) Share paths are pulls in rescaled ratio coordinates. -/
theorem bridge {φ gmin : ℝ} (hφ : 0 < φ) (hx : ∀ t h, 0 ≤ x t h) (hx1 : ∀ t, ∑ k, x t k = 1)
    (hyφ : ∀ t h, φ ≤ yy t h) (hy1 : ∀ t, ∑ k, yy t k = 1) (he : ∀ t h, 0 ≤ e t h) (hgmin : 0 < gmin)
    (hg : ∀ t h, gmin ≤ g t h)
    (hxn : ∀ t, x (t + 1) = next (x t) (g t) (e t)) (hyn : ∀ t, yy (t + 1) = next (yy t) (g t) (e t)) :
    Pull (W x yy g e) yy (Θ yy g e) φ := by
  have hyp : ∀ t h, 0 < yy t h := fun t h => hφ.trans_le (hyφ t h)
  have hg0 : ∀ t h, 0 < g t h := fun t h => hgmin.trans_le (hg t h)
  have hden : ∀ t h, 0 < g t h * yy t h + e t h := fun t h => by
    nlinarith [mul_pos (hg0 t h) (hyp t h), he t h]
  have havg : ∀ t, avg (yy t) (W x yy g e t) = S x yy g e t := fun t => by
    unfold avg W
    calc ∑ k, yy t k * (S x yy g e t * (x t k / yy t k)) = ∑ k, S x yy g e t * x t k :=
          sum_congr rfl fun k _ => by
            have := (hyp t k).ne'
            field_simp
      _ = S x yy g e t := by rw [← mul_sum, hx1 t, mul_one]
  refine ⟨hφ.le, hyφ, hy1, fun t h => ?_, fun t h => ?_, fun t h => ?_⟩
  · exact div_nonneg (mul_nonneg (hg0 t h).le (hyp t h).le) (hden t h).le
  · exact div_le_one_of_le₀ (by linarith [he t h]) (hden t h).le
  · have hSx := raw_sum_pos (hx t) (hx1 t) (he t) hgmin (hg t)
    have hSy := raw_sum_pos (fun h => (hyp t h).le) (hy1 t) (he t) hgmin (hg t)
    have hrx : raw (x t) (g t) (e t) h = g t h * x t h + e t h := by unfold raw; ring
    have hry : raw (yy t) (g t) (e t) h = g t h * yy t h + e t h := by unfold raw; ring
    have hkey : W x yy g e (t + 1) h
        = S x yy g e t * (raw (x t) (g t) (e t) h / raw (yy t) (g t) (e t) h) := by
      have hr0 : raw (yy t) (g t) (e t) h ≠ 0 := by rw [hry]; exact (hden t h).ne'
      unfold W
      rw [S_succ, hxn t, hyn t]
      have := hSx.ne'
      have := hSy.ne'
      unfold next
      field_simp
    rw [hkey, havg t, hrx, hry, ratio_affine (hyp t h) (hden t h)]
    unfold W Θ
    ring

/-- (v) One window: every ratio of ratios `R ↦ 1 + κ (R − 1)`. -/
theorem forget_block {φ gmin G ε : ℝ} (hφ : 0 < φ) (hx : ∀ t h, 0 ≤ x t h)
    (hx0 : ∀ h, 0 < x 0 h) (hx1 : ∀ t, ∑ k, x t k = 1)
    (hyφ : ∀ t h, φ ≤ yy t h) (hy1 : ∀ t, ∑ k, yy t k = 1) (he : ∀ t h, 0 ≤ e t h) (hgmin : 0 < gmin)
    (hg : ∀ t h, gmin ≤ g t h) (hgG : ∀ t h, g t h ≤ G) (hε : 0 < ε)
    (hxn : ∀ t, x (t + 1) = next (x t) (g t) (e t)) (hyn : ∀ t, yy (t + 1) = next (yy t) (g t) (e t))
    {D : ℕ} (hwin : ∀ h, ∃ s, s < D ∧ ε ≤ e s h) {R : ℝ} (hR : Rb (x 0) (yy 0) R) :
    Rb (x D) (yy D)
      (1 + (1 - (1 - G / (G + ε)) * φ) / (1 + (1 - G / (G + ε)) * φ) * (R - 1)) := by
  set θb := G / (G + ε) with hθbdef
  set a := (1 - θb) * φ with hadef
  have hyp : ∀ t h, 0 < yy t h := fun t h => hφ.trans_le (hyφ t h)
  have hG : 0 ≤ G := (hgmin.le.trans (hg 0 (Classical.arbitrary H))).trans (hgG 0 _)
  have hθb0 : 0 ≤ θb := div_nonneg hG (by linarith)
  have hθb1 : θb ≤ 1 := by rw [hθbdef, div_le_one (by linarith)]; linarith
  have hy_le : ∀ t h, yy t h ≤ 1 := fun t h => by
    rw [← hy1 t]; exact single_le_sum (fun k _ => (hyp t k).le) (mem_univ h)
  have hφ1 : φ ≤ 1 := (hyφ 0 (Classical.arbitrary H)).trans (hy_le 0 _)
  have ha0 : 0 ≤ a := mul_nonneg (by linarith) hφ.le
  have ha1 : a ≤ 1 := by
    rw [hadef]; nlinarith [mul_le_mul (by linarith : 1 - θb ≤ 1) hφ1 hφ.le zero_le_one]
  have P := bridge hφ hx hx1 hyφ hy1 he hgmin hg hxn hyn
  -- contributions pull
  have hwin' : ∀ h, ∃ s, s < D ∧ Θ yy g e s h ≤ θb := fun h => by
    obtain ⟨s, hs, hes⟩ := hwin h
    exact ⟨s, hs, theta_le (hgmin.le.trans (hg s h)) (hgG s h) (hyp s h).le (hy_le s h) hε hes⟩
  -- initial range
  set r : H → ℝ := fun h => x 0 h / yy 0 h with hr
  obtain ⟨j0, hj0⟩ := Finite.exists_min r
  obtain ⟨i0, hi0⟩ := Finite.exists_max r
  have hW0 : ∀ h, W x yy g e 0 h = r h := fun h => by
    show S x yy g e 0 * (x 0 h / yy 0 h) = x 0 h / yy 0 h
    rw [show S x yy g e 0 = 1 from rfl, one_mul]
  have hm0 : 0 < r j0 := div_pos (hx0 j0) (hyp 0 j0)
  have hMR : r i0 ≤ R * r j0 := by
    have := hR i0 j0
    change r i0 / r j0 ≤ R at this
    rwa [div_le_iff₀ hm0] at this
  have hR1 : 1 ≤ R := by
    have := hR i0 i0
    change r i0 / r i0 ≤ R at this
    rwa [div_self (div_pos (hx0 i0) (hyp 0 i0)).ne'] at this
  have hm : ∀ h, r j0 ≤ W x yy g e 0 h := fun h => by rw [hW0]; exact hj0 h
  have hM : ∀ h, W x yy g e 0 h ≤ r i0 := fun h => by rw [hW0]; exact hi0 h
  have hmD : ∀ h, r j0 ≤ W x yy g e D h := fun h => by simpa using lower_inv P hm D h
  -- the rescaling is positive
  have hSpos : ∀ t, 0 < S x yy g e t := by
    intro t
    induction t with
    | zero => exact one_pos
    | succ t ih =>
      rw [S_succ]
      exact mul_pos ih (div_pos (raw_sum_pos (hx t) (hx1 t) (he t) hgmin (hg t))
        (raw_sum_pos (fun h => (hyp t h).le) (hy1 t) (he t) hgmin (hg t)))
  intro i k
  have hWk : 0 < W x yy g e D k := hm0.trans_le (hmD k)
  have hratio : (x D i / yy D i) / (x D k / yy D k) = W x yy g e D i / W x yy g e D k := by
    unfold W
    rw [mul_div_mul_left _ _ (hSpos D).ne']
  rw [hratio, div_le_iff₀ hWk]
  have hblk := block P hθb0 hm hM hwin' i k
  rw [← hadef] at hblk
  have h1a : 0 < 1 + a := by linarith
  set κ := (1 - a) / (1 + a) with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) h1a.le
  have hd : W x yy g e D i - W x yy g e D k ≤ κ * (r i0 - r j0) := by
    rw [hκ, div_mul_eq_mul_div, le_div_iff₀ h1a]
    nlinarith [hblk]
  have hspread : κ * (r i0 - r j0) ≤ κ * (R - 1) * W x yy g e D k := by
    have h2 : r i0 - r j0 ≤ (R - 1) * r j0 := by linarith
    have h3 : (R - 1) * r j0 ≤ (R - 1) * W x yy g e D k :=
      mul_le_mul_of_nonneg_left (hmD k) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3) hκ0]
  nlinarith [hd, hspread]

/-- (v) `n` windows: every ratio of ratios is at most `1 + κⁿ (R − 1)`. -/
theorem forget_iter {φ gmin G ε : ℝ} (hφ : 0 < φ) (hx : ∀ t h, 0 ≤ x t h)
    (hx0 : ∀ h, 0 < x 0 h) (hx1 : ∀ t, ∑ k, x t k = 1)
    (hyφ : ∀ t h, φ ≤ yy t h) (hy1 : ∀ t, ∑ k, yy t k = 1) (he : ∀ t h, 0 ≤ e t h) (hgmin : 0 < gmin)
    (hg : ∀ t h, gmin ≤ g t h) (hgG : ∀ t h, g t h ≤ G) (hε : 0 < ε)
    (hxn : ∀ t, x (t + 1) = next (x t) (g t) (e t)) (hyn : ∀ t, yy (t + 1) = next (yy t) (g t) (e t))
    {D : ℕ} (hwin : ∀ n h, ∃ s, s < D ∧ ε ≤ e (n * D + s) h) {R : ℝ} (hR : Rb (x 0) (yy 0) R) :
    ∀ n, (∀ h, 0 < x (n * D) h) ∧ Rb (x (n * D)) (yy (n * D))
      (1 + ((1 - (1 - G / (G + ε)) * φ) / (1 + (1 - G / (G + ε)) * φ)) ^ n * (R - 1)) := by
  have hyp : ∀ t h, 0 < yy t h := fun t h => hφ.trans_le (hyφ t h)
  have hg0 : ∀ t h, 0 < g t h := fun t h => hgmin.trans_le (hg t h)
  -- positivity is preserved
  have hxpos : ∀ t, (∀ h, 0 < x t h) → ∀ h, 0 < x (t + 1) h := fun t ht h => by
    rw [hxn t]
    unfold next
    have hraw : 0 < raw (x t) (g t) (e t) h := by
      unfold raw; nlinarith [mul_pos (ht h) (hg0 t h), he t h]
    exact div_pos hraw (raw_sum_pos (hx t) (hx1 t) (he t) hgmin (hg t))
  have hxpos' : ∀ t n, (∀ h, 0 < x t h) → ∀ h, 0 < x (t + n) h := by
    intro t n ht
    induction n with
    | zero => simpa using ht
    | succ n ih => exact hxpos (t + n) ih
  intro n
  induction n with
  | zero => exact ⟨by simpa using hx0, by intro i j; simpa using hR i j⟩
  | succ n ih =>
    obtain ⟨hpos, hRn⟩ := ih
    have hblk := forget_block (x := fun t => x (n * D + t)) (yy := fun t => yy (n * D + t))
      (g := fun t => g (n * D + t)) (e := fun t => e (n * D + t)) hφ (fun t => hx _) hpos
      (fun t => hx1 _) (fun t => hyφ _) (fun t => hy1 _) (fun t => he _) hgmin (fun t => hg _)
      (fun t => hgG _) hε (fun t => hxn (n * D + t)) (fun t => hyn (n * D + t)) (hwin n) hRn
    rw [show (n + 1) * D = n * D + D by ring]
    refine ⟨hxpos' (n * D) D hpos, fun i j => (hblk i j).trans (le_of_eq ?_)⟩
    ring

end IntermittentForgetting

end

#print axioms IntermittentForgetting.block
#print axioms IntermittentForgetting.bridge
#print axioms IntermittentForgetting.forget_block
#print axioms IntermittentForgetting.forget_iter
