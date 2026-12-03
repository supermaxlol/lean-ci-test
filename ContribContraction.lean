import OwnershipDynamics

/-! Stage 608 (draft): with every household contributing, shares forget where they started.

Stage 531's share step is `x' = (x · g + e) / ∑ (x · g + e)`. When shares sum to one, `x · g + e = (diag g + e 1ᵀ) x`,
so the step is the projective action of a matrix with every entry positive as soon as every `e h > 0`. Here we prove,
by hand, the one-step contraction behind Birkhoff's theorem for this matrix.

For two share vectors `x, y` with positive coordinates, write `r_h = x_h / y_h`, bounded by `m ≤ r_h ≤ M`.
Since both sum to one, `m ≤ 1 ≤ M` (`bounds_one`).

(i)   `ratio_affine`: the unnormalised ratio is `(g x_h + e_h)/(g y_h + e_h) = 1 + θ_h (r_h − 1)`, with
      `θ_h = g y_h/(g y_h + e_h)`.
(ii)  `theta_le`: `θ_h ≤ θ̄ = G/(G + ε) < 1` when `g ≤ G` and `e ≥ ε > 0`.
(iii) `contract`: after one step, every ratio of ratios `(x'_i/y'_i)/(x'_j/y'_j)` is at most
      `(1 + θ̄(M − 1))/(1 − θ̄(1 − m))`, and `osc_shrink` shows this is at most `M/m`, strictly less unless `m = M`.
      So the oscillation `max_h r_h / min_h r_h` (the Hilbert projective distance, exponentiated) never rises, and
      it falls strictly while the two paths differ.

On paper, with the share floor of stage 607 (after one step all ratios lie in `[φ, 1/φ]`, a compact range), the
one-step factor is uniform, `log osc' ≤ κ log osc` with `κ < 1`. So two paths driven by the same returns converge
exponentially, on EVERY path. With i.i.d. returns from a finite law, the share process is then an iterated system of
uniform contractions. By the classical theorem for such systems (Diaconis–Freedman 1999, iterated random functions),
it has a unique stationary law, and the law of the shares converges to it from every start.

Status: (i)–(iii) PROVED ON PAPER, Lean draft not yet compiled. Uniform κ, stationary law and convergence in law:
PROVED ON PAPER, relying on the classical contraction theorem, not formalized. -/
noncomputable section
open scoped BigOperators
open Finset

namespace ContribContraction
open OwnershipDynamics

variable {H : Type*} [Fintype H]

/-- Two share vectors: some coordinate ratio is at most one and some is at least one. -/
theorem bounds_one {x y : H → ℝ} (hy : ∀ h, 0 < y h) (hx1 : ∑ h, x h = 1) (hy1 : ∑ h, y h = 1)
    {m M : ℝ} (hm : ∀ h, m ≤ x h / y h) (hM : ∀ h, x h / y h ≤ M) [Nonempty H] : m ≤ 1 ∧ 1 ≤ M := by
  constructor
  · by_contra hc
    push_neg at hc
    have : ∀ h, y h < x h := fun h => by
      have := lt_of_lt_of_le hc (hm h)
      rwa [one_lt_div (hy h)] at this
    have := sum_lt_sum_of_nonempty univ_nonempty fun h _ => this h
    linarith
  · by_contra hc
    push_neg at hc
    have : ∀ h, x h < y h := fun h => by
      have := lt_of_le_of_lt (hM h) hc
      rwa [div_lt_one (hy h)] at this
    have := sum_lt_sum_of_nonempty univ_nonempty fun h _ => this h
    linarith

/-- (i) The unnormalised ratio is an affine pull toward one. -/
theorem ratio_affine {g e x y : ℝ} (hy : 0 < y) (hd : 0 < g * y + e) :
    (g * x + e) / (g * y + e) = 1 + g * y / (g * y + e) * (x / y - 1) := by
  field_simp
  ring

/-- (ii) The pull is uniformly strict. -/
theorem theta_le {g e y G ε : ℝ} (hg : 0 ≤ g) (hgG : g ≤ G) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hε : 0 < ε)
    (heε : ε ≤ e) : g * y / (g * y + e) ≤ G / (G + ε) := by
  have hG : 0 ≤ G := hg.trans hgG
  have hgy : g * y ≤ G := by nlinarith
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith [mul_nonneg hg hy]

/-- A pulled ratio stays in the shrunk window. -/
theorem pulled_bounds {t θ r m M : ℝ} (ht : 0 ≤ t) (htθ : t ≤ θ) (hm1 : m ≤ 1) (hM1 : 1 ≤ M)
    (hmr : m ≤ r) (hrM : r ≤ M) :
    1 - θ * (1 - m) ≤ 1 + t * (r - 1) ∧ 1 + t * (r - 1) ≤ 1 + θ * (M - 1) := by
  have hθ : 0 ≤ θ := ht.trans htθ
  rcases le_total r 1 with hr | hr
  · constructor
    · nlinarith [mul_le_mul htθ (by linarith : 1 - r ≤ 1 - m) (by linarith) hθ]
    · nlinarith [mul_nonneg hθ (by linarith : (0 : ℝ) ≤ M - 1), mul_nonneg ht (by linarith : (0 : ℝ) ≤ 1 - r)]
  · constructor
    · nlinarith [mul_nonneg hθ (by linarith : (0 : ℝ) ≤ 1 - m), mul_nonneg ht (by linarith : (0 : ℝ) ≤ r - 1)]
    · nlinarith [mul_le_mul htθ (by linarith : r - 1 ≤ M - 1) (by linarith) hθ]

/-- (iii) The shrunk window is no wider than the old one, and strictly narrower unless `m = M`. -/
theorem osc_shrink {m M θ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hM1 : 1 ≤ M) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    0 < 1 - θ * (1 - m) ∧ (1 + θ * (M - 1)) * m ≤ M * (1 - θ * (1 - m)) ∧
      (m < M → (1 + θ * (M - 1)) * m < M * (1 - θ * (1 - m))) := by
  have hMm : m ≤ M := hm1.trans hM1
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 - m ≤ 1) hθ0], ?_, fun h => ?_⟩
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) (by linarith : (0 : ℝ) ≤ M - m)]
  · nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - θ) (by linarith : (0 : ℝ) < M - m)]

/-- (iii) One step contracts the ratio oscillation. -/
theorem contract {x y g e : H → ℝ} (hx : ∀ h, 0 < x h) (hy : ∀ h, 0 < y h) (hx1 : ∑ h, x h = 1)
    (hy1 : ∑ h, y h = 1) (hg : ∀ h, 0 ≤ g h) {G ε : ℝ} (hgG : ∀ h, g h ≤ G) (hε : 0 < ε)
    (he : ∀ h, ε ≤ e h) {m M : ℝ} (hm0 : 0 < m) (hm : ∀ h, m ≤ x h / y h) (hM : ∀ h, x h / y h ≤ M)
    [Nonempty H] (i j : H) :
    (next x g e i / next y g e i) / (next x g e j / next y g e j)
      ≤ (1 + G / (G + ε) * (M - 1)) / (1 - G / (G + ε) * (1 - m)) := by
  obtain ⟨hm1, hM1⟩ := bounds_one hy hx1 hy1 hm hM
  have hG : 0 ≤ G := (hg i).trans (hgG i)
  set θ := G / (G + ε) with hθdef
  have hθ0 : 0 ≤ θ := div_nonneg hG (by linarith)
  have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hyle : ∀ h, y h ≤ 1 := fun h => by
    rw [← hy1]; exact single_le_sum (fun k _ => (hy k).le) (mem_univ h)
  have hraw : ∀ (z : H → ℝ), (∀ h, 0 < z h) → ∀ h, 0 < raw z g e h := fun z hz h => by
    unfold raw; nlinarith [mul_nonneg (hz h).le (hg h), he h]
  have hSx : 0 < ∑ k, raw x g e k := sum_pos (fun k _ => hraw x hx k) univ_nonempty
  have hSy : 0 < ∑ k, raw y g e k := sum_pos (fun k _ => hraw y hy k) univ_nonempty
  -- the normalisations cancel in a ratio of ratios
  have hrr : (next x g e i / next y g e i) / (next x g e j / next y g e j)
      = (raw x g e i / raw y g e i) / (raw x g e j / raw y g e j) := by
    have := hraw x hx i; have := hraw y hy i; have := hraw x hx j; have := hraw y hy j
    unfold next
    field_simp
  -- each unnormalised ratio lies in the shrunk window
  have hwin : ∀ h, 1 - θ * (1 - m) ≤ raw x g e h / raw y g e h ∧
      raw x g e h / raw y g e h ≤ 1 + θ * (M - 1) := fun h => by
    have hd : 0 < g h * y h + e h := by nlinarith [mul_nonneg (hg h) (hy h).le, he h]
    have e1 : raw x g e h / raw y g e h = 1 + g h * y h / (g h * y h + e h) * (x h / y h - 1) := by
      unfold raw
      rw [mul_comm (x h), mul_comm (y h)]
      exact ratio_affine (hy h) hd
    rw [e1]
    exact pulled_bounds (div_nonneg (mul_nonneg (hg h) (hy h).le) hd.le)
      (theta_le (hg h) (hgG h) (hy h).le (hyle h) hε (he h)) hm1 hM1 (hm h) (hM h)
  obtain ⟨hlo, -, -⟩ := osc_shrink hm0 hm1 hM1 hθ0 hθ1
  rw [hrr]
  have hj := (hwin j).1
  have hjpos : 0 < raw x g e j / raw y g e j := lt_of_lt_of_le hlo hj
  rw [div_le_div_iff₀ hjpos hlo]
  have hi := (hwin i).2
  have hipos : 0 ≤ raw x g e i / raw y g e i := (div_pos (hraw x hx i) (hraw y hy i)).le
  nlinarith [mul_le_mul hi hj hlo.le (by linarith : (0 : ℝ) ≤ 1 + θ * (M - 1))]

end ContribContraction

end

#print axioms ContribContraction.bounds_one
#print axioms ContribContraction.osc_shrink
#print axioms ContribContraction.contract
