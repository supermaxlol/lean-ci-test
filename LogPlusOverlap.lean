import NegishiContinuity
import NegishiIncome

/-! Stage 780 (draft): overlapping payoffs with utilities outside the CRRA class (490's open item).

Stages 490 (log), 504 (RRA > 1), 512 (RRA < 1) and 516 (mixed CRRA) all rest on homotheticity: the planner weight
is the household's savings. Here household `h` has expected utility `Σ_s π_hs v_h(W_hs)` with

  `v_h(w) = log w + g_h(w)`,

where the bonus `g_h` is continuous, concave and nondecreasing on `[0, ∞)`, differentiable on `(0, ∞)` with a
continuous derivative `g_h'`, and `0 ≤ w · g_h'(w) ≤ B`. Examples: `g = β log(1 + w)`, `g = β (1 − e^{−αw})`
(log plus CARA). These utilities are not homothetic, so the savings-weighted planner of 490 does not apply.

(i)   `floor_g`: at any weight profile in a compact box, any feasible allocation at least as good for the
      weighted planner as the equal split has every state wealth at least `2ε`, with `ε > 0` independent of the
      weights.
(ii)  `prof_unique`: maximisers of the weighted planner share one wealth profile (strict concavity of `log`,
      concavity of `g`).
(iii) `planner_vi_g`: the planner's variational inequality at reservation prices
      `w_h Σ_s π_hs v_h'(W_hs) R_sj`.
(iv)  `house_optimal`: a household whose reservation prices are at most the prices, with equality on held issues,
      and whose spending equals its savings, maximises expected utility over its budget set (tangent line of a
      concave function).
(v)   `logplus_exists`: an equilibrium exists. The weights solve `w_h Φ_h(w) = S_h` with spending share
      `Φ_h = Σ_s π_hs (1 + W_hs g_h'(W_hs)) ∈ [1, 1 + B]`, by Brouwer (737 `weights_exist`), using the continuity
      of the wealth profile in the weights (738 `argmax_image_continuous`).

Not claimed: uniqueness (the law-of-demand argument of 490/504 uses homotheticity), utilities whose elasticity
`w v'(w)` is not bounded away from 0 and ∞, and the multi-period cycle.
Status: draft. -/
noncomputable section
open scoped BigOperators
open Set Filter Topology
open scoped Classical

namespace LogPlusOverlap
open MaximumTheorem OverlapUniqueness OverlapHeteroExistence NegishiContinuity

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- The bonus term. -/
structure Bonus (g g' : ℝ → ℝ) (B : ℝ) : Prop where
  cont : Continuous g
  conc : ConcaveOn ℝ (Ici 0) g
  mono : MonotoneOn g (Ici 0)
  deriv : ∀ w, 0 < w → HasDerivAt g (g' w) w
  dnn : ∀ w, 0 < w → 0 ≤ g' w
  dle : ∀ w, 0 < w → w * g' w ≤ B
  dcont : ContinuousOn g' (Ioi 0)

/-- Expected utility. -/
def V (π : Sx → ℝ) (R : Sx → J → ℝ) (g : ℝ → ℝ) (u : J → ℝ) : ℝ :=
  ∑ s, π s * (Real.log (W R u s) + g (W R u s))

/-- Marginal utility `v'(x) = 1/x + g'(x)`. -/
def mu (g' : ℝ → ℝ) (x : ℝ) : ℝ := 1 / x + g' x

/-- Reservation price at planner weight `w`. -/
def resvG (π : Sx → ℝ) (R : Sx → J → ℝ) (g' : ℝ → ℝ) (w : ℝ) (u : J → ℝ) (j : J) : ℝ :=
  w * ∑ s, π s * mu g' (W R u s) * R s j

/-- Spending share `Σ_s π_s v'(W_s) W_s`. -/
def spendG (π : Sx → ℝ) (g' : ℝ → ℝ) (P : Sx → ℝ) : ℝ := ∑ s, π s * (1 + P s * g' (P s))

/-- The weighted planner, with `log` clamped below at `ε` (inactive at the optimum, by `floor_g`). -/
def Fg (θ c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (g : Hh → ℝ → ℝ) (ε : ℝ)
    (pr : (Hh → ℝ) × (Hh → J → ℝ)) : ℝ :=
  ∑ h, pr.1 h * ∑ s, π h s * (Real.log (max (W R (pr.2 h) s) ε) + g h (W R (pr.2 h) s))
    - costs θ c pr.2

/-- Equal split of capacity. -/
def ev (K : J → ℝ) : Hh → J → ℝ := fun _ j => K j / Fintype.card Hh

def Ebar (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (g : Hh → ℝ → ℝ) (K : J → ℝ) (h : Hh) : ℝ :=
  ∑ s, π h s * Real.log (W R (ev K h) s) + g h 0

def Ub (R : Sx → J → ℝ) (g : Hh → ℝ → ℝ) (K : J → ℝ) (h : Hh) : ℝ :=
  Real.log (Mb R K) + g h (Mb R K)

def Dc (θ c K : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (g : Hh → ℝ → ℝ) (hi : Hh → ℝ) : ℝ :=
  ∑ h, hi h * |Ebar π R g K h - Ub R g K h| + costs θ c (ev (Hh := Hh) K)

def eps (D m : ℝ) : ℝ := Real.exp (-D / m) / 2

/-! ## Elementary facts -/

theorem costs_nonneg' {θ c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    {u : Hh → J → ℝ} (hu : ∀ h j, 0 ≤ u h j) : 0 ≤ costs θ c u := by
  unfold costs
  exact Finset.sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (hc0 j) (Finset.sum_nonneg fun h _ => hu h j))
      (div_nonneg (sq_nonneg _) (by linarith [hθ j]))

omit [Fintype J] in
theorem ev_feas [Nonempty Hh] {K : J → ℝ} (hK : ∀ j, 0 < K j) : Feas K (ev (Hh := Hh) K) := by
  have hc : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  refine ⟨fun h j => div_nonneg (hK j).le hc.le, fun j => le_of_eq ?_⟩
  simp only [ev, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

omit [Fintype Sx] in
theorem ev_pos [Nonempty Hh] {K : J → ℝ} (hK : ∀ j, 0 < K j) {R : Sx → J → ℝ}
    (hR : ∀ s j, 0 ≤ R s j) (hcov : ∀ s, ∃ j, 0 < R s j) (h : Hh) (s : Sx) :
    0 < W R (ev (Hh := Hh) K h) s := by
  have hc : (0 : ℝ) < Fintype.card Hh := by exact_mod_cast Fintype.card_pos
  obtain ⟨j, hj⟩ := hcov s
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hR s k) (div_nonneg (hK k).le hc.le))
    ⟨j, Finset.mem_univ j, mul_pos hj (div_pos (hK j) hc)⟩

theorem Mb_ge_one {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {K : J → ℝ} (hK : ∀ j, 0 < K j) :
    1 ≤ Mb R K := by
  unfold Mb
  have : 0 ≤ ∑ s, ∑ j, R s j * K j :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => mul_nonneg (hR s j) (hK j).le
  linarith

/-- The tangent line of a concave differentiable function lies above it. -/
theorem tangent {g g' : ℝ → ℝ} {B : ℝ} (hb : Bonus g g' B) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    g y - g x ≤ g' x * (y - x) := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have h1 := hb.conc.slope_le_of_hasDerivAt (mem_Ici.2 hx.le) (mem_Ici.2 hy) hxy (hb.deriv x hx)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h1
    linarith
  · subst hxy; simp
  · have h1 := hb.conc.le_slope_of_hasDerivAt (mem_Ici.2 hy) (mem_Ici.2 hx.le) hxy (hb.deriv x hx)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h1
    linarith

theorem mu_pos {g g' : ℝ → ℝ} {B : ℝ} (hb : Bonus g g' B) {x : ℝ} (hx : 0 < x) : 0 < mu g' x := by
  unfold mu
  exact add_pos_of_pos_of_nonneg (one_div_pos.2 hx) (hb.dnn x hx)

theorem mu_mul {g' : ℝ → ℝ} {x : ℝ} (hx : 0 < x) : mu g' x * x = 1 + x * g' x := by
  unfold mu; field_simp

theorem resvG_dot (π : Sx → ℝ) (R : Sx → J → ℝ) (g' : ℝ → ℝ) (w : ℝ) (u x : J → ℝ) :
    ∑ j, resvG π R g' w u j * x j = w * ∑ s, π s * mu g' (W R u s) * W R x s := by
  have e : ∀ j, resvG π R g' w u j * x j = w * ∑ s, π s * mu g' (W R u s) * (R s j * x j) :=
    fun j => by
      unfold resvG
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun s _ => by ring
  simp only [e, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold W
  rw [← Finset.mul_sum]

theorem spendG_bounds {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) (hπ1 : ∑ s, π s = 1) {g g' : ℝ → ℝ}
    {B : ℝ} (hb : Bonus g g' B) {P : Sx → ℝ} (hP : ∀ s, 0 < P s) :
    1 ≤ spendG π g' P ∧ spendG π g' P ≤ 1 + B := by
  unfold spendG
  constructor
  · calc (1 : ℝ) = ∑ s, π s * 1 := by simp [hπ1]
      _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (by have := mul_nonneg (hP s).le (hb.dnn _ (hP s)); linarith) (hπ s).le
  · calc _ ≤ ∑ s, π s * (1 + B) := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (by linarith [hb.dle _ (hP s)]) (hπ s).le
      _ = 1 + B := by rw [← Finset.sum_mul, hπ1, one_mul]

/-! ## (i) The wealth floor -/

theorem floor_g [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) (hcov : ∀ s, ∃ j, 0 < R s j)
    {g g' : Hh → ℝ → ℝ} {B : ℝ} (hb : ∀ h, Bonus (g h) (g' h) B)
    {lo hi : Hh → ℝ} {m : ℝ} (hm : 0 < m) (hlo : ∀ h s, m ≤ lo h * π h s)
    {w : Hh → ℝ} (hw1 : ∀ h, lo h ≤ w h) (hw2 : ∀ h, w h ≤ hi h)
    {u : Hh → J → ℝ} (hu : Feas K u)
    (hopt : Fg θ c π R g (eps (Dc θ c K π R g hi) m) (w, ev K)
      ≤ Fg θ c π R g (eps (Dc θ c K π R g hi) m) (w, u)) (h : Hh) (s : Sx) :
    2 * eps (Dc θ c K π R g hi) m ≤ W R (u h) s := by
  set D := Dc θ c K π R g hi with hD
  set ε := eps D m with hε
  have hlop : ∀ h, 0 < lo h := fun h => by
    have a1 := hlo h s; have a2 := hπ h s
    by_contra hc; push Not at hc
    nlinarith
  have hwp : ∀ h, 0 < w h := fun h => (hlop h).trans_le (hw1 h)
  have hD0 : 0 ≤ D := add_nonneg
    (Finset.sum_nonneg fun h _ => mul_nonneg ((hwp h).le.trans (hw2 h)) (abs_nonneg _))
    (costs_nonneg' hθ hc0 (ev_feas hK).1)
  have hε0 : 0 < ε := div_pos (Real.exp_pos _) two_pos
  have hε1 : ε ≤ 1 := by
    have : Real.exp (-D / m) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le)
    simp only [hε, eps]; linarith
  have hMb := Mb_ge_one hR hK
  have hlM : 0 ≤ Real.log (Mb R K) := Real.log_nonneg hMb
  set L : Hh → Sx → ℝ := fun h s => Real.log (max (W R (u h) s) ε) with hL
  set G : Hh → Sx → ℝ := fun h s => g h (W R (u h) s) with hG
  set T : Hh → ℝ := fun h => ∑ s, π h s * (L h s + G h s) with hT
  have hWn : ∀ h s, 0 ≤ W R (u h) s := fun h s => wealth_nonneg hR (hu.1 h) s
  have hLle : ∀ h s, L h s ≤ Real.log (Mb R K) := fun h s =>
    Real.log_le_log (lt_of_lt_of_le hε0 (le_max_right _ _))
      (max_le (wealth_le hR hK hu h s) (hε1.trans hMb))
  have hGle : ∀ h s, G h s ≤ g h (Mb R K) := fun h s =>
    (hb h).mono (mem_Ici.2 (hWn h s)) (mem_Ici.2 (by linarith)) (wealth_le hR hK hu h s)
  -- T − U as a sum of nonpositive terms
  have hTU : ∀ h, T h - Ub R g K h
      = ∑ s, π h s * ((L h s - Real.log (Mb R K)) + (G h s - g h (Mb R K))) := fun h => by
    have e : ∑ s, π h s * ((L h s - Real.log (Mb R K)) + (G h s - g h (Mb R K)))
        = T h - (∑ s, π h s) * (Real.log (Mb R K) + g h (Mb R K)) := by
      simp only [hT, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [e, hπ1 h, one_mul]; rfl
  have hTUle : ∀ h, T h - Ub R g K h ≤ 0 := fun h => by
    rw [hTU h]
    exact Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (hπ h s).le
      (by linarith [hLle h s, hGle h s])
  -- the equal split is worth at least Σ w Ebar − costs
  have hev : ∑ h, w h * Ebar π R g K h - costs θ c (ev (Hh := Hh) K)
      ≤ Fg θ c π R g ε (w, ev K) := by
    unfold Fg
    refine sub_le_sub_right (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hwp h).le) _
    have hWe := ev_pos hK hR hcov (Hh := Hh)
    have e : Ebar π R g K h = ∑ s, π h s * (Real.log (W R (ev K h) s) + g h 0) := by
      have hs : ∑ s, π h s * g h 0 = g h 0 := by rw [← Finset.sum_mul, hπ1 h, one_mul]
      have hsplit : ∑ s, π h s * (Real.log (W R (ev K h) s) + g h 0)
          = ∑ s, π h s * Real.log (W R (ev K h) s) + ∑ s, π h s * g h 0 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
      unfold Ebar
      rw [hsplit, hs]
    rw [e]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hπ h s).le
    · exact Real.log_le_log (hWe h s) (le_max_left _ _)
    · exact (hb h).mono (mem_Ici.2 le_rfl) (mem_Ici.2 (hWe h s).le) (hWe h s).le
  have hFu : Fg θ c π R g ε (w, u) ≤ ∑ h, w h * T h := by
    unfold Fg
    have := costs_nonneg' hθ hc0 hu.1 (θ := θ) (c := c)
    simp only [hT, hL, hG]
    linarith
  -- one household's term
  have hsum : ∑ k, w k * (Ebar π R g K k - Ub R g K k) - costs θ c (ev (Hh := Hh) K)
      ≤ ∑ k, w k * (T k - Ub R g K k) := by
    have e1 : ∑ k, w k * (Ebar π R g K k - Ub R g K k)
        = ∑ k, w k * Ebar π R g K k - ∑ k, w k * Ub R g K k := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, w k * (T k - Ub R g K k) = ∑ k, w k * T k - ∑ k, w k * Ub R g K k := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2]
    linarith
  have hlowsum : -D ≤ ∑ k, w k * (Ebar π R g K k - Ub R g K k) - costs θ c (ev (Hh := Hh) K) := by
    have : -(∑ k, hi k * |Ebar π R g K k - Ub R g K k|)
        ≤ ∑ k, w k * (Ebar π R g K k - Ub R g K k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have a1 := neg_abs_le (Ebar π R g K k - Ub R g K k)
      have a2 := mul_le_mul_of_nonneg_right (hw2 k) (abs_nonneg (Ebar π R g K k - Ub R g K k))
      nlinarith [hwp k]
    simp only [hD, Dc]
    linarith
  have hsingle : ∑ k, w k * (T k - Ub R g K k) ≤ w h * (T h - Ub R g K h) := by
    have a := Finset.single_le_sum (f := fun k => -(w k * (T k - Ub R g K k)))
      (fun k _ => by have := mul_nonpos_of_nonneg_of_nonpos (hwp k).le (hTUle k); linarith)
      (Finset.mem_univ h)
    simp only [Finset.sum_neg_distrib] at a
    linarith
  have hwT : -D ≤ w h * (T h - Ub R g K h) := by linarith
  -- one state's term
  have hstate : T h - Ub R g K h ≤ π h s * L h s := by
    rw [hTU h]
    have a := Finset.single_le_sum
      (f := fun t => -(π h t * ((L h t - Real.log (Mb R K)) + (G h t - g h (Mb R K)))))
      (fun t _ => by
        have := mul_nonpos_of_nonneg_of_nonpos (hπ h t).le
          (show (L h t - Real.log (Mb R K)) + (G h t - g h (Mb R K)) ≤ 0 by
            linarith [hLle h t, hGle h t])
        linarith)
      (Finset.mem_univ s)
    simp only [Finset.sum_neg_distrib] at a
    have b1 : π h s * ((L h s - Real.log (Mb R K)) + (G h s - g h (Mb R K))) ≤ π h s * L h s := by
      have := hGle h s
      have := hπ h s
      nlinarith
    linarith
  have hwL : -D ≤ (w h * π h s) * L h s := by
    have := mul_le_mul_of_nonneg_left hstate (hwp h).le
    linarith [mul_assoc (w h) (π h s) (L h s)]
  have hmw : m ≤ w h * π h s :=
    (hlo h s).trans (mul_le_mul_of_nonneg_right (hw1 h) (hπ h s).le)
  have hmL : -D ≤ m * L h s := by
    rcases le_or_gt 0 (L h s) with hL0 | hL0
    · nlinarith
    · nlinarith
  have hLb : -D / m ≤ L h s := by rw [div_le_iff₀ hm]; linarith
  have hmax : 2 * ε ≤ max (W R (u h) s) ε := by
    have a := Real.exp_le_exp.2 hLb
    rw [show L h s = Real.log (max (W R (u h) s) ε) from rfl,
      Real.exp_log (lt_of_lt_of_le hε0 (le_max_right _ _))] at a
    have e2 : 2 * ε = Real.exp (-D / m) := by rw [hε, eps]; ring
    rw [e2]; exact a
  rcases le_total (W R (u h) s) ε with h1 | h1
  · rw [max_eq_right h1] at hmax; linarith
  · rw [max_eq_left h1] at hmax; exact hmax

/-! ## (ii) One wealth profile -/

theorem Fg_inact {θ c : J → ℝ} {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {g : Hh → ℝ → ℝ} {ε : ℝ}
    {w : Hh → ℝ} {u : Hh → J → ℝ} (hu : ∀ h s, ε ≤ W R (u h) s) :
    Fg θ c π R g ε (w, u)
      = ∑ h, w h * ∑ s, π h s * (Real.log (W R (u h) s) + g h (W R (u h) s)) - costs θ c u := by
  unfold Fg
  simp only [max_eq_left (hu _ _)]

theorem prof_unique {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s)
    {R : Sx → J → ℝ} {g g' : Hh → ℝ → ℝ} {B : ℝ} (hb : ∀ h, Bonus (g h) (g' h) B) {ε : ℝ}
    (hε : 0 < ε) {w : Hh → ℝ} (hw : ∀ h, 0 < w h) {u u' : Hh → J → ℝ} (hf : Feas K u)
    (hf' : Feas K u') (hu : ∀ v, Feas K v → Fg θ c π R g ε (w, v) ≤ Fg θ c π R g ε (w, u))
    (hu' : ∀ v, Feas K v → Fg θ c π R g ε (w, v) ≤ Fg θ c π R g ε (w, u'))
    (hW : ∀ h s, ε ≤ W R (u h) s) (hW' : ∀ h s, ε ≤ W R (u' h) s) :
    prof R u = prof R u' := by
  set m : Hh → J → ℝ := fun h j => (u h j + u' h j) / 2
  have hm : Feas K m := feas_mid hf hf'
  have hWm : ∀ h s, W R (m h) s = (W R (u h) s + W R (u' h) s) / 2 := fun h s => W_mid R _ _ s
  have hWm' : ∀ h s, ε ≤ W R (m h) s := fun h s => by rw [hWm]; linarith [hW h s, hW' h s]
  have hgmid : ∀ h s, (g h (W R (u h) s) + g h (W R (u' h) s)) / 2 ≤ g h (W R (m h) s) :=
    fun h s => by
      have := (hb h).conc.2 (mem_Ici.2 (hε.le.trans (hW h s))) (mem_Ici.2 (hε.le.trans (hW' h s)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at this
      rw [hWm]
      convert this using 1 <;> ring_nf
  have hterm : ∀ h s, ((Real.log (W R (u h) s) + g h (W R (u h) s))
      + (Real.log (W R (u' h) s) + g h (W R (u' h) s))) / 2
      ≤ Real.log (W R (m h) s) + g h (W R (m h) s) := fun h s => by
    have a := (log_mid (hε.trans_le (hW h s)) (hε.trans_le (hW' h s))).1
    rw [hWm]
    have := hgmid h s
    rw [hWm] at this
    linarith
  have hcost : costs θ c m ≤ (costs θ c u + costs θ c u') / 2 := by
    unfold costs
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have e : ∑ h, m h j = ((∑ h, u h j) + ∑ h, u' h j) / 2 := by
      simp only [m]; rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [e]
    set a := ∑ h, u h j; set b := ∑ h, u' h j
    have hθ2 : 0 < 2 * θ j := by linarith [hθ j]
    have hsq : ((a + b) / 2) ^ 2 / (2 * θ j) ≤ (a ^ 2 / (2 * θ j) + b ^ 2 / (2 * θ j)) / 2 := by
      rw [← add_div, div_div, div_le_div_iff₀ hθ2 (by positivity)]
      nlinarith [sq_nonneg (a - b), hθ j]
    nlinarith
  by_contra hne
  obtain ⟨h0, s0, hd⟩ : ∃ h s, W R (u h) s ≠ W R (u' h) s := by
    by_contra hc; push Not at hc; exact hne (funext fun h => funext fun s => hc h s)
  have hstrict : ((Real.log (W R (u h0) s0) + g h0 (W R (u h0) s0))
      + (Real.log (W R (u' h0) s0) + g h0 (W R (u' h0) s0))) / 2
      < Real.log (W R (m h0) s0) + g h0 (W R (m h0) s0) := by
    have a := (log_mid (hε.trans_le (hW h0 s0)) (hε.trans_le (hW' h0 s0))).2 hd
    rw [hWm]
    have := hgmid h0 s0
    rw [hWm] at this
    linarith
  set Vh : (Hh → J → ℝ) → Hh → ℝ := fun v h =>
    ∑ s, π h s * (Real.log (W R (v h) s) + g h (W R (v h) s))
  have hwel : (∑ h, w h * Vh u h + ∑ h, w h * Vh u' h) / 2 < ∑ h, w h * Vh m h := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_lt_sum (fun h _ => ?_) ⟨h0, Finset.mem_univ _, ?_⟩
    · rw [← mul_add, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hw h).le
      simp only [Vh]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← mul_add, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hterm h s) (hπ h s).le
    · rw [← mul_add, mul_div_assoc]
      refine mul_lt_mul_of_pos_left ?_ (hw h0)
      simp only [Vh]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, Finset.mem_univ _, ?_⟩
      · rw [← mul_add, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (hterm h0 s) (hπ h0 s).le
      · rw [← mul_add, mul_div_assoc]
        exact mul_lt_mul_of_pos_left hstrict (hπ h0 s0)
  have e1 := Fg_inact (θ := θ) (c := c) (π := π) (g := g) (w := w) hW
  have e2 := Fg_inact (θ := θ) (c := c) (π := π) (g := g) (w := w) hW'
  have e3 := Fg_inact (θ := θ) (c := c) (π := π) (g := g) (w := w) hWm'
  have h1 := hu m hm
  have h2 := hu' u hf
  have h3 := hu u' hf'
  simp only [Vh] at hwel
  rw [e1, e2, e3] at *
  linarith

/-! ## (iii) The planner's variational inequality -/

theorem planner_vi_g {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) {π : Hh → Sx → ℝ}
    {R : Sx → J → ℝ} (hR : ∀ s j, 0 ≤ R s j) {g g' : Hh → ℝ → ℝ} {B : ℝ}
    (hb : ∀ h, Bonus (g h) (g' h) B) {ε : ℝ} (hε : 0 < ε) {w : Hh → ℝ}
    {u : Hh → J → ℝ} (hf : Feas K u) (hW : ∀ h s, 2 * ε ≤ W R (u h) s)
    (hopt : ∀ v, Feas K v → Fg θ c π R g ε (w, v) ≤ Fg θ c π R g ε (w, u))
    {v : Hh → J → ℝ} (hv : Feas K v) :
    ∑ j, ∑ h, (resvG (π h) R (g' h) (w h) (u h) j - (c j + (∑ k, u k j) / θ j))
      * (v h j - u h j) ≤ 0 := by
  have hWp : ∀ h s, 0 < W R (u h) s := fun h s => by linarith [hW h s]
  set X : J → ℝ := fun j => ∑ h, u h j with hX
  set D : J → ℝ := fun j => ∑ h, (v h j - u h j) with hD
  set d : Hh → Sx → ℝ := fun h s => W R (v h) s - W R (u h) s with hd
  set p : ℝ → Hh → J → ℝ := fun t h j => u h j + t * (v h j - u h j) with hp
  have hWpt : ∀ t h s, W R (p t h) s = W R (u h) s + t * d h s := fun t h s =>
    W_seg R (u h) (v h) t s
  have hXp : ∀ t j, ∑ h, p t h j = X j + t * D j := fun t j => by
    simp only [hp, hX, hD, Finset.sum_add_distrib, ← Finset.mul_sum]
  set gf : ℝ → ℝ := fun t => (∑ h, w h * ∑ s, π h s *
      (Real.log (W R (u h) s + t * d h s) + g h (W R (u h) s + t * d h s)))
    - ∑ j, (c j * (X j + t * D j) + (X j + t * D j) ^ 2 / (2 * θ j)) with hgf
  have hlarge : ∀ t, 0 ≤ t → t ≤ 1 / 2 → ∀ h s, ε ≤ W R (u h) s + t * d h s := fun t h0 h1 h s => by
    have e : W R (u h) s + t * d h s = (1 - t) * W R (u h) s + t * W R (v h) s := by
      simp only [hd]; ring
    rw [e]
    have a1 := mul_le_mul_of_nonneg_left (hW h s) (by linarith : (0 : ℝ) ≤ 1 - t)
    have a2 := mul_nonneg h0 (wealth_nonneg hR (hv.1 h) s)
    nlinarith
  have hFp : ∀ t, 0 ≤ t → t ≤ 1 / 2 → Fg θ c π R g ε (w, p t) = gf t := fun t h0 h1 => by
    have hl : ∀ h s, ε ≤ W R (p t h) s := fun h s => by rw [hWpt]; exact hlarge t h0 h1 h s
    rw [Fg_inact hl]
    simp only [hgf, costs, hWpt, hXp]
  have hF0 : Fg θ c π R g ε (w, u) = gf 0 := by
    have := hFp 0 le_rfl (by norm_num)
    simp only [hp, zero_mul, add_zero] at this
    exact this
  have hder : HasDerivAt gf ((∑ h, w h * ∑ s, π h s * (d h s / W R (u h) s + g' h (W R (u h) s) * d h s))
      - ∑ j, (c j * D j + X j * D j / θ j)) 0 := by
    refine HasDerivAt.sub (HasDerivAt.fun_sum fun h _ => HasDerivAt.const_mul _
      (HasDerivAt.fun_sum fun s _ => HasDerivAt.const_mul _ ?_)) (HasDerivAt.fun_sum fun j _ => ?_)
    · have h1 : HasDerivAt (fun t : ℝ => W R (u h) s + t * d h s) (d h s) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (d h s)).const_add (W R (u h) s)
      have h2 := h1.log (by simp only [zero_mul, add_zero]; exact (hWp h s).ne')
      have hg0 : HasDerivAt (g h) (g' h (W R (u h) s)) (W R (u h) s + 0 * d h s) := by
        rw [zero_mul, add_zero]; exact (hb h).deriv (W R (u h) s) (hWp h s)
      have h3 := hg0.comp (0 : ℝ) h1
      have h4 := h2.add h3
      simp only [zero_mul, add_zero] at h4
      exact h4
    · have h1 : HasDerivAt (fun t : ℝ => X j + t * D j) (D j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (D j)).const_add (X j)
      have h2 := (h1.const_mul (c j)).add ((h1.pow 2).div_const (2 * θ j))
      have h3 := (hθ j).ne'
      have e0 : c j * D j + X j * D j / θ j
          = c j * D j + ((2 : ℕ) : ℝ) * (X j + 0 * D j) ^ (2 - 1) * D j / (2 * θ j) := by
        norm_num
        field_simp
      rw [e0]
      exact h2
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), gf t ≤ gf 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    have ht0 := ht.1.le
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    rw [← hFp t ht0 ht.2.le, ← hF0]
    refine hopt (p t) ⟨fun h j => ?_, fun j => ?_⟩
    · have e : p t h j = (1 - t) * u h j + t * v h j := by simp only [hp]; ring
      rw [e]
      exact add_nonneg (mul_nonneg ht1.le (hf.1 h j)) (mul_nonneg ht0 (hv.1 h j))
    · have e : ∑ h, p t h j = (1 - t) * ∑ h, u h j + t * ∑ h, v h j := by
        rw [hXp]; simp only [hX, hD, Finset.sum_sub_distrib]; ring
      rw [e]
      have a1 := mul_le_mul_of_nonneg_left (hf.2 j) ht1.le
      have a2 := mul_le_mul_of_nonneg_left (hv.2 j) ht0
      linarith
  have hD0 := IncompleteMarketsExistence.deriv_nonpos gf _ hder hle
  have e1 : ∀ h, w h * ∑ s, π h s * (d h s / W R (u h) s + g' h (W R (u h) s) * d h s)
      = ∑ j, resvG (π h) R (g' h) (w h) (u h) j * (v h j - u h j) := fun h => by
    rw [resvG_dot]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    have e3 : d h s = W R (fun j => v h j - u h j) s := by
      simp only [hd, W, mul_sub, Finset.sum_sub_distrib]
    rw [← e3]
    unfold mu
    have := (hWp h s).ne'
    field_simp
  have e4 : ∑ j, ∑ h, (resvG (π h) R (g' h) (w h) (u h) j - (c j + X j / θ j)) * (v h j - u h j)
      = (∑ h, w h * ∑ s, π h s * (d h s / W R (u h) s + g' h (W R (u h) s) * d h s))
        - ∑ j, (c j * D j + X j * D j / θ j) := by
    simp only [e1]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Hh)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib, hD, ← Finset.mul_sum]
    ring
  rw [e4]; exact hD0

/-! ## (iv) Households optimise -/

theorem house_optimal {π : Sx → ℝ} (hπ : ∀ s, 0 < π s) {R : Sx → J → ℝ} {g g' : ℝ → ℝ} {B : ℝ}
    (hb : Bonus g g' B) {w S : ℝ} (hw : 0 < w) {q u v : J → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hWu : ∀ s, 0 < W R u s) (hle : ∀ j, resvG π R g' w u j ≤ q j)
    (heq : ∀ j, 0 < u j → resvG π R g' w u j = q j) (hbud : ∑ j, q j * u j = S)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hbv : ∑ j, q j * v j ≤ S) :
    V π R g v ≤ V π R g u := by
  have hterm : ∀ s, π s * (Real.log (W R v s) + g (W R v s))
      - π s * (Real.log (W R u s) + g (W R u s))
      ≤ π s * mu g' (W R u s) * (W R v s - W R u s) := fun s => by
    have a1 : Real.log (W R v s) - Real.log (W R u s) ≤ (W R v s - W R u s) / W R u s := by
      rw [← Real.log_div (hWv s).ne' (hWu s).ne']
      have := Real.log_le_sub_one_of_pos (div_pos (hWv s) (hWu s))
      have e : W R v s / W R u s - 1 = (W R v s - W R u s) / W R u s := by
        rw [sub_div, div_self (hWu s).ne']
      linarith
    have a2 := tangent hb (hWu s) (hWv s).le
    have e : π s * mu g' (W R u s) * (W R v s - W R u s)
        = π s * ((W R v s - W R u s) / W R u s + g' (W R u s) * (W R v s - W R u s)) := by
      unfold mu; ring
    rw [e]
    have := hπ s
    nlinarith
  have hsum : V π R g v - V π R g u ≤ ∑ s, π s * mu g' (W R u s) * (W R v s - W R u s) := by
    unfold V
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun s _ => hterm s
  have hdot : w * ∑ s, π s * mu g' (W R u s) * (W R v s - W R u s)
      = ∑ j, resvG π R g' w u j * v j - ∑ j, resvG π R g' w u j * u j := by
    rw [resvG_dot, resvG_dot, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  have hrv : ∑ j, resvG π R g' w u j * v j ≤ ∑ j, q j * v j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle j) (hv j)
  have hru : ∑ j, resvG π R g' w u j * u j = ∑ j, q j * u j :=
    Finset.sum_congr rfl fun j _ => by
      rcases (hu j).lt_or_eq with h | h
      · rw [heq j h]
      · rw [← h]; ring
  have hneg : w * ∑ s, π s * mu g' (W R u s) * (W R v s - W R u s) ≤ 0 := by
    rw [hdot]; linarith
  have : ∑ s, π s * mu g' (W R u s) * (W R v s - W R u s) ≤ 0 := by
    by_contra hc; push Not at hc; nlinarith
  linarith

/-! ## (v) Existence -/

/-- Equilibrium. -/
structure GEq (θ K c : J → ℝ) (π : Hh → Sx → ℝ) (R : Sx → J → ℝ) (g : Hh → ℝ → ℝ) (S : Hh → ℝ)
    (q : J → ℝ) (u : Hh → J → ℝ) : Prop where
  feas : Feas K u
  price_pos : ∀ j, 0 < q j
  budget : ∀ h, ∑ j, q j * u h j = S h
  wpos : ∀ h s, 0 < W R (u h) s
  optimal : ∀ h (v : J → ℝ), (∀ j, 0 ≤ v j) → (∀ s, 0 < W R v s) → ∑ j, q j * v j ≤ S h →
    V (π h) R (g h) v ≤ V (π h) R (g h) (u h)
  clears : ∀ j, ∑ h, u h j = supplyC (θ j) (K j) (c j) (q j)

omit [Fintype Hh] in
theorem box_bounds {S : Hh → ℝ} {φ : ℝ} {w : Hh → ℝ} (hw : w ∈ NegishiIncome.box S φ) (h : Hh) :
    S h ≤ w h ∧ w h ≤ S h / φ :=
  hw h (mem_univ h)

theorem logplus_exists [Nonempty Hh] {θ K c : J → ℝ} (hθ : ∀ j, 0 < θ j) (hc0 : ∀ j, 0 ≤ c j)
    (hK : ∀ j, 0 < K j) {π : Hh → Sx → ℝ} {R : Sx → J → ℝ} {S : Hh → ℝ}
    (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1)
    (hR : ∀ s j, 0 ≤ R s j) (hcov : ∀ s, ∃ j, 0 < R s j) (hpay : ∀ j, ∃ s, 0 < R s j)
    {g g' : Hh → ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hb : ∀ h, Bonus (g h) (g' h) B) :
    ∃ q u, GEq θ K c π R g S q u := by
  have hSx : Nonempty Sx := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := hπ1 (Classical.arbitrary Hh)
    simp at this
  set Bp : ℝ := 1 + B with hBp
  have hBp0 : 0 < Bp := by linarith
  set St : Hh → ℝ := fun h => S h / Bp with hSt
  have hSt0 : ∀ h, 0 < St h := fun h => div_pos (hS h) hBp0
  set φ : ℝ := 1 / Bp with hφ
  have hφ0 : 0 < φ := one_div_pos.2 hBp0
  have hφ1 : φ ≤ 1 := by rw [hφ, div_le_one hBp0]; linarith
  set bx := NegishiIncome.box St φ with hbx
  set hi : Hh → ℝ := fun h => St h / φ with hhi
  obtain ⟨⟨h0, s0⟩, hmin⟩ := Finite.exists_min (fun p : Hh × Sx => St p.1 * π p.1 p.2)
  set m := St h0 * π h0 s0 with hmdef
  have hm : 0 < m := mul_pos (hSt0 h0) (hπ h0 s0)
  have hlo : ∀ h s, m ≤ St h * π h s := fun h s => hmin (h, s)
  set ε := eps (Dc θ c K π R g hi) m with hε
  have hε0 : 0 < ε := div_pos (Real.exp_pos _) two_pos
  -- the parametrised planner on the weight box
  let Fp : ↥bx × (Hh → J → ℝ) → ℝ := fun pr => Fg θ c π R g ε (pr.1.1, pr.2)
  have hFg : Continuous fun pr : (Hh → ℝ) × (Hh → J → ℝ) => Fg θ c π R g ε pr := by
    unfold Fg
    refine Continuous.sub (continuous_finsetSum _ fun h _ => ?_) ?_
    · refine ((continuous_apply h).comp continuous_fst).mul
        (continuous_finsetSum _ fun s _ => continuous_const.mul ?_)
      have hW : Continuous fun pr : (Hh → ℝ) × (Hh → J → ℝ) => W R (pr.2 h) s :=
        (W_cont R h s).comp continuous_snd
      exact ((hW.max continuous_const).log fun pr =>
        (lt_of_lt_of_le hε0 (le_max_right _ _)).ne').add ((hb h).cont.comp hW)
    · unfold costs; fun_prop
  have hFp : Continuous Fp := hFg.comp (continuous_subtype_val.prodMap continuous_id)
  have hne : ({v | Feas K v} : Set (Hh → J → ℝ)).Nonempty := ⟨ev K, ev_feas hK⟩
  have hex : ∀ p : ↥bx, (argmax Fp (fun _ => {v | Feas K v}) p).Nonempty := fun p =>
    argmax_nonempty _ _ p (feas_compact K) hne (hFp.comp (Continuous.prodMk_right p))
  choose sel hsel using hex
  have hwb : ∀ p : ↥bx, ∀ h, St h ≤ p.1 h ∧ p.1 h ≤ hi h := fun p h => box_bounds p.2 h
  have hflr : ∀ (p : ↥bx) (x : Hh → J → ℝ), x ∈ argmax Fp (fun _ => {v | Feas K v}) p →
      ∀ h s, 2 * ε ≤ W R (x h) s := fun p x hx h s =>
    floor_g hθ hc0 hK hπ hπ1 hR hcov hb hm hlo (fun h => (hwb p h).1) (fun h => (hwb p h).2)
      hx.1 (hx.2 (ev K) (ev_feas hK)) h s
  have hwpos : ∀ p : ↥bx, ∀ h, 0 < p.1 h := fun p h => (hSt0 h).trans_le (hwb p h).1
  have huniq : ∀ p x x', x ∈ argmax Fp (fun _ => {v | Feas K v}) p →
      x' ∈ argmax Fp (fun _ => {v | Feas K v}) p → prof R x = prof R x' := fun p x x' hx hx' =>
    prof_unique hθ hπ hb hε0 (hwpos p) hx.1 hx'.1 hx.2 hx'.2
      (fun h s => by linarith [hflr p x hx h s]) (fun h s => by linarith [hflr p x' hx' h s])
  have hPc : Continuous fun p => prof R (sel p) :=
    argmax_image_continuous Fp hFp (feas_closed K) (feas_compact K) (prof R)
      (continuous_pi fun h => continuous_pi fun s => W_cont R h s) huniq sel hsel
  -- spending shares
  set Φ : ↥bx → Hh → ℝ := fun p h => spendG (π h) (g' h) (fun s => W R (sel p h) s) with hΦ
  have hΦc : ∀ h, Continuous fun p => Φ p h := fun h => by
    simp only [hΦ, spendG]
    refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
    have hc : Continuous fun p => W R (sel p h) s :=
      (continuous_apply s).comp ((continuous_apply h).comp hPc)
    have hf : ContinuousOn (fun x : ℝ => 1 + x * g' h x) (Ioi 0) :=
      continuousOn_const.add (continuousOn_id.mul (hb h).dcont)
    exact hf.comp_continuous hc fun p => mem_Ioi.2 (by linarith [hflr p _ (hsel p) h s])
  have hΦb : ∀ p h, 1 ≤ Φ p h ∧ Φ p h ≤ Bp := fun p h =>
    spendG_bounds (hπ h) (hπ1 h) (hb h) fun s => by linarith [hflr p _ (hsel p) h s]
  set Φt : Hh → (Hh → ℝ) → ℝ := fun h w => (if hw : w ∈ bx then Φ ⟨w, hw⟩ h else Bp) / Bp
    with hΦt
  have hcont : ∀ h, ContinuousOn (Φt h) bx := fun h => by
    rw [continuousOn_iff_continuous_domRestrict]
    show Continuous fun p : ↥bx => Φt h p.1
    have e : (fun p : ↥bx => Φt h p.1) = fun p : ↥bx => Φ p h / Bp := funext fun p => by
      simp only [hΦt, p.2, ↓reduceDIte]
    rw [e]
    exact (hΦc h).div_const _
  have hlow : ∀ h, ∀ w ∈ bx, φ ≤ Φt h w := fun h w hw => by
    simp only [hΦt, hw, ↓reduceDIte, hφ]
    exact div_le_div_of_nonneg_right (hΦb _ h).1 hBp0.le
  have hhigh : ∀ h, ∀ w ∈ bx, Φt h w ≤ 1 := fun h w hw => by
    simp only [hΦt, hw, ↓reduceDIte]
    rw [div_le_one hBp0]; exact (hΦb _ h).2
  obtain ⟨w, hw0, hfix⟩ := NegishiIncome.weights_exist hSt0 hφ0 hφ1 hcont hlow hhigh
  have hw : w ∈ bx := hw0
  set p : ↥bx := ⟨w, hw⟩
  set u := sel p with hu
  have hup := hsel p
  have hfu : Feas K u := hup.1
  have hWu : ∀ h s, 0 < W R (u h) s := fun h s => by linarith [hflr p u hup h s]
  have hbudgetw : ∀ h, w h * Φ p h = S h := fun h => by
    have h1 := hfix h
    have e : Φt h w = Φ p h / Bp := by simp only [hΦt, hw, ↓reduceDIte]; rfl
    rw [e] at h1
    have h2 : (w h * (Φ p h / Bp)) * Bp = w h * Φ p h := by
      rw [mul_div_assoc', div_mul_cancel₀ _ hBp0.ne']
    rw [← h2, h1]
    show S h / Bp * Bp = S h
    exact div_mul_cancel₀ _ hBp0.ne'
  -- prices
  have hvi : ∀ v : Hh → J → ℝ, Feas K v →
      ∑ j, ∑ h, (resvG (π h) R (g' h) (w h) (u h) j - (c j + (∑ k, u k j) / θ j))
        * (v h j - u h j) ≤ 0 := fun v hv =>
    planner_vi_g hθ hR hb hε0 hfu (hflr p u hup) (fun v hv => hup.2 v hv) hv
  have hres : ∀ h j, 0 < resvG (π h) R (g' h) (w h) (u h) j := fun h j => by
    obtain ⟨s, hs⟩ := hpay j
    unfold resvG
    have hk : ∀ t, 0 < π h t * mu (g' h) (W R (u h) t) := fun t =>
      mul_pos (hπ h t) (mu_pos (hb h) (hWu h t))
    exact mul_pos (hwpos p h) (Finset.sum_pos' (fun t _ => mul_nonneg (hk t).le (hR t j))
      ⟨s, Finset.mem_univ s, mul_pos (hk s) hs⟩)
  have hcol : ∀ j, ∃ q, 0 < q ∧ (∀ h, resvG (π h) R (g' h) (w h) (u h) j ≤ q) ∧
      (∀ h, 0 < u h j → resvG (π h) R (g' h) (w h) (u h) j = q) ∧
      ∑ h, u h j = supplyC (θ j) (K j) (c j) q := by
    intro j
    refine column (hθ j) (hK j) (fun h => hres h j) (fun h => hfu.1 h j) (hfu.2 j)
      fun y hy hyK => ?_
    have hv : Feas K (fun h k => if k = j then y h else u h k) := by
      refine ⟨fun h k => ?_, fun k => ?_⟩
      · by_cases hk : k = j
        · simp only [hk, ite_true]; exact hy h
        · simp only [hk, ite_false]; exact hfu.1 h k
      · by_cases hk : k = j
        · subst hk; simpa using hyK
        · simp only [hk, ite_false]; exact hfu.2 k
    have h1 := hvi _ hv
    rw [Finset.sum_eq_single j] at h1
    · simpa using h1
    · intro k _ hk
      exact Finset.sum_eq_zero fun h _ => by simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  choose q hq0 hqle hqeq hqcl using hcol
  have hbud : ∀ h, ∑ j, q j * u h j = S h := fun h => by
    have e1 : ∑ j, q j * u h j = ∑ j, resvG (π h) R (g' h) (w h) (u h) j * u h j :=
      Finset.sum_congr rfl fun j _ => by
        rcases (hfu.1 h j).lt_or_eq with hh | hh
        · rw [hqeq j h hh]
        · rw [← hh]; ring
    rw [e1, resvG_dot, ← hbudgetw h]
    congr 1
    simp only [hΦ, spendG]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc, mu_mul (hWu h s)]
  refine ⟨q, u, ⟨hfu, hq0, hbud, hWu, fun h v hv hWv hbv => ?_, hqcl⟩⟩
  exact house_optimal (hπ h) (hb h) (hwpos p h) (hfu.1 h) (hWu h) (fun j => hqle j h)
    (fun j hj => hqeq j h hj) (hbud h) hv hWv hbv

end LogPlusOverlap

end

#print axioms LogPlusOverlap.tangent
#print axioms LogPlusOverlap.floor_g
#print axioms LogPlusOverlap.prof_unique
#print axioms LogPlusOverlap.planner_vi_g
#print axioms LogPlusOverlap.house_optimal
#print axioms LogPlusOverlap.logplus_exists
