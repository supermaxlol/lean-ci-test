import CostlyGrowth
import CrraCycle

/-! Stage 523 (draft): growth when productive scale is a state of its own.

Stages 498, 505, 511, 515 and 522 set scale equal to total savings. Here the state is savings `S` and a scale `k`
that multiplies marginal supply `θ_j` and capacity `K_j`. Scale depreciates and is added to by the activity financed:
`k' = (1 − dep) k + ι A`, where `A` is total savings.

(i) `kstep_exists`, `kstep_good`, `kstep_unique`, `kpath_exists_unique`: exactly one path.
(ii) `kstep_homogeneous`: multiplying savings and scale by a factor multiplies the next state by it.
(iii) `bounded_scale`, `no_addition`: while scale is bounded, total savings are bounded; in particular without
      additions (`ι = 0`, household saving rates below one) there is no unbounded growth. So growth needs a growing scale.
(iv) `financed`, `total_lower`: some project is financed on the scale `ℓ_j min(A, k)`.
(v) `both_grow`: if `g > 1`, `g ≤ β₀ lo` and `g ≤ 1 − dep + ι`, total savings and scale both grow without bound.
(vi) `both_shrink`: if weights satisfy `b + w ι ≤ ρ` and `b M + w (1 − dep) ≤ ρ w` with `ρ < 1`, both vanish.

Limits: additions to scale follow activity and use no resources (learning by doing); the law of motion is assumed
rather than chosen by firms; (v) and (vi) are sufficient conditions, with a gap between them. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Filter Topology

namespace ScaleLaw
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InvestmentGrowth CostlyGrowth

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- One period. The state is savings and scale. -/
def KStep (E : Economy Sx J Hh) (dep ι : ℝ) (x : (Hh → ℝ) × ℝ) (s : Sx) (y : (Hh → ℝ) × ℝ) : Prop :=
  (∃ hk : 0 < x.2, Step (scale E x.2 hk) x.1 s y.1) ∧ y.2 = (1 - dep) * x.2 + ι * ∑ h, x.1 h

/-- Admissible states. -/
def Good (x : (Hh → ℝ) × ℝ) : Prop := (∀ h, 0 < x.1 h) ∧ 0 < x.2

section steps
variable {E : Economy Sx J Hh} {dep ι : ℝ}

/-- (i) A next state exists. -/
theorem kstep_exists [Nonempty Hh] {x : (Hh → ℝ) × ℝ} (hx : Good x) (s : Sx) :
    ∃ y, KStep E dep ι x s y := by
  obtain ⟨S', h⟩ := step_exists (scale E x.2 hx.2) hx.1 s
  exact ⟨(S', (1 - dep) * x.2 + ι * ∑ h, x.1 h), ⟨hx.2, h⟩, rfl⟩

/-- (i) Admissibility is preserved. -/
theorem kstep_good [Nonempty Hh] (hdep : dep ≤ 1) (hι : 0 < ι) {x y : (Hh → ℝ) × ℝ} {s : Sx}
    (hx : Good x) (h : KStep E dep ι x s y) : Good y := by
  obtain ⟨⟨hk, hs⟩, hy⟩ := h
  refine ⟨fun k => step_pos _ hs k, ?_⟩
  rw [hy]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hdep) hk.le)
    (mul_pos hι (total_pos hx.1))

/-- (i) The next state is unique. -/
theorem kstep_unique {x y z : (Hh → ℝ) × ℝ} {s : Sx} (hx : Good x) (h1 : KStep E dep ι x s y)
    (h2 : KStep E dep ι x s z) : y = z := by
  obtain ⟨⟨_, a⟩, ha⟩ := h1
  obtain ⟨⟨_, b⟩, hb⟩ := h2
  exact Prod.ext (step_unique _ hx.1 a b) (ha.trans hb.symm)

/-- (i) Exactly one path. -/
theorem kpath_exists_unique [Nonempty Hh] (hdep : dep ≤ 1) (hι : 0 < ι) {x0 : (Hh → ℝ) × ℝ}
    (hx0 : Good x0) (ω : ℕ → Sx) :
    ∃ x : ℕ → (Hh → ℝ) × ℝ, (x 0 = x0 ∧ ∀ t, KStep E dep ι (x t) (ω t) (x (t + 1))) ∧
      (∀ t, Good (x t)) ∧
      ∀ y : ℕ → (Hh → ℝ) × ℝ, (y 0 = x0 ∧ ∀ t, KStep E dep ι (y t) (ω t) (y (t + 1))) → y = x :=
  CrraCycle.path_of (fun _ hx s => kstep_exists hx s) (fun _ _ _ hx h => kstep_good hdep hι hx h)
    (fun _ _ _ _ hx h1 h2 => kstep_unique hx h1 h2) hx0 ω

/-- (ii) Homogeneity of degree one. -/
theorem kstep_homogeneous {g : ℝ} (hg : 0 < g) {x y : (Hh → ℝ) × ℝ} {s : Sx}
    (h : KStep E dep ι x s y) :
    KStep E dep ι (fun k => g * x.1 k, g * x.2) s (fun k => g * y.1 k, g * y.2) := by
  obtain ⟨⟨hk, hs⟩, hy⟩ := h
  have hk' : 0 < g * x.2 := mul_pos hg hk
  refine ⟨⟨hk', ?_⟩, ?_⟩
  · have h1 := step_scale (scale E x.2 hk) hg hs
    have e : scale (scale E x.2 hk) g hg = scale E (g * x.2) hk' := by
      unfold scale
      simp only [mul_assoc]
    rw [e] at h1
    exact h1
  · change g * y.2 = (1 - dep) * (g * x.2) + ι * ∑ k, g * x.1 k
    rw [hy, ← Finset.mul_sum]
    ring

/-- One-period bound on the total. -/
theorem total_upper [Nonempty Hh] {M : ℝ} (hM : ∀ s, ∑ j, E.R s j * E.K j ≤ M)
    {x y : (Hh → ℝ) × ℝ} {s : Sx} (h : KStep E dep ι x s y) :
    ∑ h, y.1 h ≤ E.b * (x.2 * M + ∑ h, x.1 h) := by
  obtain ⟨⟨hk, hs⟩, _⟩ := h
  refine total_step (scale E x.2 hk) (M := x.2 * M) (fun t => ?_) hs
  have e : ∑ j, (scale E x.2 hk).R t j * (scale E x.2 hk).K j
      = x.2 * ∑ j, E.R t j * E.K j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change E.R t j * (x.2 * E.K j) = _
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (hM t) hk.le

/-- (iii) While scale is bounded, total savings are bounded. -/
theorem bounded_scale [Nonempty Hh] {M B kb : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ s, ∑ j, E.R s j * E.K j ≤ M) (hB : E.b * (kb * M + B) ≤ B)
    {x : ℕ → (Hh → ℝ) × ℝ} {ω : ℕ → Sx} (hstep : ∀ t, KStep E dep ι (x t) (ω t) (x (t + 1)))
    (hkb : ∀ t, (x t).2 ≤ kb) (h0 : ∑ h, (x 0).1 h ≤ B) (t : ℕ) : ∑ h, (x t).1 h ≤ B := by
  induction t with
  | zero => exact h0
  | succ n ih =>
      refine le_trans (total_upper hM (hstep n)) (le_trans ?_ hB)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right (hkb n) hM0) ih) (b_pos E).le

/-- (iii) Without additions to scale, totals are bounded. -/
theorem no_addition [Nonempty Hh] {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s, ∑ j, E.R s j * E.K j ≤ M)
    (hb : E.b < 1) (hdep : 0 ≤ dep) {x : ℕ → (Hh → ℝ) × ℝ} {ω : ℕ → Sx}
    (hstep : ∀ t, KStep E dep 0 (x t) (ω t) (x (t + 1))) :
    ∃ B, ∀ t, ∑ h, (x t).1 h ≤ B := by
  have hkb : ∀ t, (x t).2 ≤ (x 0).2 := fun t => by
    induction t with
    | zero => exact le_rfl
    | succ n ih =>
        obtain ⟨⟨hk, _⟩, hy⟩ := hstep n
        have := mul_nonneg hdep hk.le
        rw [hy]
        linarith
  refine ⟨max (∑ h, (x 0).1 h) (E.b * ((x 0).2 * M) / (1 - E.b)),
    bounded_scale hM0 hM ?_ hstep hkb (le_max_left _ _)⟩
  have h1 := le_max_right (∑ h, (x 0).1 h) (E.b * ((x 0).2 * M) / (1 - E.b))
  rw [div_le_iff₀ (sub_pos.2 hb)] at h1
  linarith

/-- (iv) Some project is financed on the scale `ℓ min(A, k)`. -/
theorem financed {k : ℝ} (hk : 0 < k) {S : Hh → ℝ} (hA : 0 < ∑ h, S h) {q : J → ℝ}
    {u : Hh → J → ℝ} (e : Eqm (scale E k hk) S q u) {ℓ : J → ℝ} (hℓK : ∀ j, ℓ j ≤ E.K j)
    (hℓ : ∀ j, (E.c j + ℓ j / E.θ j) * ℓ j * Fintype.card J ≤ 1) :
    ∃ j, min (∑ h, S h) k * ℓ j ≤ ∑ h, u h j := by
  set A := ∑ h, S h with hAdef
  set m := min A k with hm
  have hm0 : 0 < m := lt_min hA hk
  have hmA : m ≤ A := min_le_left _ _
  have hmk : m ≤ k := min_le_right _ _
  by_contra hc
  push Not at hc
  have hsp : ∑ j, q j * (∑ h, u h j) = A := spending _ e
  have hne : (Finset.univ : Finset J).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.sum_empty] at hsp
    linarith
  have hn : (0 : ℝ) < Fintype.card J := by
    rw [← Finset.card_univ]; exact_mod_cast Finset.card_pos.2 hne
  have hterm : ∀ j, q j * (∑ h, u h j) < A / Fintype.card J := fun j => by
    set X := ∑ h, u h j with hX
    have hX0 : 0 ≤ X := cap_nonneg e j
    have hθ := E.hθ j
    rcases eq_or_lt_of_le hX0 with h0 | h0
    · rw [← h0, mul_zero]; exact div_pos hA hn
    · have hcl : X = min (k * E.θ j * max (q j - E.c j) 0) (k * E.K j) := e.clears j
      have hℓ0 : 0 < ℓ j := by
        by_contra hneg
        have := mul_nonpos_of_nonneg_of_nonpos hm0.le (not_lt.1 hneg)
        linarith [hc j]
      have hlt : X < k * E.K j := by
        have a1 := mul_le_mul_of_nonneg_right hmk hℓ0.le
        have a2 := mul_le_mul_of_nonneg_left (hℓK j) hk.le
        linarith [hc j]
      have hX1 : X = k * E.θ j * max (q j - E.c j) 0 := by
        rcases min_choice (k * E.θ j * max (q j - E.c j) 0) (k * E.K j) with hm' | hm'
        · exact hcl.trans hm'
        · exact absurd (hcl.trans hm') hlt.ne
      have hX2 : X = k * E.θ j * (q j - E.c j) := by
        rcases le_total (q j - E.c j) 0 with h4 | h4
        · rw [max_eq_right h4, mul_zero] at hX1; linarith
        · rwa [max_eq_left h4] at hX1
      have hq : q j = E.c j + X / k / E.θ j := by
        rw [hX2]
        have := hk.ne'
        have := hθ.ne'
        field_simp
        ring
      have hx1 : X / k < ℓ j := by
        rw [div_lt_iff₀ hk]
        have a1 := mul_le_mul_of_nonneg_right hmk hℓ0.le
        linarith [hc j]
      have hq1 : q j < E.c j + ℓ j / E.θ j := by
        rw [hq]
        have := div_lt_div_of_pos_right hx1 hθ
        linarith
      have h5 : q j * X < (E.c j + ℓ j / E.θ j) * (m * ℓ j) :=
        mul_lt_mul'' hq1 (hc j) (e.price_pos j).le hX0
      rw [lt_div_iff₀ hn]
      calc q j * X * Fintype.card J
          < (E.c j + ℓ j / E.θ j) * (m * ℓ j) * Fintype.card J := mul_lt_mul_of_pos_right h5 hn
        _ = m * ((E.c j + ℓ j / E.θ j) * ℓ j * Fintype.card J) := by ring
        _ ≤ m * 1 := mul_le_mul_of_nonneg_left (hℓ j) hm0.le
        _ ≤ A := by linarith
  have h7 := Finset.sum_lt_sum_of_nonempty hne fun j _ => hterm j
  rw [hsp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne'] at h7
  exact lt_irrefl _ h7

/-- (iv) Lower bound on the next total. -/
theorem total_lower [Nonempty Hh] {β0 : ℝ} (hβ00 : 0 ≤ β0) (hβ0 : ∀ h, β0 ≤ E.β h) {ℓ : J → ℝ}
    (hℓK : ∀ j, ℓ j ≤ E.K j)
    (hℓ : ∀ j, (E.c j + ℓ j / E.θ j) * ℓ j * Fintype.card J ≤ 1) {lo : Sx → ℝ}
    (hlo : ∀ s j, lo s ≤ E.R s j * ℓ j) {x y : (Hh → ℝ) × ℝ} {s : Sx}
    (hA : 0 < ∑ h, x.1 h) (h : KStep E dep ι x s y) :
    β0 * lo s * min (∑ h, x.1 h) x.2 ≤ ∑ h, y.1 h := by
  obtain ⟨⟨hk, q, u, e, hn⟩, _⟩ := h
  set m := min (∑ h, x.1 h) x.2 with hm
  have hm0 : 0 < m := lt_min hA hk
  set E' := scale E x.2 hk with hE'
  set Y : Hh → ℝ := fun h => (1 - E.τ) * income E' q u s h
    + E.τ * ((∑ k, income E' q u s k) / Fintype.card Hh) with hY
  have hS' : ∀ h, y.1 h = E.β h * Y h := hn
  have hY0 : ∀ h, 0 ≤ Y h := fun h =>
    add_nonneg (mul_nonneg (sub_nonneg.2 E.hτ1) (income_pos E' e s h).le)
      (mul_nonneg E.hτ0 (div_nonneg (Finset.sum_nonneg fun k _ => (income_pos E' e s k).le)
        (Nat.cast_nonneg _)))
  have hsum : ∑ h, Y h = ∑ j, E.R s j * (∑ h, u h j) + surplus E' q u :=
    (pool_conserves E' q u s).trans (income_sum E' q u s)
  have hdn : m * lo s ≤ ∑ j, E.R s j * (∑ h, u h j) := by
    obtain ⟨j, hj⟩ := financed hk hA e hℓK hℓ
    have h1 := Finset.single_le_sum (f := fun j => E.R s j * ∑ h, u h j)
      (fun k _ => mul_nonneg (E.hR s k) (cap_nonneg e k)) (Finset.mem_univ j)
    have h2 := mul_le_mul_of_nonneg_left hj (E.hR s j)
    have h3 := mul_le_mul_of_nonneg_left (hlo s j) hm0.le
    have h4 : m * (E.R s j * ℓ j) = E.R s j * (m * ℓ j) := by ring
    linarith
  have hs0 := surplus_nonneg E' e
  simp only [hS']
  have a1 : β0 * ∑ h, Y h ≤ ∑ h, E.β h * Y h := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hβ0 h) (hY0 h)
  have a2 : β0 * (m * lo s) ≤ β0 * ∑ h, Y h :=
    mul_le_mul_of_nonneg_left (by rw [hsum]; linarith) hβ00
  calc β0 * lo s * m = β0 * (m * lo s) := by ring
    _ ≤ _ := le_trans a2 a1

/-- (v) Sufficient condition for growth of savings and scale. -/
theorem both_grow [Nonempty Hh] {β0 : ℝ} (hβ00 : 0 ≤ β0) (hβ0 : ∀ h, β0 ≤ E.β h) {ℓ : J → ℝ}
    (hℓK : ∀ j, ℓ j ≤ E.K j)
    (hℓ : ∀ j, (E.c j + ℓ j / E.θ j) * ℓ j * Fintype.card J ≤ 1) {lo : Sx → ℝ}
    (hlo : ∀ s j, lo s ≤ E.R s j * ℓ j) (hdep : dep ≤ 1) (hι : 0 ≤ ι)
    {x : ℕ → (Hh → ℝ) × ℝ} {ω : ℕ → Sx} (hgood : ∀ t, Good (x t))
    (hstep : ∀ t, KStep E dep ι (x t) (ω t) (x (t + 1))) {g : ℝ} (hg : 1 < g)
    (hge : ∀ t, g ≤ β0 * lo (ω t)) (hgk : g ≤ 1 - dep + ι) :
    Tendsto (fun t => ∑ h, (x t).1 h) atTop atTop ∧
      Tendsto (fun t => (x t).2) atTop atTop := by
  set m : ℕ → ℝ := fun t => min (∑ h, (x t).1 h) (x t).2 with hm
  have hA : ∀ t, 0 < ∑ h, (x t).1 h := fun t => total_pos (hgood t).1
  have hm0 : ∀ t, 0 < m t := fun t => lt_min (hA t) (hgood t).2
  have h1 : ∀ t, g * m t ≤ m (t + 1) := fun t => by
    refine le_min ?_ ?_
    · exact le_trans (mul_le_mul_of_nonneg_right (hge t) (hm0 t).le)
        (total_lower hβ00 hβ0 hℓK hℓ hlo (hA t) (hstep t))
    · rw [(hstep t).2]
      have a1 := mul_le_mul_of_nonneg_left (min_le_right (∑ h, (x t).1 h) (x t).2)
        (sub_nonneg.2 hdep)
      have a2 := mul_le_mul_of_nonneg_left (min_le_left (∑ h, (x t).1 h) (x t).2) hι
      have a3 := mul_le_mul_of_nonneg_right hgk (hm0 t).le
      have a4 : (1 - dep + ι) * m t = (1 - dep) * m t + ι * m t := by ring
      exact le_trans a3 (a4.le.trans (add_le_add a1 a2))
  have hind : ∀ t, g ^ t * m 0 ≤ m t := fun t => by
    induction t with
    | zero => simp
    | succ n ih =>
        have h3 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ g)
        calc g ^ (n + 1) * m 0 = g * (g ^ n * m 0) := by ring
          _ ≤ _ := le_trans h3 (h1 n)
  have hlim := (tendsto_pow_atTop_atTop_of_one_lt hg).atTop_mul_const (hm0 0)
  exact ⟨tendsto_atTop_mono (fun t => le_trans (hind t) (min_le_left _ _)) hlim,
    tendsto_atTop_mono (fun t => le_trans (hind t) (min_le_right _ _)) hlim⟩

/-- (vi) Sufficient condition for decline of both. -/
theorem both_shrink [Nonempty Hh] {M : ℝ} (hM : ∀ s, ∑ j, E.R s j * E.K j ≤ M) {w ρ : ℝ}
    (hw : 0 < w) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h1 : E.b + w * ι ≤ ρ)
    (h2 : E.b * M + w * (1 - dep) ≤ ρ * w) {x : ℕ → (Hh → ℝ) × ℝ} {ω : ℕ → Sx}
    (hgood : ∀ t, Good (x t)) (hstep : ∀ t, KStep E dep ι (x t) (ω t) (x (t + 1))) :
    Tendsto (fun t => ∑ h, (x t).1 h) atTop (𝓝 0) ∧
      Tendsto (fun t => (x t).2) atTop (𝓝 0) := by
  set L : ℕ → ℝ := fun t => ∑ h, (x t).1 h + w * (x t).2 with hL
  have hA : ∀ t, 0 ≤ ∑ h, (x t).1 h := fun t => Finset.sum_nonneg fun h _ => ((hgood t).1 h).le
  have hk : ∀ t, 0 ≤ (x t).2 := fun t => (hgood t).2.le
  have hdec : ∀ t, L (t + 1) ≤ ρ * L t := fun t => by
    have a1 := total_upper hM (hstep t)
    have a2 := (hstep t).2
    have a3 := mul_le_mul_of_nonneg_right h1 (hA t)
    have a4 := mul_le_mul_of_nonneg_right h2 (hk t)
    simp only [hL]
    rw [a2]
    nlinarith
  have hind : ∀ t, L t ≤ ρ ^ t * L 0 := fun t => by
    induction t with
    | zero => simp
    | succ n ih =>
        calc L (n + 1) ≤ ρ * (ρ ^ n * L 0) :=
              le_trans (hdec n) (mul_le_mul_of_nonneg_left ih hρ0)
          _ = _ := by ring
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).mul_const (L 0)
  rw [zero_mul] at hlim
  have hlimw := hlim.div_const w
  rw [zero_div] at hlimw
  refine ⟨squeeze_zero hA (fun t => le_trans ?_ (hind t)) hlim,
    squeeze_zero hk (fun t => ?_) hlimw⟩
  · exact le_add_of_nonneg_right (mul_nonneg hw.le (hk t))
  · rw [le_div_iff₀ hw]
    have h3 : w * (x t).2 ≤ L t := le_add_of_nonneg_left (hA t)
    linarith [hind t]

end steps

end ScaleLaw

end

#print axioms ScaleLaw.kpath_exists_unique
#print axioms ScaleLaw.kstep_homogeneous
#print axioms ScaleLaw.bounded_scale
#print axioms ScaleLaw.no_addition
#print axioms ScaleLaw.financed
#print axioms ScaleLaw.total_lower
#print axioms ScaleLaw.both_grow
#print axioms ScaleLaw.both_shrink
