import ScaleLaw

/-! Stage 527 (draft): scale that costs savings.

In stage 523 additions to scale were free. Here a fraction `σ` of total savings `A` is spent on scale, which adds
`κ σ A`; projects are financed from the rest, `(1 − σ) S`.

(i) `uses`: savings are split exactly between scale and projects.
(ii) `cstep_exists`, `cstep_good`, `cstep_unique`, `cpath_exists_unique`: exactly one path.
(iii) `costly_grow`: if `g > 1`, `g ≤ (1 − σ) β₀ lo` and `g ≤ 1 − dep + κ σ / (1 − σ)`, savings and scale grow
      without bound. Spending more on scale helps the second condition and hurts the first.
(iv) `costly_shrink`: if `b (1 − σ) + w κ σ ≤ ρ` and `b M + w (1 − dep) ≤ ρ w` with `ρ < 1`, both vanish.
(v) `no_investment`: with `σ = 0` and `dep ≥ 0` scale never rises, so totals stay bounded when `b < 1`.

Limits: `σ` is a fixed rule, not chosen by firms or voted; a gap remains between (iii) and (iv). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Filter Topology

namespace CostlyScale
open OverlapUniqueness OverlapHeteroExistence EndogenousCycle InvestmentGrowth ScaleLaw

variable {Sx J Hh : Type*} [Fintype Sx] [Fintype J] [Fintype Hh]

/-- One period. -/
def CStep (E : Economy Sx J Hh) (σ dep κ : ℝ) (x : (Hh → ℝ) × ℝ) (s : Sx)
    (y : (Hh → ℝ) × ℝ) : Prop :=
  (∃ hk : 0 < x.2, Step (scale E x.2 hk) (fun h => (1 - σ) * x.1 h) s y.1) ∧
    y.2 = (1 - dep) * x.2 + κ * σ * ∑ h, x.1 h

/-- (i) Savings are split between scale and projects. -/
theorem uses (σ : ℝ) (S : Hh → ℝ) : ∑ h, (1 - σ) * S h + σ * ∑ h, S h = ∑ h, S h := by
  rw [← Finset.mul_sum]; ring

section steps
variable {E : Economy Sx J Hh} {σ dep κ : ℝ}

theorem to_k {x y : (Hh → ℝ) × ℝ} {s : Sx} (h : CStep E σ dep κ x s y) :
    KStep E dep 0 (fun k => (1 - σ) * x.1 k, x.2) s
      (y.1, (1 - dep) * x.2 + 0 * ∑ k, (1 - σ) * x.1 k) :=
  ⟨h.1, rfl⟩

/-- (ii) A next state exists. -/
theorem cstep_exists [Nonempty Hh] (hσ1 : σ < 1) {x : (Hh → ℝ) × ℝ} (hx : Good x) (s : Sx) :
    ∃ y, CStep E σ dep κ x s y := by
  obtain ⟨S', h⟩ := step_exists (scale E x.2 hx.2)
    (fun k => mul_pos (sub_pos.2 hσ1) (hx.1 k)) s
  exact ⟨(S', (1 - dep) * x.2 + κ * σ * ∑ h, x.1 h), ⟨hx.2, h⟩, rfl⟩

/-- (ii) Admissibility is preserved. -/
theorem cstep_good [Nonempty Hh] (hdep : dep ≤ 1) (hκ : 0 < κ) (hσ : 0 < σ)
    {x y : (Hh → ℝ) × ℝ} {s : Sx} (hx : Good x) (h : CStep E σ dep κ x s y) : Good y := by
  obtain ⟨⟨hk, hs⟩, hy⟩ := h
  refine ⟨fun k => step_pos _ hs k, ?_⟩
  rw [hy]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hdep) hk.le)
    (mul_pos (mul_pos hκ hσ) (total_pos hx.1))

/-- (ii) The next state is unique. -/
theorem cstep_unique (hσ1 : σ < 1) {x y z : (Hh → ℝ) × ℝ} {s : Sx} (hx : Good x)
    (h1 : CStep E σ dep κ x s y) (h2 : CStep E σ dep κ x s z) : y = z := by
  obtain ⟨⟨_, a⟩, ha⟩ := h1
  obtain ⟨⟨_, b⟩, hb⟩ := h2
  exact Prod.ext (step_unique _ (fun k => mul_pos (sub_pos.2 hσ1) (hx.1 k)) a b)
    (ha.trans hb.symm)

/-- (ii) Exactly one path. -/
theorem cpath_exists_unique [Nonempty Hh] (hσ : 0 < σ) (hσ1 : σ < 1) (hdep : dep ≤ 1)
    (hκ : 0 < κ) {x0 : (Hh → ℝ) × ℝ} (hx0 : Good x0) (ω : ℕ → Sx) :
    ∃ x : ℕ → (Hh → ℝ) × ℝ, (x 0 = x0 ∧ ∀ t, CStep E σ dep κ (x t) (ω t) (x (t + 1))) ∧
      (∀ t, Good (x t)) ∧
      ∀ y : ℕ → (Hh → ℝ) × ℝ, (y 0 = x0 ∧ ∀ t, CStep E σ dep κ (y t) (ω t) (y (t + 1))) →
        y = x :=
  CrraCycle.path_of (fun _ hx s => cstep_exists hσ1 hx s)
    (fun _ _ _ hx h => cstep_good hdep hκ hσ hx h)
    (fun _ _ _ _ hx h1 h2 => cstep_unique hσ1 hx h1 h2) hx0 ω

/-- (iii) Sufficient condition for growth. -/
theorem costly_grow [Nonempty Hh] {β0 : ℝ} (hβ00 : 0 ≤ β0) (hβ0 : ∀ h, β0 ≤ E.β h)
    {ℓ : J → ℝ} (hℓK : ∀ j, ℓ j ≤ E.K j)
    (hℓ : ∀ j, (E.c j + ℓ j / E.θ j) * ℓ j * Fintype.card J ≤ 1) {lo : Sx → ℝ}
    (hlo : ∀ s j, lo s ≤ E.R s j * ℓ j) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hdep : dep ≤ 1)
    (hκ : 0 ≤ κ) {x : ℕ → (Hh → ℝ) × ℝ} {ω : ℕ → Sx} (hgood : ∀ t, Good (x t))
    (hstep : ∀ t, CStep E σ dep κ (x t) (ω t) (x (t + 1))) {g : ℝ} (hg : 1 < g)
    (hge : ∀ t, g ≤ (1 - σ) * (β0 * lo (ω t))) (hgk : g ≤ 1 - dep + κ * σ / (1 - σ)) :
    Tendsto (fun t => ∑ h, (x t).1 h) atTop atTop ∧
      Tendsto (fun t => (x t).2) atTop atTop := by
  have h1σ : 0 < 1 - σ := sub_pos.2 hσ1
  set a : ℕ → ℝ := fun t => (1 - σ) * ∑ h, (x t).1 h with ha
  set m : ℕ → ℝ := fun t => min (a t) (x t).2 with hm
  have hA : ∀ t, 0 < ∑ h, (x t).1 h := fun t => total_pos (hgood t).1
  have hat : ∀ t, ∑ h, (1 - σ) * (x t).1 h = a t := fun t => by simp only [ha, Finset.mul_sum]
  have hm0 : ∀ t, 0 < m t := fun t => lt_min (mul_pos h1σ (hA t)) (hgood t).2
  have h1 : ∀ t, g * m t ≤ m (t + 1) := fun t => by
    refine le_min ?_ ?_
    · have hlow := total_lower hβ00 hβ0 hℓK hℓ hlo
        (by rw [hat]; exact mul_pos h1σ (hA t)) (to_k (hstep t))
      simp only [hat] at hlow
      have b1 := mul_le_mul_of_nonneg_left hlow h1σ.le
      have b2 := mul_le_mul_of_nonneg_right (hge t) (hm0 t).le
      calc g * m t ≤ (1 - σ) * (β0 * lo (ω t)) * m t := b2
        _ = (1 - σ) * (β0 * lo (ω t) * m t) := by ring
        _ ≤ a (t + 1) := by simp only [ha]; exact b1
    · rw [(hstep t).2]
      have hmA : m t ≤ a t := min_le_left _ _
      have hmk : m t ≤ (x t).2 := min_le_right _ _
      have a1 := mul_le_mul_of_nonneg_left hmk (sub_nonneg.2 hdep)
      have hks : 0 ≤ κ * σ := mul_nonneg hκ hσ0
      have a2 : κ * σ / (1 - σ) * m t ≤ κ * σ * ∑ h, (x t).1 h := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1σ]
        have := mul_le_mul_of_nonneg_left hmA hks
        simp only [ha] at this
        linarith
      have a3 := mul_le_mul_of_nonneg_right hgk (hm0 t).le
      have a4 : (1 - dep + κ * σ / (1 - σ)) * m t
          = (1 - dep) * m t + κ * σ / (1 - σ) * m t := by ring
      linarith
  have hind : ∀ t, g ^ t * m 0 ≤ m t := fun t => by
    induction t with
    | zero => simp
    | succ n ih =>
        have h3 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ g)
        calc g ^ (n + 1) * m 0 = g * (g ^ n * m 0) := by ring
          _ ≤ _ := le_trans h3 (h1 n)
  have hlim := (tendsto_pow_atTop_atTop_of_one_lt hg).atTop_mul_const (hm0 0)
  refine ⟨?_, tendsto_atTop_mono (fun t => le_trans (hind t) (min_le_right _ _)) hlim⟩
  have hlimA := tendsto_atTop_mono (fun t => le_trans (hind t) (min_le_left _ _)) hlim
  have e : (fun t => ∑ h, (x t).1 h) = fun t => a t / (1 - σ) := by
    funext t; simp only [ha]; field_simp
  rw [e]
  exact hlimA.atTop_div_const h1σ

/-- (iv) Sufficient condition for decline. -/
theorem costly_shrink [Nonempty Hh] {M : ℝ} (hM : ∀ s, ∑ j, E.R s j * E.K j ≤ M) {w ρ : ℝ}
    (hw : 0 < w) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h1 : E.b * (1 - σ) + w * κ * σ ≤ ρ)
    (h2 : E.b * M + w * (1 - dep) ≤ ρ * w) {x : ℕ → (Hh → ℝ) × ℝ} {ω : ℕ → Sx}
    (hgood : ∀ t, Good (x t)) (hstep : ∀ t, CStep E σ dep κ (x t) (ω t) (x (t + 1))) :
    Tendsto (fun t => ∑ h, (x t).1 h) atTop (𝓝 0) ∧
      Tendsto (fun t => (x t).2) atTop (𝓝 0) := by
  set L : ℕ → ℝ := fun t => ∑ h, (x t).1 h + w * (x t).2 with hL
  have hA : ∀ t, 0 ≤ ∑ h, (x t).1 h := fun t => Finset.sum_nonneg fun h _ => ((hgood t).1 h).le
  have hk : ∀ t, 0 ≤ (x t).2 := fun t => (hgood t).2.le
  have hdec : ∀ t, L (t + 1) ≤ ρ * L t := fun t => by
    have a1 := total_upper hM (to_k (hstep t))
    have e : ∑ k, (1 - σ) * (x t).1 k = (1 - σ) * ∑ k, (x t).1 k := by rw [Finset.mul_sum]
    simp only [e] at a1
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

/-- (v) Without spending on scale, scale never rises. -/
theorem no_investment (hdep : 0 ≤ dep) {x : ℕ → (Hh → ℝ) × ℝ} {ω : ℕ → Sx}
    (hstep : ∀ t, CStep E 0 dep κ (x t) (ω t) (x (t + 1))) (t : ℕ) : (x t).2 ≤ (x 0).2 := by
  induction t with
  | zero => exact le_rfl
  | succ n ih =>
      obtain ⟨⟨hk, _⟩, hy⟩ := hstep n
      have := mul_nonneg hdep hk.le
      rw [hy, mul_zero, zero_mul, add_zero]
      linarith

end steps

end CostlyScale

end

#print axioms CostlyScale.uses
#print axioms CostlyScale.cpath_exists_unique
#print axioms CostlyScale.costly_grow
#print axioms CostlyScale.costly_shrink
#print axioms CostlyScale.no_investment
