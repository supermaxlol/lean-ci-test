import StationaryShares

/-! Stage 640 (draft): the stationary share process when every household contributes, for DEPENDENT returns.

Stage 612 built the backward limit `Zlim` and a stationary law for i.i.d. states (product-measure step on paper);
stage 638 left "the stationary law of shares among contributors under dependent returns" OPEN. Here the states are
a two-sided sequence `ω : ℤ → A` with ANY dependence, and everything is pathwise, so no independence is used.

`past ω t i = ω (t − 1 − i)` lists the states before `t`, most recent first; `X ω t = Zlim (past ω t)`.

(i)   `X_step`: `X (t+1) = next (X t) (g (ω t)) (e (ω t))`: `X` is a solution of the share dynamics for all
      `t ∈ ℤ`, above the floor `ε/D`, summing to one (`X_simplex`). It depends only on the past.
(ii)  `forward_close`, `forward_tendsto`: every forward path started at time 0 from any shares above the floor
      tracks `X`: `|x_n h − X_n h| ≤ θ̄ⁿ (1/φ² − 1)` (stage 611 `forget`).
(iii) `unique`: any two-sided solution above the floor equals `X` (backward contraction, 612 `Z_close`).
(iv)  `law_shift`: if the law `μ` of `ω` is shift invariant (stationary; any dependence), the law of the whole
      process `(X t)_t` is shift invariant: `X` is a STATIONARY share process, and by (iii) the only one.

So for stationary dependent returns there is exactly one stationary share process among contributors, a function
of past states, and every start converges to it geometrically on every path. With 612 (i.i.d.) this closes the
stationary-law item. Not claimed: an explicit formula for the law.
Note: stage 622 (EnvStationary) already gives the a.s./in-law version via windows; this stage is the
pathwise, every-period-contribution special case.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators Topology
open Finset Filter MeasureTheory

namespace StationaryDependent
open ShareDynamics ShareForgetting StationaryShares

variable {H : Type*} [Fintype H] [Nonempty H] {A : Type*} [Nonempty A]
variable {g e : A → H → ℝ} {G ε D : ℝ}

/-- The states before time `t`, most recent first. -/
def past (ω : ℤ → A) (t : ℤ) : ℕ → A := fun i => ω (t - 1 - i)

/-- The two-sided time shift. -/
def T (ω : ℤ → A) : ℤ → A := fun i => ω (i + 1)

/-- The stationary share process. -/
def X (g e : A → H → ℝ) (x₀ : H → ℝ) (ω : ℤ → A) (t : ℤ) : H → ℝ := Zlim g e x₀ (past ω t)

omit [Nonempty A] in
lemma shift_past (ω : ℤ → A) (t : ℤ) : StationaryShares.shift (past ω t) = past ω (t - 1) := by
  funext i
  show ω (t - 1 - ((i + 1 : ℕ) : ℤ)) = ω (t - 1 - 1 - (i : ℤ))
  congr 1
  push_cast
  ring

omit [Nonempty A] in
lemma past_zero (ω : ℤ → A) (t : ℤ) : past ω t 0 = ω (t - 1) := by
  show ω (t - 1 - ((0 : ℕ) : ℤ)) = ω (t - 1)
  simp

omit [Nonempty A] in
lemma past_T (ω : ℤ → A) (t : ℤ) : past (T ω) t = past ω (t + 1) := by
  funext i
  show ω (t - 1 - (i : ℤ) + 1) = ω (t + 1 - 1 - (i : ℤ))
  congr 1
  ring

/-- `X` lies above the floor and sums to one. -/
theorem X_simplex (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h)
    (hx1 : ∑ k, x₀ k = 1) (ω : ℤ → A) (t : ℤ) :
    (∀ h, ε / D ≤ X g e x₀ ω t h) ∧ ∑ k, X g e x₀ ω t k = 1 :=
  Zlim_simplex hb hxφ hx1 (past ω t)

/-- (i) `X` solves the share dynamics. -/
theorem X_step (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h)
    (hx1 : ∑ k, x₀ k = 1) (ω : ℤ → A) (t : ℤ) :
    X g e x₀ ω (t + 1) = next (X g e x₀ ω t) (g (ω t)) (e (ω t)) := by
  unfold X
  rw [Zlim_fixed hb hxφ hx1 (past ω (t + 1)), shift_past, past_zero, add_sub_cancel_right]

/-- (ii) Every forward path from shares above the floor tracks `X` geometrically. -/
theorem forward_close (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h)
    (hx1 : ∑ k, x₀ k = 1) (ω : ℤ → A) {x : ℕ → H → ℝ} (hy0φ : ∀ h, ε / D ≤ x 0 h)
    (hy01 : ∑ k, x 0 k = 1) (hxs : ∀ n : ℕ, x (n + 1) = next (x n) (g (ω n)) (e (ω n))) (n : ℕ) (h : H) :
    |x n h - X g e x₀ ω n h| ≤ (G / (G + ε)) ^ n * (1 / (ε / D) ^ 2 - 1) := by
  have hφ : 0 < ε / D := div_pos hb.hε (D_pos hb)
  have hXs := X_simplex hb hxφ hx1 ω
  obtain ⟨hxp, hyp, hxs1, hys1, hR⟩ :=
    forget (x := x) (y := fun m : ℕ => X g e x₀ ω m) (g := fun m : ℕ => g (ω m))
      (e := fun m : ℕ => e (ω m)) (fun k => hφ.trans_le (hy0φ k))
      (fun k => hφ.trans_le ((hXs ((0 : ℕ) : ℤ)).1 k)) hy01 (hXs ((0 : ℕ) : ℤ)).2
      (fun _ _ => hb.hg _ _) (fun _ _ => hb.hgG _ _) hb.hε (fun _ _ => hb.he _ _) hxs
      (fun m => by
        show X g e x₀ ω ((m + 1 : ℕ) : ℤ) = _
        push_cast
        exact X_step hb hxφ hx1 ω m)
      (Rb_floor hφ hy0φ (hXs ((0 : ℕ) : ℤ)).1 hy01 (hXs ((0 : ℕ) : ℤ)).2) n
  have := close hxp hyp hxs1 hys1 hR h
  linarith

/-- (ii) Hence convergence to the stationary process on every path. -/
theorem forward_tendsto (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h)
    (hx1 : ∑ k, x₀ k = 1) (ω : ℤ → A) {x : ℕ → H → ℝ} (hy0φ : ∀ h, ε / D ≤ x 0 h)
    (hy01 : ∑ k, x 0 k = 1) (hxs : ∀ n : ℕ, x (n + 1) = next (x n) (g (ω n)) (e (ω n))) (h : H) :
    Tendsto (fun n : ℕ => x n h - X g e x₀ ω n h) atTop (𝓝 0) := by
  obtain ⟨hθ0, hθ1⟩ := theta_bounds hb
  have hg0 : Tendsto (fun n : ℕ => (G / (G + ε)) ^ n * (1 / (ε / D) ^ 2 - 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (1 / (ε / D) ^ 2 - 1)
    rwa [zero_mul] at this
  refine squeeze_zero_norm (fun n => ?_) hg0
  simpa [Real.norm_eq_abs] using forward_close hb hxφ hx1 ω hy0φ hy01 hxs n h

omit [Nonempty H] in
omit [Nonempty A] in
/-- Any two-sided solution is the backward composition of its own earlier values. -/
lemma Z_back (ω : ℤ → A) {Y : ℤ → H → ℝ} (hYs : ∀ t, Y (t + 1) = next (Y t) (g (ω t)) (e (ω t))) :
    ∀ (n : ℕ) (t : ℤ), Z g e n (past ω t) (Y (t - n)) = Y t := by
  intro n
  induction n with
  | zero =>
    intro t
    show Y (t - ((0 : ℕ) : ℤ)) = Y t
    simp
  | succ n ih =>
    intro t
    show next (Z g e n (StationaryShares.shift (past ω t)) (Y (t - ((n + 1 : ℕ) : ℤ))))
      (g (past ω t 0)) (e (past ω t 0)) = Y t
    rw [shift_past, show t - ((n + 1 : ℕ) : ℤ) = t - 1 - (n : ℤ) by push_cast; ring, ih, past_zero]
    conv_rhs => rw [← sub_add_cancel t 1, hYs]

/-- (iii) Uniqueness: any two-sided solution above the floor is `X`. -/
theorem unique (hb : Bounds g e G ε D) {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h)
    (hx1 : ∑ k, x₀ k = 1) (ω : ℤ → A) {Y : ℤ → H → ℝ} (hYφ : ∀ t h, ε / D ≤ Y t h)
    (hY1 : ∀ t, ∑ k, Y t k = 1) (hYs : ∀ t, Y (t + 1) = next (Y t) (g (ω t)) (e (ω t))) :
    Y = X g e x₀ ω := by
  obtain ⟨hθ0, hθ1⟩ := theta_bounds hb
  have hXs := X_simplex hb hxφ hx1 ω
  funext t h
  have hg0 : Tendsto (fun n : ℕ => (G / (G + ε)) ^ n * (1 / (ε / D) ^ 2 - 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (1 / (ε / D) ^ 2 - 1)
    rwa [zero_mul] at this
  have hle : ∀ n : ℕ, |Y t h - X g e x₀ ω t h| ≤ (G / (G + ε)) ^ n * (1 / (ε / D) ^ 2 - 1) := by
    intro n
    have hZ := Z_close hb (hYφ (t - n)) (hXs (t - n)).1 (hY1 (t - n)) (hXs (t - n)).2 n (past ω t) h
    rwa [Z_back ω hYs n t, Z_back ω (fun s => X_step hb hxφ hx1 ω s) n t] at hZ
  have h0 : |Y t h - X g e x₀ ω t h| ≤ 0 := ge_of_tendsto' hg0 hle
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

omit [Nonempty H] in
omit [Nonempty A] in
/-- (iv) Stationary dependent states give a stationary share process. -/
theorem law_shift [MeasurableSpace A] {μ : Measure (ℤ → A)} {x₀ : H → ℝ}
    (hT : Measurable (T : (ℤ → A) → (ℤ → A))) (hXm : Measurable fun ω => X g e x₀ ω)
    (hinv : μ.map T = μ) :
    μ.map (fun ω t => X g e x₀ ω (t + 1)) = μ.map (fun ω => X g e x₀ ω) := by
  have hc : (fun ω t => X g e x₀ ω (t + 1)) = (fun ω => X g e x₀ ω) ∘ T := by
    funext ω t
    show Zlim g e x₀ (past ω (t + 1)) = Zlim g e x₀ (past (T ω) t)
    rw [past_T]
  rw [hc, ← Measure.map_map hXm hT, hinv]

end StationaryDependent

end

#print axioms StationaryDependent.X_step
#print axioms StationaryDependent.forward_tendsto
#print axioms StationaryDependent.unique
#print axioms StationaryDependent.law_shift
