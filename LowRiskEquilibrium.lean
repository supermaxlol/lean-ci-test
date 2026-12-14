import MixedEquilibrium

/-! Stage 579: equilibrium for CRRA households with any risk aversion `γ_i > 0`
(Gap C at `γ < 1`; with stages 576–577 every `γ_i > 0` is covered, mixed freely).

For `γ < 1` put `p = 1 − γ ∈ (0,1)`, so `u c = c^p / p`. This `u` is bounded below, so stage 574's
level floor gives nothing. The fix is a floor from the first-order condition.

(1) `lowU p δ E`: `u` on `[δ, E]`, a log tail below `δ` (`→ −∞`, so stage 574's level floor
    applies), and the stage-574 cap above `E`. It is `C¹`, strictly concave, bounded above, and
    `ũ'(z)·z ≤ E^p` for every `z > 0`.
(2) `foc`: at an optimum, stepping a fraction `t` toward the endowment plan cannot help. Concavity
    (the tangent at the new point) gives `∑ π ũ'(z)(c − e) ≥ 0` with `z = (1−t)c + t e`.
(3) `floor_bound`: hence `(1−t) π_n ũ'(z_n) e_n ≤ E^p ∑ π`.
(4) `low_opt`: take `t = δ/E`. If `c_n ≤ 2δ` then `z_n ≤ 3δ`, so `ũ'(z_n) ≥ (3δ)^{p−1}`, which is
    huge for small `δ` (`pick`): contradiction. So every equilibrium plan lies in `(2δ, E)`,
    where `ũ = u`, and the lift (stage 577's argument on `[δ, E]`, `lift2`) gives optimality for
    `u` itself.
(5) `crra_equilibrium_exists`: households with arbitrary `γ_i > 0`.

Status: PROVED (Lean-clean 2026-11-29, axioms propext/Classical.choice/Quot.sound). With stages 576–577 every `γ_i > 0` is covered. -/

noncomputable section

open Finset Filter Topology
open UtilFloor UtilTree MixedEquilibrium

namespace LowRiskEquilibrium

/-! ## (1) The modified utility -/
section Pieces

variable {p δ E c : ℝ}

/-- `u c = c^p/p` on `[δ, E]`; `u δ + δ^p log(c/δ)` below; `u E + E^p (1 − E/c)` above. -/
def wu (p δ E c : ℝ) : ℝ :=
  if c ≤ δ then δ ^ p / p + δ ^ p * (Real.log c - Real.log δ)
  else if c ≤ E then c ^ p / p
  else E ^ p / p + E ^ p - E ^ (p + 1) * c⁻¹

/-- Its derivative. -/
def wd (p δ E c : ℝ) : ℝ :=
  if c ≤ δ then δ ^ p * c⁻¹ else if c ≤ E then c ^ (p - 1) else E ^ (p + 1) * (c ^ 2)⁻¹

theorem wu_mid (h1 : δ ≤ c) (h2 : c ≤ E) : wu p δ E c = c ^ p / p := by
  unfold wu
  split_ifs with h3
  · have : c = δ := le_antisymm h3 h1
    subst this
    simp
  · rfl

theorem wu_hi (hE : 0 < E) (hδE : δ < E) (h : E ≤ c) :
    wu p δ E c = E ^ p / p + E ^ p - E ^ (p + 1) * c⁻¹ := by
  unfold wu
  rw [ite_eq_right (not_le.2 (hδE.trans_le h))]
  split_ifs with h3
  · have : c = E := le_antisymm h3 h
    subst this
    rw [Real.rpow_add_one hE.ne', mul_assoc, mul_inv_cancel₀ hE.ne', mul_one]
    ring
  · rfl

theorem wd_lo (h : c ≤ δ) : wd p δ E c = δ ^ p * c⁻¹ := by
  unfold wd; rw [ite_eq_left h]

theorem wd_mid (h1 : δ < c) (h2 : c ≤ E) : wd p δ E c = c ^ (p - 1) := by
  unfold wd; rw [ite_eq_right (not_le.2 h1), ite_eq_left h2]

theorem wd_hi (h1 : δ < c) (h2 : E < c) : wd p δ E c = E ^ (p + 1) * (c ^ 2)⁻¹ := by
  unfold wd; rw [ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2)]

theorem pw {x : ℝ} (hx : 0 < x) : x ^ (p + 1) * (x ^ 2)⁻¹ = x ^ (p - 1) := by
  calc x ^ (p + 1) * (x ^ 2)⁻¹ = x ^ p * (x * x⁻¹) * x⁻¹ := by
        rw [Real.rpow_add_one hx.ne', pow_two, mul_inv]; ring
    _ = x ^ (p - 1) := by
        rw [mul_inv_cancel₀ hx.ne', mul_one, Real.rpow_sub_one hx.ne', div_eq_mul_inv]

theorem dA (_hδ : 0 < δ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => δ ^ p / p + δ ^ p * (Real.log y - Real.log δ)) (δ ^ p * x⁻¹) x :=
  (((Real.hasDerivAt_log hx.ne').sub_const (Real.log δ)).const_mul (δ ^ p)).const_add (δ ^ p / p)

theorem dF (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y ^ p / p) (x ^ (p - 1)) x := by
  have h := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).div_const p
  exact h.congr_deriv (mul_div_cancel_left₀ _ hp.ne')

theorem dB (_hE : 0 < E) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => E ^ p / p + E ^ p - E ^ (p + 1) * y⁻¹) (E ^ (p + 1) * (x ^ 2)⁻¹) x := by
  have h := ((hasDerivAt_inv hx.ne').const_mul (E ^ (p + 1))).const_sub (E ^ p / p + E ^ p)
  exact h.congr_deriv (by ring)

/-- Gluing two one-sided pieces with the same derivative. -/
theorem glue {F G H : ℝ → ℝ} {a D : ℝ} (hG : HasDerivAt G D a) (hH : HasDerivAt H D a)
    (h1 : ∀ᶠ x in 𝓝[≤] a, F x = G x) (h2 : ∀ᶠ x in 𝓝[≥] a, F x = H x)
    (ha1 : F a = G a) (ha2 : F a = H a) : HasDerivAt F D a := by
  have k1 : HasDerivWithinAt F D (Set.Iic a) a :=
    hG.hasDerivWithinAt.congr_of_eventuallyEq h1 ha1
  have k2 : HasDerivWithinAt F D (Set.Ici a) a :=
    hH.hasDerivWithinAt.congr_of_eventuallyEq h2 ha2
  have k := k1.union k2
  rw [Set.Iic_union_Ici] at k
  exact k.hasDerivAt Filter.univ_mem

theorem wu_deriv (hp : 0 < p) (hδ : 0 < δ) (hδE : δ < E) (hc : 0 < c) :
    HasDerivAt (wu p δ E) (wd p δ E c) c := by
  have hE : 0 < E := hδ.trans hδE
  rcases lt_trichotomy c δ with h | h | h
  · rw [wd_lo h.le]
    refine (dA hδ hc).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    unfold wu; rw [ite_eq_left (le_of_lt hx)]
  · rw [h, wd_lo le_rfl]
    refine glue (G := fun y => δ ^ p / p + δ ^ p * (Real.log y - Real.log δ))
      (H := fun y : ℝ => y ^ p / p) (dA hδ hδ) ?_ ?_ ?_ ?_ ?_
    · exact (dF hp hδ).congr_deriv (by rw [Real.rpow_sub_one hδ.ne', div_eq_mul_inv])
    · filter_upwards [self_mem_nhdsWithin] with x hx
      unfold wu; rw [ite_eq_left (Set.mem_Iic.1 hx)]
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδE)] with x hx1 hx2
      exact wu_mid (Set.mem_Ici.1 hx1) (le_of_lt hx2)
    · unfold wu; rw [ite_eq_left le_rfl]
    · exact wu_mid le_rfl hδE.le
  · rcases lt_trichotomy c E with h' | h' | h'
    · rw [wd_mid h h'.le]
      refine (dF hp hc).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h, Iio_mem_nhds h'] with x hx1 hx2
      exact wu_mid (le_of_lt hx1) (le_of_lt hx2)
    · rw [h', wd_mid hδE le_rfl]
      refine glue (G := fun y : ℝ => y ^ p / p)
        (H := fun y => E ^ p / p + E ^ p - E ^ (p + 1) * y⁻¹) (dF hp hE) ?_ ?_ ?_ ?_ ?_
      · exact (dB hE hE).congr_deriv (pw hE)
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hδE)] with x hx1 hx2
        exact wu_mid (le_of_lt hx2) (Set.mem_Iic.1 hx1)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact wu_hi hE hδE (Set.mem_Ici.1 hx)
      · exact wu_mid hδE.le le_rfl
      · exact wu_hi hE hδE le_rfl
    · rw [wd_hi h h']
      refine (dB hE hc).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h'] with x hx
      exact wu_hi hE hδE (le_of_lt hx)

theorem wd_pos (hδ : 0 < δ) (hδE : δ < E) (hc : 0 < c) : 0 < wd p δ E c := by
  unfold wd
  split_ifs
  · exact mul_pos (Real.rpow_pos_of_pos hδ p) (inv_pos.2 hc)
  · exact Real.rpow_pos_of_pos hc _
  · exact mul_pos (Real.rpow_pos_of_pos (hδ.trans hδE) _) (inv_pos.2 (pow_pos hc 2))

theorem wd_ge (hp : 0 < p) (hc : 0 < c) (hcE : c ≤ E) : c ^ (p - 1) ≤ wd p δ E c := by
  unfold wd
  split_ifs with h1
  · rw [Real.rpow_sub_one hc.ne', div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hc.le h1 hp.le) (inv_nonneg.2 hc.le)
  · exact le_rfl

theorem wd_le (hp : 0 < p) (hE : 0 < E) (hc : 0 < c) (h : δ < c) : wd p δ E c ≤ c ^ (p - 1) := by
  unfold wd
  rw [ite_eq_right (not_le.2 h)]
  split_ifs with h2
  · exact le_rfl
  · push Not at h2
    have h3 : E ^ (p + 1) ≤ c ^ (p + 1) := Real.rpow_le_rpow hE.le h2.le (by linarith)
    calc E ^ (p + 1) * (c ^ 2)⁻¹ ≤ c ^ (p + 1) * (c ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 (sq_nonneg c))
      _ = c ^ (p - 1) := pw hc

theorem wd_strict (hp : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) (hδE : δ < E) (x y : ℝ)
    (hx : 0 < x) (hxy : x < y) : wd p δ E y < wd p δ E x := by
  have hE : 0 < E := hδ.trans hδE
  have hy : 0 < y := hx.trans hxy
  by_cases hyL : y ≤ δ
  · rw [wd_lo hyL, wd_lo (hxy.le.trans hyL)]
    exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ hy hx).2 hxy) (Real.rpow_pos_of_pos hδ p)
  by_cases hxU : E < x
  · rw [wd_hi (hδE.trans hxU) hxU, wd_hi (hδE.trans (hxU.trans hxy)) (hxU.trans hxy)]
    have h2 : x ^ 2 < y ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left ((inv_lt_inv₀ (pow_pos hy 2) (pow_pos hx 2)).2 h2)
      (Real.rpow_pos_of_pos hE _)
  push Not at hyL hxU
  calc wd p δ E y ≤ y ^ (p - 1) := wd_le hp hE hy hyL
    _ < x ^ (p - 1) := Real.rpow_lt_rpow_of_neg hx hxy (by linarith)
    _ ≤ wd p δ E x := wd_ge hp hx hxU

/-- The key bound of the FOC floor: `ũ'(z) · z ≤ E^p`. -/
theorem wd_mul_le (hp : 0 < p) (hδ : 0 < δ) (hδE : δ < E) {z : ℝ} (hz : 0 < z) :
    wd p δ E z * z ≤ E ^ p := by
  have hE : 0 < E := hδ.trans hδE
  unfold wd
  split_ifs with h1 h2
  · rw [mul_assoc, inv_mul_cancel₀ hz.ne', mul_one]
    exact Real.rpow_le_rpow hδ.le hδE.le hp.le
  · rw [Real.rpow_sub_one hz.ne', div_mul_cancel₀ _ hz.ne']
    exact Real.rpow_le_rpow hz.le h2 hp.le
  · push Not at h2
    have h3 : E ^ (p + 1) * (z ^ 2)⁻¹ * z = E ^ p * (E * z⁻¹) := by
      calc E ^ (p + 1) * (z ^ 2)⁻¹ * z = E ^ p * E * z⁻¹ * (z * z⁻¹) := by
            rw [Real.rpow_add_one hE.ne', pow_two, mul_inv]; ring
        _ = E ^ p * (E * z⁻¹) := by rw [mul_inv_cancel₀ hz.ne', mul_one]; ring
    rw [h3]
    have h4 : E * z⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hz]; exact h2.le
    exact mul_le_of_le_one_right (Real.rpow_nonneg hE.le _) h4

theorem wu_le (hp : 0 < p) (hδ : 0 < δ) (hδE : δ < E) (hc : 0 < c) :
    wu p δ E c ≤ E ^ p / p + E ^ p := by
  have hE : 0 < E := hδ.trans hδE
  have hEp : 0 ≤ E ^ p := Real.rpow_nonneg hE.le _
  have hdiv : ∀ a b : ℝ, a ≤ b → a / p ≤ b / p := fun a b h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.2 hp.le)
  unfold wu
  split_ifs with h1 h2
  · have h3 : Real.log c - Real.log δ ≤ 0 := by linarith [Real.log_le_log hc h1]
    have h4 : δ ^ p * (Real.log c - Real.log δ) ≤ 0 := by
      nlinarith [Real.rpow_nonneg hδ.le p]
    have h5 := hdiv _ _ (Real.rpow_le_rpow hδ.le hδE.le hp.le)
    linarith
  · have h5 := hdiv _ _ (Real.rpow_le_rpow hc.le h2 hp.le)
    linarith
  · have : 0 ≤ E ^ (p + 1) * c⁻¹ := mul_nonneg (Real.rpow_nonneg hE.le _) (inv_nonneg.2 hc.le)
    linarith

theorem wu_low (hδ : 0 < δ) (L : ℝ) (hc : 0 < c) (hL : L ≤ wu p δ E c) :
    min δ (δ * Real.exp ((L - δ ^ p / p) / δ ^ p)) ≤ c := by
  unfold wu at hL
  split_ifs at hL with h1 h2
  · have hδp : 0 < δ ^ p := Real.rpow_pos_of_pos hδ p
    have h3 : (L - δ ^ p / p) / δ ^ p ≤ Real.log c - Real.log δ := by
      rw [div_le_iff₀ hδp]; linarith
    refine (min_le_right _ _).trans ?_
    calc δ * Real.exp ((L - δ ^ p / p) / δ ^ p) ≤ δ * Real.exp (Real.log c - Real.log δ) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) hδ.le
      _ = c := by
          rw [Real.exp_sub, Real.exp_log hc, Real.exp_log hδ]
          field_simp
  · exact (min_le_left _ _).trans (le_of_lt (not_le.1 h1))
  · exact (min_le_left _ _).trans (le_of_lt (not_le.1 h1))

end Pieces

/-- The modified `γ < 1` utility as a `Util`. -/
def lowU (p δ E : ℝ) (hp : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) (hδE : δ < E) : Util where
  u := wu p δ E
  d := wd p δ E
  deriv := fun _ hc => wu_deriv hp hδ hδE hc
  d_pos := fun _ hc => wd_pos hδ hδE hc
  d_strict := wd_strict hp hp1 hδ hδE
  Λ := E ^ p / p + E ^ p
  le_Λ := fun _ hc => wu_le hp hδ hδE hc
  lowb := fun L => min δ (δ * Real.exp ((L - δ ^ p / p) / δ ^ p))
  lowb_pos := fun _ => lt_min hδ (mul_pos hδ (Real.exp_pos _))
  low := fun L _ hc hL => wu_low hδ L hc hL

/-- `c^p / p` is concave for `0 < p < 1`. -/
theorem fconc {p : ℝ} (hp : 0 < p) (hp1 : p < 1) : Conc fun c : ℝ => c ^ p / p := by
  intro x y t hx hy ht0 ht1
  have h := (Real.strictConcaveOn_rpow hp hp1).concaveOn.2 (Set.mem_Ici.2 hx.le)
    (Set.mem_Ici.2 hy.le) (sub_nonneg.2 ht1) ht0 (by ring)
  simp only [smul_eq_mul] at h
  calc (1 - t) * (x ^ p / p) + t * (y ^ p / p) = ((1 - t) * x ^ p + t * y ^ p) * p⁻¹ := by ring
    _ ≤ ((1 - t) * x + t * y) ^ p * p⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.2 hp.le)
    _ = ((1 - t) * x + t * y) ^ p / p := by ring

/-- Choosing `δ`: small enough that `(3δ)^{p−1}` beats finitely many given numbers. -/
theorem pick {Nd : Type*} [Fintype Nd] (p E : ℝ) (hp1 : p < 1) (hE : 0 < E) (Kn : Nd → ℝ) :
    ∃ δ > 0, 3 * δ ≤ E ∧ ∀ n, Kn n < (3 * δ) ^ (p - 1) := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 1 + ∑ n, |Kn n| := ⟨_, rfl⟩
  have hS : 0 ≤ ∑ n, |Kn n| := Finset.sum_nonneg fun n _ => abs_nonneg (Kn n)
  have hK : 0 < K := by linarith
  have hq : p - 1 < 0 := by linarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = K ^ (1 / (p - 1)) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; exact Real.rpow_pos_of_pos hK _
  have hm : 0 < min (E / 3) (r / 6) := lt_min (by linarith) (by linarith)
  refine ⟨min (E / 3) (r / 6), hm, ?_, fun n => ?_⟩
  · have := min_le_left (E / 3) (r / 6); linarith
  · have h1 : 3 * min (E / 3) (r / 6) < r := by have := min_le_right (E / 3) (r / 6); linarith
    have h2 := Real.rpow_lt_rpow_of_neg (by linarith) h1 hq
    have h3 : r ^ (p - 1) = K := by
      rw [hrdef, ← Real.rpow_mul hK.le, one_div, inv_mul_cancel₀ hq.ne, Real.rpow_one]
    have h4 : |Kn n| ≤ ∑ n, |Kn n| :=
      Finset.single_le_sum (f := fun n => |Kn n|) (fun n _ => abs_nonneg _) (Finset.mem_univ n)
    have h5 := le_abs_self (Kn n)
    rw [h3] at h2
    linarith

variable {Nd J I : Type*} [Fintype Nd] [Fintype J] [Fintype I] [DecidableEq Nd] [DecidableEq J]

/-! ## (2)–(3) The first-order floor -/

omit [DecidableEq Nd] [DecidableEq J] in
/-- **FOC along the step to the endowment.** -/
theorem foc (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ) (tr : Nd → J → Bool)
    (V : Util) (π e : Nd → ℝ) (hπ : ∀ n, 0 < π n) (he : ∀ n, 0 < e n) (θ : Nd → J → ℝ)
    (hmask : ∀ n j, tr n j = false → θ n j = 0) (hpos : ∀ n, 0 < cons par d q e θ n)
    (hopt : ∀ θ' : Nd → J → ℝ, (∀ n j, tr n j = false → θ' n j = 0) →
      (∀ n, 0 < cons par d q e θ' n) → U V π (cons par d q e θ') ≤ U V π (cons par d q e θ))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ ∑ n, π n * V.d ((1 - t) * cons par d q e θ n + t * e n) * (cons par d q e θ n - e n) := by
  let θt : Nd → J → ℝ := fun n j => (1 - t) * θ n j + 0 * θ n j
  have hct : ∀ n, cons par d q e θt n = (1 - t) * cons par d q e θ n + t * e n := fun n => by
    simp only [θt]
    rw [cons_comb]; ring
  have hpt : ∀ n, 0 < (1 - t) * cons par d q e θ n + t * e n := fun n =>
    add_pos (mul_pos (sub_pos.2 ht1) (hpos n)) (mul_pos ht0 (he n))
  have hmt : ∀ n j, tr n j = false → θt n j = 0 := fun n j h => by
    simp only [θt, hmask n j h, mul_zero, add_zero]
  have hle := hopt θt hmt fun n => by rw [hct]; exact hpt n
  rw [show cons par d q e θt = fun n => (1 - t) * cons par d q e θ n + t * e n from
    funext hct] at hle
  have hsum : U V π (cons par d q e θ) -
      U V π (fun n => (1 - t) * cons par d q e θ n + t * e n) ≤
      t * ∑ n, π n * V.d ((1 - t) * cons par d q e θ n + t * e n) *
        (cons par d q e θ n - e n) := by
    simp only [U]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    have h1 := mul_le_mul_of_nonneg_left (tan V (hpt n) (hpos n)) (hπ n).le
    have hcz : cons par d q e θ n - ((1 - t) * cons par d q e θ n + t * e n) =
        t * (cons par d q e θ n - e n) := by ring
    rw [hcz] at h1
    linarith
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_pos_of_neg ht0 hneg
  linarith

omit [DecidableEq Nd] in
/-- **The floor bound.** If `ũ'(z)·z ≤ B`, then `(1 − t) π_n ũ'(z_n) e_n ≤ B ∑ π`. -/
theorem floor_bound (V : Util) (B : ℝ) (hB : ∀ z, 0 < z → V.d z * z ≤ B) (π e c : Nd → ℝ)
    (hπ : ∀ n, 0 < π n) (he : ∀ n, 0 < e n) (hc : ∀ n, 0 < c n) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 1) (hfoc : 0 ≤ ∑ n, π n * V.d ((1 - t) * c n + t * e n) * (c n - e n)) (n0 : Nd) :
    (1 - t) * (π n0 * V.d ((1 - t) * c n0 + t * e n0) * e n0) ≤ B * ∑ n, π n := by
  have hz : ∀ m, 0 < (1 - t) * c m + t * e m := fun m =>
    add_pos (mul_pos (sub_pos.2 ht1) (hc m)) (mul_pos ht0 (he m))
  have hd : ∀ m, 0 < V.d ((1 - t) * c m + t * e m) := fun m => V.d_pos _ (hz m)
  have h1 : ∑ m, π m * V.d ((1 - t) * c m + t * e m) * e m ≤
      ∑ m, π m * V.d ((1 - t) * c m + t * e m) * c m := by
    have := hfoc
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    linarith
  have h2 : π n0 * V.d ((1 - t) * c n0 + t * e n0) * e n0 ≤
      ∑ m, π m * V.d ((1 - t) * c m + t * e m) * e m :=
    Finset.single_le_sum (f := fun m => π m * V.d ((1 - t) * c m + t * e m) * e m)
      (fun m _ => (mul_pos (mul_pos (hπ m) (hd m)) (he m)).le) (Finset.mem_univ n0)
  have h3 : (1 - t) * ∑ m, π m * V.d ((1 - t) * c m + t * e m) * c m ≤ B * ∑ n, π n := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m _
    have hzm : (1 - t) * c m ≤ (1 - t) * c m + t * e m := by
      have := mul_pos ht0 (he m); linarith
    have hBm := hB _ (hz m)
    have hpd : 0 ≤ π m * V.d ((1 - t) * c m + t * e m) := (mul_pos (hπ m) (hd m)).le
    calc (1 - t) * (π m * V.d ((1 - t) * c m + t * e m) * c m)
        = π m * V.d ((1 - t) * c m + t * e m) * ((1 - t) * c m) := by ring
      _ ≤ π m * V.d ((1 - t) * c m + t * e m) * ((1 - t) * c m + t * e m) :=
          mul_le_mul_of_nonneg_left hzm hpd
      _ = π m * (V.d ((1 - t) * c m + t * e m) * ((1 - t) * c m + t * e m)) := by ring
      _ ≤ π m * B := mul_le_mul_of_nonneg_left hBm (hπ m).le
      _ = B * π m := by ring
  have h1t : 0 ≤ 1 - t := by linarith
  have k1 := mul_le_mul_of_nonneg_left h2 h1t
  have k2 := mul_le_mul_of_nonneg_left h1 h1t
  linarith

/-! ## (4) The lift on `[a, E]` and one household with `γ < 1` -/

omit [DecidableEq Nd] in
theorem U_eq_W2 (V : Util) (w : ℝ → ℝ) {a E : ℝ} (hVw : ∀ c, a ≤ c → c ≤ E → V.u c = w c)
    (π c : Nd → ℝ) (h1 : ∀ n, a ≤ c n) (h2 : ∀ n, c n ≤ E) : U V π c = W w π c := by
  unfold U W
  exact Finset.sum_congr rfl fun n _ => by rw [hVw _ (h1 n) (h2 n)]

omit [DecidableEq J] in
omit [DecidableEq Nd] in
/-- Stage 577's lift when the objectives agree only on `[a, E]` and the plan lies in `(a, E)`. -/
theorem lift2 (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ) (tr : Nd → J → Bool)
    (V : Util) (w : ℝ → ℝ) (hw : Conc w) {a E : ℝ} (hVw : ∀ c, a ≤ c → c ≤ E → V.u c = w c)
    (π e : Nd → ℝ) (hπ : ∀ n, 0 < π n) (θ : Nd → J → ℝ)
    (hmask : ∀ n j, tr n j = false → θ n j = 0) (hpos : ∀ n, 0 < cons par d q e θ n)
    (hgt : ∀ n, a < cons par d q e θ n) (hlt : ∀ n, cons par d q e θ n < E)
    (hopt : ∀ θ' : Nd → J → ℝ, (∀ n j, tr n j = false → θ' n j = 0) →
      (∀ n, 0 < cons par d q e θ' n) → U V π (cons par d q e θ') ≤ U V π (cons par d q e θ))
    (θ' : Nd → J → ℝ) (hm' : ∀ n j, tr n j = false → θ' n j = 0)
    (hp' : ∀ n, 0 < cons par d q e θ' n) :
    W w π (cons par d q e θ') ≤ W w π (cons par d q e θ) := by
  by_contra hcon
  push Not at hcon
  set c := cons par d q e θ with hcdef
  set c' := cons par d q e θ' with hc'def
  let θt : ℝ → Nd → J → ℝ := fun t n j => (1 - t) * θ n j + t * θ' n j
  have hct : ∀ t n, cons par d q e (θt t) n = (1 - t) * c n + t * c' n := fun t n => by
    simp only [θt, hcdef, hc'def]
    rw [cons_comb]; ring
  have hcont : ∀ n, Tendsto (fun t : ℝ => (1 - t) * c n + t * c' n) (𝓝[>] 0) (𝓝 (c n)) :=
    fun n => by
      have : Continuous fun t : ℝ => (1 - t) * c n + t * c' n := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n, (1 - t) * c n + t * c' n < E := by
    rw [Filter.eventually_all]
    exact fun n => (hcont n).eventually (gt_mem_nhds (hlt n))
  have hnear2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n, a < (1 - t) * c n + t * c' n := by
    rw [Filter.eventually_all]
    exact fun n => (hcont n).eventually (lt_mem_nhds (hgt n))
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  have hposT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htE, hta, ht1, ht0⟩ := (hnear.and (hnear2.and (hsmall.and hposT))).exists
  have hpt : ∀ n, 0 < (1 - t) * c n + t * c' n := fun n => by
    nlinarith [mul_pos (sub_pos.2 ht1) (hpos n), mul_pos ht0 (hp' n)]
  have hmt : ∀ n j, tr n j = false → θt t n j = 0 := fun n j h => by
    simp only [θt, hmask n j h, hm' n j h, mul_zero, add_zero]
  have hle := hopt (θt t) hmt fun n => by rw [hct]; exact hpt n
  have hfun : cons par d q e (θt t) = fun n => (1 - t) * c n + t * c' n := funext (hct t)
  rw [hfun, U_eq_W2 V w hVw π _ (fun n => (hta n).le) fun n => (htE n).le,
    U_eq_W2 V w hVw π c (fun n => (hgt n).le) fun n => (hlt n).le] at hle
  have hcomb := W_comb hw π c c' hπ hpos hp' ht0.le ht1.le
  have : (1 - t) * W w π c + t * W w π c' > W w π c := by
    nlinarith [mul_lt_mul_of_pos_left hcon ht0]
  linarith

omit [DecidableEq J] [DecidableEq Nd] in
/-- **One household with `γ < 1`.** If its plan is optimal for `lowU p δ E`, stays below `E`, and
`δ` is small (`3δ ≤ E`, `(3δ)^{p−1}` above the explicit constants), then the plan stays above `2δ`
and is optimal for `u c = c^p / p` itself. -/
theorem low_opt (par : Nd → Option Nd) (d : J → Nd → ℝ) (q : Nd → J → ℝ) (tr : Nd → J → Bool)
    {p δ E : ℝ} (hp : 0 < p) (hp1 : p < 1) (hδ : 0 < δ) (hδE : δ < E) (hE : 0 < E)
    (π e : Nd → ℝ) (hπ : ∀ n, 0 < π n) (he : ∀ n, 0 < e n) (heE : ∀ n, e n ≤ E)
    (hδ3 : 3 * δ ≤ E)
    (hK : ∀ n, 2 * E ^ p * (∑ m, π m) / (π n * e n) < (3 * δ) ^ (p - 1))
    (θ : Nd → J → ℝ) (hmask : ∀ n j, tr n j = false → θ n j = 0)
    (hpos : ∀ n, 0 < cons par d q e θ n) (hlt : ∀ n, cons par d q e θ n < E)
    (hopt : ∀ θ' : Nd → J → ℝ, (∀ n j, tr n j = false → θ' n j = 0) →
      (∀ n, 0 < cons par d q e θ' n) →
      U (lowU p δ E hp hp1 hδ hδE) π (cons par d q e θ') ≤
        U (lowU p δ E hp hp1 hδ hδE) π (cons par d q e θ))
    (θ' : Nd → J → ℝ) (hm' : ∀ n j, tr n j = false → θ' n j = 0)
    (hp' : ∀ n, 0 < cons par d q e θ' n) :
    W (fun c => c ^ p / p) π (cons par d q e θ') ≤ W (fun c => c ^ p / p) π (cons par d q e θ) := by
  have hdd : ∀ z, (lowU p δ E hp hp1 hδ hδE).d z = wd p δ E z := fun _ => rfl
  have hfloor : ∀ n, 2 * δ < cons par d q e θ n := by
    intro n
    by_contra hn
    push Not at hn
    have ht0 : 0 < δ / E := div_pos hδ hE
    have ht1 : δ / E < 1 := (div_lt_one hE).2 hδE
    have ht3 : δ / E ≤ 1 / 3 := by rw [div_le_iff₀ hE]; linarith
    have hfoc := foc par d q tr (lowU p δ E hp hp1 hδ hδE) π e hπ he θ hmask hpos hopt ht0 ht1
    have hb := floor_bound (lowU p δ E hp hp1 hδ hδE) (E ^ p)
      (fun z hz => by rw [hdd]; exact wd_mul_le hp hδ hδE hz) π e (cons par d q e θ) hπ he
      hpos ht0 ht1 hfoc n
    rw [hdd] at hb
    have hz0 : 0 < (1 - δ / E) * cons par d q e θ n + δ / E * e n :=
      add_pos (mul_pos (sub_pos.2 ht1) (hpos n)) (mul_pos ht0 (he n))
    have hte : δ / E * e n ≤ δ := by
      calc δ / E * e n = δ * (e n / E) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hE).2 (heE n)) hδ.le
        _ = δ := mul_one δ
    have hz3 : (1 - δ / E) * cons par d q e θ n + δ / E * e n ≤ 3 * δ := by
      have := mul_pos ht0 (hpos n)
      nlinarith
    have hd3 : wd p δ E (3 * δ) = (3 * δ) ^ (p - 1) := wd_mid (by linarith) hδ3
    have hdz : (3 * δ) ^ (p - 1) ≤ wd p δ E ((1 - δ / E) * cons par d q e θ n + δ / E * e n) := by
      have := (lowU p δ E hp hp1 hδ hδE).d_anti hz0 hz3
      rw [hdd, hdd, hd3] at this
      exact this
    set X := π n * wd p δ E ((1 - δ / E) * cons par d q e θ n + δ / E * e n) * e n with hX
    have hS : 0 < ∑ m, π m := Finset.sum_pos (fun m _ => hπ m) ⟨n, Finset.mem_univ n⟩
    have hEpS : 0 < E ^ p * ∑ m, π m := mul_pos (Real.rpow_pos_of_pos hE p) hS
    have hpe : 0 < π n * e n := mul_pos (hπ n) (he n)
    have hKn : 2 * E ^ p * (∑ m, π m) / (π n * e n) * (π n * e n) = 2 * (E ^ p * ∑ m, π m) := by
      rw [div_mul_cancel₀ _ hpe.ne']; ring
    have hlt2 : 2 * E ^ p * (∑ m, π m) / (π n * e n) <
        wd p δ E ((1 - δ / E) * cons par d q e θ n + δ / E * e n) := (hK n).trans_le hdz
    have hXbig : 2 * (E ^ p * ∑ m, π m) < X := by
      have := mul_lt_mul_of_pos_right hlt2 hpe
      rw [hKn] at this
      rw [hX]
      linarith
    have hX0 : 0 < X := by linarith
    have hk := mul_le_mul_of_nonneg_right (show 2 / 3 ≤ 1 - δ / E by linarith) hX0.le
    linarith
  exact lift2 par d q tr (lowU p δ E hp hp1 hδ hδE) (fun c => c ^ p / p) (fconc hp hp1)
    (a := δ) (E := E) (fun c h1 h2 => wu_mid h1 h2) π e hπ θ hmask hpos
    (fun n => by linarith [hfloor n]) hlt hopt θ' hm' hp'

/-! ## (5) Any risk aversion `γ_i > 0` -/

/-- CRRA period utility for any `γ > 0`: `c^{1−γ}/(1−γ)` below 1, stage 577's `mu` from 1 up. -/
def cr (γ c : ℝ) : ℝ := if γ < 1 then c ^ (1 - γ) / (1 - γ) else mu γ c

/-- Household `i`'s `Util`. -/
def Vg (g : I → ℝ) (hg : ∀ i, 0 < g i) (δ : I → ℝ) (hδ : ∀ i, 0 < δ i) (E : ℝ) (hE : 0 < E)
    (hδE : ∀ i, δ i < E) (i : I) : Util :=
  if h : g i < 1 then lowU (1 - g i) (δ i) E (by linarith) (by linarith [hg i]) (hδ i) (hδE i)
  else if h' : g i = 1 then logCap E hE
  else crra (g i) (lt_of_le_of_ne (not_lt.1 h) (Ne.symm h'))

omit [Fintype I] in
theorem Vg_low (g : I → ℝ) (hg : ∀ i, 0 < g i) (δ : I → ℝ) (hδ : ∀ i, 0 < δ i) (E : ℝ)
    (hE : 0 < E) (hδE : ∀ i, δ i < E) (i : I) (h : g i < 1) :
    Vg g hg δ hδ E hE hδE i =
      lowU (1 - g i) (δ i) E (by linarith) (by linarith [hg i]) (hδ i) (hδE i) := by
  unfold Vg; rw [dite_eq_left h]

omit [Fintype I] in
theorem Vg_u_hi (g : I → ℝ) (hg : ∀ i, 0 < g i) (δ : I → ℝ) (hδ : ∀ i, 0 < δ i) {E : ℝ}
    (hE : 0 < E) (hδE : ∀ i, δ i < E) (i : I) (h : ¬ g i < 1) :
    ∀ c, 0 < c → c ≤ E → (Vg g hg δ hδ E hE hδE i).u c = mu (g i) c := by
  intro c _ hc
  unfold Vg mu
  rw [dite_eq_right h]
  split_ifs with h'
  · exact logCap_u_eq hE hc
  · rfl

/-- **Equilibrium with CRRA households of any risk aversion `γ_i > 0`.** Positive traded prices,
masked portfolios with positive consumption, each household's plan optimal for its own CRRA
utility (`c^{1−γ}/(1−γ)` for `γ < 1`, `log` for `γ = 1`, `−c^{1−γ}/(γ−1)` for `γ > 1`) among all
masked plans with positive consumption, every asset market clearing, and aggregate consumption
equal to aggregate endowment. -/
theorem crra_equilibrium_exists [Nonempty I] (par : Nd → Option Nd) (rank : Nd → ℕ)
    (hrank : ∀ n m, par n = some m → rank m < rank n) (R : ℕ) (hR : ∀ n, rank n < R)
    (d : J → Nd → ℝ) (hd : ∀ k n, 0 ≤ d k n) (tr : Nd → J → Bool) (M : ℝ) (hM : 0 ≤ M)
    (hinvM : ∀ m (v : J → ℝ) (b : ℝ), 0 ≤ b → (∀ j, tr m j = false → v j = 0) →
      (∀ n, par n = some m → |∑ j, v j * d j n| ≤ b) → ∀ j, |v j| ≤ M * b)
    (g : I → ℝ) (hg : ∀ i, 0 < g i)
    (π e : I → Nd → ℝ) (hπ : ∀ i n, 0 < π i n) (he : ∀ i n, 0 < e i n) :
    ∃ q : Nd → J → ℝ, (∀ n j, tr n j = true → 0 < q n j) ∧ ∃ θ : I → Nd → J → ℝ,
      (∀ i n j, tr n j = false → θ i n j = 0) ∧
      (∀ i n, 0 < cons par d q (e i) (θ i) n) ∧
      (∀ i (θ' : Nd → J → ℝ), (∀ n j, tr n j = false → θ' n j = 0) →
        (∀ n, 0 < cons par d q (e i) θ' n) →
        W (cr (g i)) (π i) (cons par d q (e i) θ') ≤
          W (cr (g i)) (π i) (cons par d q (e i) (θ i))) ∧
      ∀ n, (∀ j, Zθ θ n j = 0) ∧ ∑ i, cons par d q (e i) (θ i) n = ∑ i, e i n := by
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = 1 + ∑ n, ∑ l, e l n := ⟨_, rfl⟩
  have hS : 0 ≤ ∑ n, ∑ l, e l n :=
    Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun l _ => (he l n).le
  have hE : 0 < E := by linarith
  have hcolE : ∀ n, ∑ l, e l n ≤ ∑ n', ∑ l, e l n' := fun n =>
    Finset.single_le_sum (f := fun n' => ∑ l, e l n')
      (fun n' _ => Finset.sum_nonneg fun l _ => (he l n').le) (Finset.mem_univ n)
  have heE : ∀ i n, e i n ≤ E := fun i n => by
    have h1 : e i n ≤ ∑ l, e l n :=
      Finset.single_le_sum (f := fun l => e l n) (fun l _ => (he l n).le) (Finset.mem_univ i)
    linarith [hcolE n]
  have hex : ∀ i, ∃ δ > 0, 3 * δ ≤ E ∧ ∀ n,
      2 * E ^ (1 - g i) * (∑ m, π i m) / (π i n * e i n) < (3 * δ) ^ ((1 - g i) - 1) :=
    fun i => pick (1 - g i) E (by linarith [hg i]) hE _
  choose δ hδ hδ3 hδK using hex
  have hδE : ∀ i, δ i < E := fun i => by linarith [hδ3 i, hδ i]
  obtain ⟨q, hq, θ, hmask, hpos, hopt, hclr⟩ := UtilTree.equilibrium_exists (I := I) par rank
    hrank R hR d hd tr M hM hinvM (Vg g hg δ hδ E hE hδE) π e hπ he
  have hlt : ∀ i n, cons par d q (e i) (θ i) n < E := by
    intro i n
    have h1 : cons par d q (e i) (θ i) n ≤ ∑ i', cons par d q (e i') (θ i') n :=
      Finset.single_le_sum (f := fun i' => cons par d q (e i') (θ i') n)
        (fun i' _ => (hpos i' n).le) (Finset.mem_univ i)
    rw [(hclr n).2] at h1
    linarith [hcolE n]
  refine ⟨q, hq, θ, hmask, hpos, fun i θ' hm' hp' => ?_, hclr⟩
  by_cases h : g i < 1
  · have hw : cr (g i) = fun c => c ^ (1 - g i) / (1 - g i) :=
      funext fun c => by unfold cr; rw [ite_eq_left h]
    rw [hw]
    have hopt' := hopt i
    rw [Vg_low g hg δ hδ E hE hδE i h] at hopt'
    exact low_opt par d q tr (by linarith) (by linarith [hg i]) (hδ i) (hδE i) hE (π i) (e i)
      (hπ i) (he i) (heE i) (hδ3 i) (hδK i) (θ i) (hmask i) (hpos i) (hlt i) hopt' θ' hm' hp'
  · have hw : cr (g i) = mu (g i) := funext fun c => by unfold cr; rw [ite_eq_right h]
    rw [hw]
    exact lift par d q tr (Vg g hg δ hδ E hE hδE i) (mu (g i)) (mu_conc (not_lt.1 h))
      (Vg_u_hi g hg δ hδ hE hδE i h) (π i) (e i) (hπ i) (θ i) (hmask i) (hpos i) (hlt i)
      (hopt i) θ' hm' hp'

end LowRiskEquilibrium

end

#print axioms LowRiskEquilibrium.lowU
#print axioms LowRiskEquilibrium.crra_equilibrium_exists
