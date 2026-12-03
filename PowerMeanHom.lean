import MarkovHom

/-! Stage 772 (draft): power-mean certainty equivalents satisfy 743's hypotheses (closes the "Lean proof of
power-mean homogeneity" item; 743 stated it as a hypothesis).

For state-dependent discount factors `a e ≥ 0`, transition weights `π e x ≥ 0` with `∑ₓ π e x = 1`, and any exponent
`r > 0` (in particular `0 < r < 1`, where Blackwell discounting fails and 741 does not apply), let
`pm e f = a e · (∑ₓ π e x · max (f x) 0 ^ r)^{1/r}`. 743 quantifies over all real `f`, so the power mean is taken of
the positive part; on the nonnegative values that 743 actually uses it is the ordinary power mean.
(i)   `pm_mono`: monotone.
(ii)  `pm_hom`: positively homogeneous of degree 1.
(iii) `pm_const`: `pm e (const c) = a e · c` for `c ≥ 0`, so 733's bound holds with `ahi = max a`.
(v)   `pm_concave`: concave on nonnegative vectors when `0 < r ≤ 1` (normalise both vectors to unit power
      mean, then concavity of `x ↦ x^r` termwise).
(iv)  `power_mean_limit`: with `a e ≤ ahi < 1`, 743's `coeff_limit_hom` applies: the root coefficients converge to the
      unique nonnegative solution of `B e = 1 + pm e B`.
Not claimed: negative exponents (the power mean of a vector with a zero entry is 0 there, which Lean's `0 ^ r = 0`
convention does not reproduce; a separate definition would be needed).
Status: draft. -/
noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace PowerMeanHom

variable {E : Type*} [Fintype E]

/-- The power-mean certainty equivalent of the positive part. -/
def pm (a : E → ℝ) (π : E → E → ℝ) (r : ℝ) (e : E) (f : E → ℝ) : ℝ :=
  a e * (∑ x, π e x * max (f x) 0 ^ r) ^ (1 / r)

variable {a : E → ℝ} {π : E → E → ℝ} {r : ℝ}

lemma sum_nonneg' (hπ : ∀ e x, 0 ≤ π e x) (e : E) (f : E → ℝ) :
    0 ≤ ∑ x, π e x * max (f x) 0 ^ r :=
  sum_nonneg fun x _ => mul_nonneg (hπ e x) (Real.rpow_nonneg (le_max_right _ _) _)

/-- (i) Monotone. -/
theorem pm_mono (ha : ∀ e, 0 ≤ a e) (hπ : ∀ e x, 0 ≤ π e x) (hr : 0 < r) :
    ∀ e (f g : E → ℝ), f ≤ g → pm a π r e f ≤ pm a π r e g := by
  intro e f g hfg
  unfold pm
  refine mul_le_mul_of_nonneg_left ?_ (ha e)
  refine Real.rpow_le_rpow (sum_nonneg' hπ e f) ?_ (one_div_pos.2 hr).le
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max (hfg x) le_rfl) hr.le) (hπ e x)

/-- (ii) Positively homogeneous of degree 1. -/
theorem pm_hom (hπ : ∀ e x, 0 ≤ π e x) (hr : 0 < r) :
    ∀ e (f : E → ℝ) (c : ℝ), 0 ≤ c → pm a π r e (fun x => c * f x) = c * pm a π r e f := by
  intro e f c hc
  unfold pm
  have hsum : ∑ x, π e x * max (c * f x) 0 ^ r = c ^ r * ∑ x, π e x * max (f x) 0 ^ r := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hmax : max (c * f x) 0 = c * max (f x) 0 := by
      rw [mul_max_of_nonneg (f x) 0 hc, mul_zero]
    rw [hmax, Real.mul_rpow hc (le_max_right _ _)]
    ring
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg hc _) (sum_nonneg' hπ e f), ← Real.rpow_mul hc,
    mul_one_div_cancel hr.ne', Real.rpow_one]
  ring

/-- (iii) Constants: `pm e (const c) = a e · c`. -/
theorem pm_const (hπ1 : ∀ e, ∑ x, π e x = 1) (hr : 0 < r) (e : E) {c : ℝ} (hc : 0 ≤ c) :
    pm a π r e (fun _ => c) = a e * c := by
  show a e * (∑ x, π e x * max c 0 ^ r) ^ (1 / r) = a e * c
  rw [max_eq_left hc, ← Finset.sum_mul, hπ1, one_mul, ← Real.rpow_mul hc, mul_one_div_cancel hr.ne',
    Real.rpow_one]

/-- `S = N^r`, where `N` is the unweighted (`a ≡ 1`) power mean. -/
lemma S_eq (hπ : ∀ e x, 0 ≤ π e x) (hr : 0 < r) (e : E) (f : E → ℝ) :
    ∑ x, π e x * max (f x) 0 ^ r = pm (fun _ => (1 : ℝ)) π r e f ^ r := by
  unfold pm
  rw [one_mul, one_div, Real.rpow_inv_rpow (sum_nonneg' hπ e f) hr.ne']

/-- Two vectors of unit power mean: every mixture has power mean at least 1 (`0 < r ≤ 1`). -/
lemma key (hπ : ∀ e x, 0 ≤ π e x) (hr0 : 0 < r) (hr1 : r ≤ 1) (e : E) {u v : E → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hNu : pm (fun _ => (1 : ℝ)) π r e u = 1) (hNv : pm (fun _ => (1 : ℝ)) π r e v = 1)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    1 ≤ pm (fun _ => (1 : ℝ)) π r e (fun x => l * u x + (1 - l) * v x) := by
  have hSu := S_eq hπ hr0 e u
  rw [hNu, Real.one_rpow] at hSu
  have hSv := S_eq hπ hr0 e v
  rw [hNv, Real.one_rpow] at hSv
  have hS : 1 ≤ ∑ x, π e x * max (l * u x + (1 - l) * v x) 0 ^ r := by
    calc (1 : ℝ) = l * ∑ x, π e x * max (u x) 0 ^ r + (1 - l) * ∑ x, π e x * max (v x) 0 ^ r := by
          rw [hSu, hSv]; ring
      _ = ∑ x, π e x * (l * u x ^ r + (1 - l) * v x ^ r) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [max_eq_left (hu x), max_eq_left (hv x)]
          ring
      _ ≤ _ := by
          refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hπ e x)
          have hw : 0 ≤ l * u x + (1 - l) * v x :=
            add_nonneg (mul_nonneg hl0 (hu x)) (mul_nonneg (by linarith) (hv x))
          rw [max_eq_left hw]
          have := (Real.concaveOn_rpow hr0.le hr1).2 (Set.mem_Ici.2 (hu x)) (Set.mem_Ici.2 (hv x))
            hl0 (by linarith : (0 : ℝ) ≤ 1 - l) (by ring)
          simpa only [smul_eq_mul] using this
  unfold pm
  rw [one_mul]
  exact Real.one_le_rpow hS (one_div_pos.2 hr0).le

/-- (v) Concave on nonnegative vectors for `0 < r ≤ 1` (reverse Minkowski). -/
theorem pm_concave (ha : ∀ e, 0 ≤ a e) (hπ : ∀ e x, 0 ≤ π e x) (hr0 : 0 < r) (hr1 : r ≤ 1) (e : E)
    {f g : E → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * pm a π r e f + (1 - t) * pm a π r e g ≤ pm a π r e (fun x => t * f x + (1 - t) * g x) := by
  have hpm : ∀ h, pm a π r e h = a e * pm (fun _ => (1 : ℝ)) π r e h := fun h => by unfold pm; ring
  have hN0 : ∀ h, 0 ≤ pm (fun _ => (1 : ℝ)) π r e h := fun h => by
    unfold pm; rw [one_mul]; exact Real.rpow_nonneg (sum_nonneg' hπ e h) _
  set N : (E → ℝ) → ℝ := pm (fun _ => (1 : ℝ)) π r e with hNdef
  have hmono : ∀ f g : E → ℝ, f ≤ g → N f ≤ N g := fun f g h =>
    pm_mono (a := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hπ hr0 e f g h
  have hhom : ∀ (f : E → ℝ) (c : ℝ), 0 ≤ c → N (fun x => c * f x) = c * N f := fun f c hc =>
    pm_hom (a := fun _ => (1 : ℝ)) hπ hr0 e f c hc
  have hmix0 : ∀ x, 0 ≤ t * f x + (1 - t) * g x := fun x =>
    add_nonneg (mul_nonneg ht0 (hf x)) (mul_nonneg (by linarith) (hg x))
  suffices h : t * N f + (1 - t) * N g ≤ N (fun x => t * f x + (1 - t) * g x) by
    rw [hpm, hpm, hpm]
    calc t * (a e * N f) + (1 - t) * (a e * N g) = a e * (t * N f + (1 - t) * N g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (ha e)
  rcases (hN0 f).eq_or_lt with hA | hA
  · rw [← hA, mul_zero, zero_add]
    calc (1 - t) * N g = N (fun x => (1 - t) * g x) := (hhom g (1 - t) (by linarith)).symm
      _ ≤ _ := hmono _ _ fun x => by
          have := mul_nonneg ht0 (hf x)
          show (1 - t) * g x ≤ t * f x + (1 - t) * g x
          linarith
  rcases (hN0 g).eq_or_lt with hB | hB
  · rw [← hB, mul_zero, add_zero]
    calc t * N f = N (fun x => t * f x) := (hhom f t ht0).symm
      _ ≤ _ := hmono _ _ fun x => by
          have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) (hg x)
          show t * f x ≤ t * f x + (1 - t) * g x
          linarith
  -- both power means positive: normalise
  obtain ⟨c, hc⟩ : ∃ c, c = t * N f + (1 - t) * N g := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    rcases le_total (N f) (N g) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 - t)]
    · nlinarith [mul_le_mul_of_nonneg_left h ht0]
  obtain ⟨l, hl⟩ : ∃ l, l = t * N f / c := ⟨_, rfl⟩
  have e1 : c * l = t * N f := by rw [hl]; field_simp
  have e2 : c * (1 - l) = (1 - t) * N g := by rw [mul_sub, e1, hc]; ring
  have hl0 : 0 ≤ l := by rw [hl]; exact div_nonneg (mul_nonneg ht0 hA.le) hcpos.le
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one hcpos, hc]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) hB.le]
  have hNu : N (fun x => (N f)⁻¹ * f x) = 1 := by
    rw [hhom f _ (inv_nonneg.2 hA.le), inv_mul_cancel₀ hA.ne']
  have hNv : N (fun x => (N g)⁻¹ * g x) = 1 := by
    rw [hhom g _ (inv_nonneg.2 hB.le), inv_mul_cancel₀ hB.ne']
  have hk := key hπ hr0 hr1 e (u := fun x => (N f)⁻¹ * f x) (v := fun x => (N g)⁻¹ * g x)
    (fun x => mul_nonneg (inv_nonneg.2 hA.le) (hf x)) (fun x => mul_nonneg (inv_nonneg.2 hB.le) (hg x))
    hNu hNv hl0 hl1
  have hfun : (fun x => t * f x + (1 - t) * g x) =
      fun x => c * (l * ((N f)⁻¹ * f x) + (1 - l) * ((N g)⁻¹ * g x)) := by
    funext x
    have : c * (l * ((N f)⁻¹ * f x) + (1 - l) * ((N g)⁻¹ * g x)) =
        (c * l) * (N f)⁻¹ * f x + (c * (1 - l)) * (N g)⁻¹ * g x := by ring
    rw [this, e1, e2]
    field_simp
  rw [hfun, hhom _ c hcpos.le, ← hc]
  nlinarith

/-- (iv) 743 applies to power means of every positive exponent. -/
theorem power_mean_limit (ha : ∀ e, 0 ≤ a e) (hπ : ∀ e x, 0 ≤ π e x) (hπ1 : ∀ e, ∑ x, π e x = 1)
    (hr : 0 < r) {ahi : ℝ} (hahi : ∀ e, a e ≤ ahi) (h0 : 0 ≤ ahi) (h1 : ahi < 1) :
    ∃ Bs : E → ℝ, (∀ e, Bs e = 1 + pm a π r e Bs) ∧ 0 ≤ Bs ∧
      (∀ W : E → ℝ, (∀ e, W e = 1 + pm a π r e W) → 0 ≤ W → W = Bs) ∧
      Tendsto (fun n => MarkovCoeff.Bm (pm a π r) n) atTop (𝓝 Bs) := by
  exact MarkovHom.coeff_limit_hom (pm_mono ha hπ hr) (pm_hom hπ hr) h0 h1
    (fun e c hc => by rw [pm_const hπ1 hr e hc]; exact mul_le_mul_of_nonneg_right (hahi e) hc)

end PowerMeanHom

end

#print axioms PowerMeanHom.pm_mono
#print axioms PowerMeanHom.pm_hom
#print axioms PowerMeanHom.pm_const
#print axioms PowerMeanHom.power_mean_limit
#print axioms PowerMeanHom.pm_concave
