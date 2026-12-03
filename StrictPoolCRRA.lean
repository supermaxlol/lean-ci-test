import StrictPoolValue

/-! Stage 585 (draft): stage 524's pooling values are strictly concave for every CRRA curvature `δ > −1`.

Stage 561 (`StrictPoolValue`) proved strict concavity of `VC δ p a Y` on `[0, 1]` only for log utility (`δ = 0`),
and left CRRA with `δ ≠ 0` OPEN: the power and exponential steps of stage 524's concavity proof
(`CombinedCycle.ut_concave`) were not strict. Here they are made strict.

(i) `ut_strict`: for `δ > −1` the utility `ut δ` is strictly concave on `(0, ∞)`.
    * `−1 < δ < 0`: `ut δ x = (1/|δ|) x^{|δ|}` with `0 < |δ| < 1` (Mathlib's `Real.strictConcaveOn_rpow`).
    * `δ = 0`: `log`.
    * `δ > 0`: `ut δ x = −(1/δ) exp (−δ log x)`; strict concavity of `log` makes the first step strict, and
      convexity of `exp` gives the second.
(ii) `vc_strict_crra`: `VC δ p a Y` is strictly concave on `[0, 1]` when some state with positive weight has own income
     different from pooled income (as in stage 561).
(iii) `vc_foreseen_crra`: with that condition for every household and curvatures `δ_k > −1`, each household has one
      favourite, and some rate is the weighted median of the favourites (stage 554 applied to stage 524).

Status: PROVED (draft, unpublished). This closes the CRRA case that stage 561 left open. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace StrictPoolCRRA
open CombinedCycle StrictPoolValue

variable {Sx : Type*} [Fintype Sx]

/-- (i) Strict concavity of CRRA utility, `δ > −1`. -/
theorem ut_strict {δ : ℝ} (hδ : -1 < δ) {x z a b : ℝ} (hx : 0 < x) (hz : 0 < z) (hxz : x ≠ z)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * ut δ x + b * ut δ z < ut δ (a * x + b * z) := by
  have hp : 0 < a * x + b * z := add_pos (mul_pos ha hx) (mul_pos hb hz)
  have hlog : a * Real.log x + b * Real.log z < Real.log (a * x + b * z) := by
    have h := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hz) hxz ha hb hab
    simpa only [smul_eq_mul] using h
  rcases lt_trichotomy δ 0 with h | h | h
  · rw [ut_ne h.ne, ut_ne h.ne, ut_ne h.ne, CrraOverlap.pw_rpow δ hx, CrraOverlap.pw_rpow δ hz,
      CrraOverlap.pw_rpow δ hp]
    have h1 := (Real.strictConcaveOn_rpow (p := -δ) (by linarith) (by linarith)).2
      (Set.mem_Ici.2 hx.le) (Set.mem_Ici.2 hz.le) hxz ha hb hab
    simp only [smul_eq_mul] at h1
    have h2 := mul_lt_mul_of_pos_left h1 (neg_pos.2 (one_div_neg.2 h))
    linarith
  · rw [h, ut_zero, ut_zero, ut_zero]; exact hlog
  · rw [ut_ne h.ne', ut_ne h.ne', ut_ne h.ne']
    have h1 : CrraOverlap.pw δ (a * x + b * z)
        < a * CrraOverlap.pw δ x + b * CrraOverlap.pw δ z := by
      have hE := convexOn_exp.2 (Set.mem_univ (-δ * Real.log x))
        (Set.mem_univ (-δ * Real.log z)) ha.le hb.le hab
      simp only [smul_eq_mul] at hE
      refine lt_of_lt_of_le (Real.exp_lt_exp.2 ?_) hE
      have := mul_lt_mul_of_pos_left hlog h
      linarith
    have h2 := mul_lt_mul_of_pos_left h1 (one_div_pos.2 h)
    linarith

/-- (ii) Strict concavity of the pooling value, CRRA. -/
theorem vc_strict_crra {δ : ℝ} (hδ : -1 < δ) {p a Y : Sx → ℝ} (hp : ∀ s, 0 ≤ p s)
    (ha : ∀ s, 0 < a s) (hY : ∀ s, 0 < Y s) (hdiff : ∃ s, 0 < p s ∧ a s ≠ Y s) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (VC δ p a Y) := by
  refine ⟨convex_Icc 0 1, fun x hx z hz hne α β hα hβ hαβ => ?_⟩
  obtain ⟨s0, hp0, hd0⟩ := hdiff
  unfold VC
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have e : ∀ s, α * PoolVote.after a Y x s + β * PoolVote.after a Y z s
      = PoolVote.after a Y (α * x + β * z) s := fun s => by
    unfold PoolVote.after; linear_combination a s * hαβ
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, Finset.mem_univ _, ?_⟩
  · have h := ut_concave hδ (PoolVote.after_pos ha hY hx s) (PoolVote.after_pos ha hY hz s)
      hα.le hβ.le hαβ
    rw [e] at h
    nlinarith [mul_le_mul_of_nonneg_left h (hp s)]
  · have hne' : PoolVote.after a Y x s0 ≠ PoolVote.after a Y z s0 := by
      intro hq
      unfold PoolVote.after at hq
      have : (x - z) * (Y s0 - a s0) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hne (by linarith)
      · exact hd0 (by linarith)
    have h := ut_strict hδ (PoolVote.after_pos ha hY hx s0) (PoolVote.after_pos ha hY hz s0) hne'
      hα hβ hαβ
    rw [e s0] at h
    nlinarith [mul_lt_mul_of_pos_left h hp0]

/-- (iii) A foreseen median rate for stage 524's households, CRRA curvatures `δ k > −1`. -/
theorem vc_foreseen_crra {Hh : Type*} [Fintype Hh] [Nonempty Hh] {w : Hh → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hW : 0 < ∑ k, w k) {δ : Hh → ℝ} (hδ : ∀ k, -1 < δ k) {π y y' : Hh → Sx → ℝ}
    (hπ : ∀ h s, 0 ≤ π h s) (hy : ∀ h s, 0 < y h s)
    (hy' : ∀ h s, 0 < y' h s) (hdiff : ∀ h, ∃ s, 0 < π h s ∧ y h s ≠ y' h s) :
    ∃ f : Hh → ℝ → ℝ, (∀ k τ, f k τ ∈ Icc (0 : ℝ) 1 ∧
        ∀ x ∈ Icc (0 : ℝ) 1, VC (δ k) (π k) (y k) (y' k) x ≤ VC (δ k) (π k) (y k) (y' k) (f k τ)) ∧
      ∃ τ ∈ Icc (0 : ℝ) 1, ForeseenFixed.lmed w (fun k => f k τ) = τ := by
  let V : Hh → ℝ × ℝ → ℝ := fun k q => VC (δ k) (π k) (y k) (y' k) (cl q.2)
  have hV : ∀ k, Continuous (V k) := fun k =>
    (VC_continuousOn (δ k) (hy k) (hy' k)).comp_continuous (cl_cont.comp continuous_snd)
      fun q => cl_mem q.2
  have hsc : ∀ k τ, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => V k (τ, x)) := fun k τ =>
    (vc_strict_crra (hδ k) (hπ k) (hy k) (hy' k) (hdiff k)).congr fun x hx => by simp [V, cl_eq hx]
  choose g hgc hg using fun k => FavouriteContinuity.favourite_continuous (hV k) (hsc k)
  refine ⟨g, fun k τ => ⟨(hg k τ).1, fun x hx => ?_⟩, ?_⟩
  · have := (hg k τ).2 x hx
    simpa [V, cl_eq hx, cl_eq (hg k τ).1] using this
  · obtain ⟨τ, hτ, he, _, _⟩ := ForeseenFixed.foreseen_fixed hw hW (fun k => (hgc k).continuousOn)
      (fun k τ _ => (hg k τ).1)
    exact ⟨τ, hτ, he⟩

end StrictPoolCRRA

end

#print axioms StrictPoolCRRA.ut_strict
#print axioms StrictPoolCRRA.vc_strict_crra
#print axioms StrictPoolCRRA.vc_foreseen_crra
