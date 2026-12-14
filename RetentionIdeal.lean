import RetentionVote

/-! Stage 723 (draft): ideal retention rates from household values (712's "ideal points taken as given").

712 votes on the retention rate by a weighted median of ideal points and assumes single-peaked preferences. Here
both come from the households' own values: household `k` values rate `λ ∈ [0,1]` by `V k λ`, concave on `[0,1]`
(e.g. log of payouts affine in `λ`: consumption `(1 − λ)·y` now, `λ·r·y` later).

(i)   `ideal_exists`: a continuous value has an ideal (maximising) rate in `[0,1]`.
(ii)  `peak_up`, `peak_down`: a concave value falls (weakly) moving away from its maximiser, on either side.
(iii) `sp_of_concave`: preferences extended to all reals by clamping into `[0,1]` satisfy 712's single-peakedness
      hypothesis exactly.
(iv)  `voted_undefeated`: so the weighted median of ideal rates is undefeated by majority for the households' own
      values: 712's preference assumption is derived, not assumed, whenever values are concave in the rate.
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: partly closed by later stages: concavity derived for CRRA one-period affine payouts; loop continuation values OPEN (745). The rest stays OPEN.
-/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set

namespace RetentionIdeal
open ControlVotesForeseen RetentionVote

/-- (i) An ideal rate exists. -/
theorem ideal_exists {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 1)) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, V x ≤ V t := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hV
  exact ⟨t, ht, fun x hx => hmax hx⟩

variable {V : ℝ → ℝ} {t : ℝ}

/-- (ii) Above the peak, a concave value falls. -/
lemma peak_up (hV : ConcaveOn ℝ (Icc 0 1) V) (ht : t ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, V x ≤ V t) {a b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hta : t ≤ a) (hab : a ≤ b) : V b ≤ V a := by
  rcases eq_or_lt_of_le (hta.trans hab) with h | h
  · have : a = b := le_antisymm hab (h ▸ hta)
    rw [this]
  · have hbt : 0 < b - t := by linarith
    set θ := (a - t) / (b - t) with hθ
    have h0 : 0 ≤ θ := div_nonneg (by linarith) hbt.le
    have h1 : θ ≤ 1 := (div_le_one hbt).2 (by linarith)
    have hc := hV.2 ht hb (by linarith : (0 : ℝ) ≤ 1 - θ) h0 (by ring)
    have ha : (1 - θ) • t + θ • b = a := by
      simp only [smul_eq_mul]; rw [hθ]; field_simp; ring
    rw [ha] at hc
    simp only [smul_eq_mul] at hc
    have := hmax b hb
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) (sub_nonneg.2 this)]

/-- (ii) Below the peak, a concave value falls. -/
lemma peak_down (hV : ConcaveOn ℝ (Icc 0 1) V) (ht : t ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, V x ≤ V t) {a b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hba : b ≤ a) (hat : a ≤ t) : V b ≤ V a := by
  rcases eq_or_lt_of_le (hba.trans hat) with h | h
  · have : a = b := le_antisymm (h ▸ hat) hba
    rw [this]
  · have hbt : 0 < t - b := by linarith
    set θ := (t - a) / (t - b) with hθ
    have h0 : 0 ≤ θ := div_nonneg (by linarith) hbt.le
    have h1 : θ ≤ 1 := (div_le_one hbt).2 (by linarith)
    have hc := hV.2 ht hb (by linarith : (0 : ℝ) ≤ 1 - θ) h0 (by ring)
    have ha : (1 - θ) • t + θ • b = a := by
      simp only [smul_eq_mul]; rw [hθ]; field_simp; ring
    rw [ha] at hc
    simp only [smul_eq_mul] at hc
    have := hmax b hb
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - θ) (sub_nonneg.2 this)]

/-- Clamp into `[0, 1]`. -/
def cl (x : ℝ) : ℝ := max 0 (min x 1)

lemma cl_mem (x : ℝ) : cl x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma cl_mono {x y : ℝ} (h : x ≤ y) : cl x ≤ cl y := by
  unfold cl; exact max_le_max le_rfl (min_le_min h le_rfl)

lemma cl_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : cl x = x := by
  unfold cl; rw [min_eq_left h.2, max_eq_right h.1]

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- (iii) Clamped concave values are single-peaked in 712's sense. -/
theorem sp_of_concave {Vk : ι → ℝ → ℝ} {tk : ι → ℝ} (hV : ∀ k, ConcaveOn ℝ (Icc 0 1) (Vk k))
    (ht : ∀ k, tk k ∈ Icc (0 : ℝ) 1) (hmax : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, Vk k x ≤ Vk k (tk k)) :
    ∀ k a b, (tk k ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ tk k) → Vk k (cl b) ≤ Vk k (cl a) := by
  rintro k a b (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · have h1' : tk k ≤ cl a := (cl_of_mem (ht k)).symm.le.trans (cl_mono h1)
    exact peak_up (hV k) (ht k) (hmax k) (cl_mem b) h1' (cl_mono h2)
  · have h2' : cl a ≤ tk k := (cl_mono h2).trans (cl_of_mem (ht k)).le
    exact peak_down (hV k) (ht k) (hmax k) (cl_mem b) (cl_mono h1) h2'

/-- (iv) The median of ideal rates is undefeated for the households' own concave values. -/
theorem voted_undefeated {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {Vk : ι → ℝ → ℝ} {tk : ι → ℝ}
    (hV : ∀ k, ConcaveOn ℝ (Icc 0 1) (Vk k)) (ht : ∀ k, tk k ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, Vk k x ≤ Vk k (tk k)) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => Vk k x ≤ Vk k (rmed w tk)), w k := by
  have h := rmed_undefeated hw ht (U := fun k y => Vk k (cl y)) (sp_of_concave hV ht hmax) x
  simp only [cl_of_mem hx, cl_of_mem (rmed_mem hw ht)] at h
  exact h

end RetentionIdeal

end

#print axioms RetentionIdeal.sp_of_concave
#print axioms RetentionIdeal.voted_undefeated
