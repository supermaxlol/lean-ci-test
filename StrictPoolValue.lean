import FavouriteContinuity
import CombinedCycle

/-! Stage 561 (draft): stage 524's pooling values have one favourite, and a foreseen median rate exists.

Stage 554 needs values strictly concave in the household's own rate and jointly continuous in (anticipated rate,
own rate). Stage 524's value `VC δ p a Y t` does not depend on the anticipated rate at all, so joint continuity reduces
to continuity in `t`, shown in stage 524 on `[0, 1]`. Here, for log utility (`δ = 0`):

(i) `vc_strict`: `VC 0 p a Y` is strictly concave on `[0, 1]` when some state with positive weight has own income
    different from pooled income (`a s ≠ Y s`): otherwise pooling changes nothing and every rate is a favourite.
(ii) `vc_foreseen`: with that condition for every household, each household has one favourite, and some rate is the
     weighted median of the favourites (stage 554 applied to stage 524).

Status: PROVED for log utility. For CRRA with `δ ≠ 0` strict concavity is not shown here (the power and exponential
steps of stage 524's concavity proof would need strict versions); OPEN. Because 524's values ignore the anticipated
rate, the foreseen rate here is simply the median favourite; models where the anticipated rate enters values need
stage 554 directly. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace StrictPoolValue
open CombinedCycle

variable {Sx : Type*} [Fintype Sx]

/-- Clamp to `[0, 1]`. -/
def cl (x : ℝ) : ℝ := max 0 (min 1 x)

theorem cl_mem (x : ℝ) : cl x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cl_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : cl x = x := by
  unfold cl; rw [min_eq_right hx.2, max_eq_right hx.1]

theorem cl_cont : Continuous cl := by unfold cl; fun_prop

/-- (i) Strict concavity with log utility. -/
theorem vc_strict {p a Y : Sx → ℝ} (hp : ∀ s, 0 ≤ p s) (ha : ∀ s, 0 < a s) (hY : ∀ s, 0 < Y s)
    (hdiff : ∃ s, 0 < p s ∧ a s ≠ Y s) : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (VC 0 p a Y) := by
  refine ⟨convex_Icc 0 1, fun x hx z hz hne α β hα hβ hαβ => ?_⟩
  obtain ⟨s0, hp0, hd0⟩ := hdiff
  unfold VC
  simp only [smul_eq_mul, ut_zero]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have e : ∀ s, α * PoolVote.after a Y x s + β * PoolVote.after a Y z s
      = PoolVote.after a Y (α * x + β * z) s := fun s => by
    unfold PoolVote.after; linear_combination a s * hαβ
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s0, Finset.mem_univ _, ?_⟩
  · have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 (PoolVote.after_pos ha hY hx s))
      (Set.mem_Ioi.2 (PoolVote.after_pos ha hY hz s)) hα.le hβ.le hαβ
    simp only [smul_eq_mul] at h
    rw [e] at h
    nlinarith [mul_le_mul_of_nonneg_left h (hp s)]
  · have hne' : PoolVote.after a Y x s0 ≠ PoolVote.after a Y z s0 := by
      intro hq
      unfold PoolVote.after at hq
      have : (x - z) * (Y s0 - a s0) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hne (by linarith)
      · exact hd0 (by linarith)
    have h := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 (PoolVote.after_pos ha hY hx s0))
      (Set.mem_Ioi.2 (PoolVote.after_pos ha hY hz s0)) hne' hα hβ hαβ
    simp only [smul_eq_mul] at h
    rw [e s0] at h
    nlinarith [mul_lt_mul_of_pos_left h hp0]

/-- (ii) A foreseen median rate for stage 524's households (log utility). -/
theorem vc_foreseen {Hh : Type*} [Fintype Hh] [Nonempty Hh] {w : Hh → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hW : 0 < ∑ k, w k) {π y y' : Hh → Sx → ℝ} (hπ : ∀ h s, 0 ≤ π h s) (hy : ∀ h s, 0 < y h s)
    (hy' : ∀ h s, 0 < y' h s) (hdiff : ∀ h, ∃ s, 0 < π h s ∧ y h s ≠ y' h s) :
    ∃ f : Hh → ℝ → ℝ, (∀ k τ, f k τ ∈ Icc (0 : ℝ) 1 ∧
        ∀ x ∈ Icc (0 : ℝ) 1, VC 0 (π k) (y k) (y' k) x ≤ VC 0 (π k) (y k) (y' k) (f k τ)) ∧
      ∃ τ ∈ Icc (0 : ℝ) 1, ForeseenFixed.lmed w (fun k => f k τ) = τ := by
  let V : Hh → ℝ × ℝ → ℝ := fun k q => VC 0 (π k) (y k) (y' k) (cl q.2)
  have hV : ∀ k, Continuous (V k) := fun k =>
    (VC_continuousOn 0 (hy k) (hy' k)).comp_continuous (cl_cont.comp continuous_snd)
      fun q => cl_mem q.2
  have hsc : ∀ k τ, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => V k (τ, x)) := fun k τ =>
    (vc_strict (hπ k) (hy k) (hy' k) (hdiff k)).congr fun x hx => by simp [V, cl_eq hx]
  choose g hgc hg using fun k => FavouriteContinuity.favourite_continuous (hV k) (hsc k)
  refine ⟨g, fun k τ => ⟨(hg k τ).1, fun x hx => ?_⟩, ?_⟩
  · have := (hg k τ).2 x hx
    simpa [V, cl_eq hx, cl_eq (hg k τ).1] using this
  · obtain ⟨τ, hτ, he, _, _⟩ := ForeseenFixed.foreseen_fixed hw hW (fun k => (hgc k).continuousOn)
      (fun k τ _ => (hg k τ).1)
    exact ⟨τ, hτ, he⟩

end StrictPoolValue

end

#print axioms StrictPoolValue.vc_strict
#print axioms StrictPoolValue.vc_foreseen
