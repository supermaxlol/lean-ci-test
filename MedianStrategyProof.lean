import RetentionIdeal

/-! Stage 755 (draft): the median retention vote is strategy-proof (711's open item "strategic voting"; T6 of
CLOSE_PLAN_2).

712 chooses the retention rate as the lowest weighted median `rmed w t` of reported ideal rates `t_k ∈ [0, 1]`.
723/745 derive single-peaked preferences over the rate. Here: no household gains by misreporting.
(i)  `rmed_strategyproof`: for any household `i` whose preference is single-peaked at its true ideal `t_i` (in 712's
     sense), and any report `r ∈ [0, 1]`, the median under the report is weakly worse for `i` than the truthful
     median. The proof is the standard one: if the truthful median `m` is below `t_i`, `m` stays a lower point after
     any report, so the median can only fall; if `m` is above `t_i`, every lower point after the report is at least
     `max(m', t_i)`, so the median can only rise. Either way it moves away from `t_i`.
(ii) `concave_strategyproof`: the same for households whose value of the retention rate is concave on `[0, 1]` with
     maximum at `t_i` (723/745's setting, through 712's `sp_of_concave`). So 711/712's voted retention is the outcome
     of truthful voting, and truth-telling is a weakly dominant strategy.
Not claimed: coalitional manipulation (a group misreporting together); strict incentives (ties allowed);
single-peakedness beyond 745's setting (T5).
Status: PROVED (REPL-clean 2026-12-02). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset Set

namespace MedianStrategyProof
open ControlVotesForeseen SelectProfile RetentionVote RetentionIdeal

variable {ι : Type*} [Fintype ι]

lemma low_mono_set {w t t' : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {m m' : ℝ}
    (hsub : ∀ k, t k ≤ m → t' k ≤ m') (h : Low w t m) : Low w t' m' := by
  unfold Low at *
  have hs : univ.filter (fun k => t k ≤ m) ⊆ univ.filter (fun k => t' k ≤ m') := fun k hk =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub k (Finset.mem_filter.1 hk).2⟩
  have := sum_le_sum_of_subset_of_nonneg hs fun k _ _ => hw k
  linarith

lemma rmed_le {w t : ι → ℝ} (_hw : ∀ k, 0 ≤ w k) (_ht : ∀ k, t k ∈ Icc (0 : ℝ) 1) {m : ℝ}
    (hm : m ∈ Icc (0 : ℝ) 1) (hl : Low w t m) : rmed w t ≤ m :=
  csInf_le (bdd (w := w) (t := t)) ⟨hm, hl⟩

/-- (i) Misreporting never helps under single-peaked preferences. -/
theorem rmed_strategyproof {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (i : ι) {U : ℝ → ℝ} (hsp : ∀ a b, (t i ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ t i) → U b ≤ U a)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    U (rmed w (Function.update t i r)) ≤ U (rmed w t) := by
  set t' := Function.update t i r
  have ht' : ∀ k, t' k ∈ Icc (0 : ℝ) 1 := fun k => by
    by_cases hk : k = i
    · subst hk; simp [t', hr]
    · simp [t', hk, ht k]
  set m := rmed w t
  set m' := rmed w t'
  have hm := rmed_mem hw ht
  have hm' := rmed_mem hw ht'
  rcases lt_trichotomy m (t i) with h | h | h
  · -- m below the peak: m is still a lower point, so m' ≤ m
    have hl : Low w t' m := low_mono_set hw (fun k hk => by
      by_cases hki : k = i
      · subst hki; exact absurd hk (not_le.2 h)
      · simpa [t', hki] using hk) (rmed_low hw ht)
    have : m' ≤ m := rmed_le hw ht' hm hl
    exact hsp m m' (Or.inr ⟨this, h.le⟩)
  · rcases le_total m m' with h2 | h2
    · exact hsp m m' (Or.inl ⟨h.symm.le, h2⟩)
    · exact hsp m m' (Or.inr ⟨h2, h.le⟩)
  · -- m above the peak: every lower point after the report is ≥ m
    have hc : m ≤ max m' (t i) := by
      refine rmed_le hw ht ⟨le_trans hm'.1 (le_max_left _ _), max_le hm'.2 (ht i).2⟩ ?_
      refine low_mono_set hw (fun k hk => ?_) (rmed_low hw ht')
      by_cases hki : k = i
      · subst hki; exact le_max_right _ _
      · exact le_trans (by simpa [t', hki] using hk) (le_max_left _ _)
    have : m ≤ m' := by
      rcases le_total m' (t i) with h3 | h3
      · rw [max_eq_right h3] at hc; exact absurd hc (not_le.2 h)
      · rwa [max_eq_left h3] at hc
    exact hsp m m' (Or.inl ⟨h.le, this⟩)

/-- (ii) With concave values maximised at the true ideal rate, truth-telling is weakly dominant. -/
theorem concave_strategyproof {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {Vk : ι → ℝ → ℝ} {tk : ι → ℝ}
    (hV : ∀ k, ConcaveOn ℝ (Icc 0 1) (Vk k)) (ht : ∀ k, tk k ∈ Icc (0 : ℝ) 1)
    (hmax : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, Vk k x ≤ Vk k (tk k)) (i : ι) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    Vk i (rmed w (Function.update tk i r)) ≤ Vk i (rmed w tk) := by
  have hsp := sp_of_concave hV ht hmax i
  have ht' : ∀ k, Function.update tk i r k ∈ Icc (0 : ℝ) 1 := fun k => by
    by_cases hk : k = i
    · subst hk; simp [hr]
    · simp [hk, ht k]
  have h := rmed_strategyproof (U := fun y => Vk i (cl y)) hw ht i hsp hr
  simp only [cl_of_mem (rmed_mem hw ht), cl_of_mem (rmed_mem hw ht')] at h
  exact h

end MedianStrategyProof

end

#print axioms MedianStrategyProof.rmed_strategyproof
#print axioms MedianStrategyProof.concave_strategyproof
