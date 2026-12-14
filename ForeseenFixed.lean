import PoolVote

/-! Stage 550 (draft): a foreseen majority rate without increasing differences.

Stage 534 finds a foreseen majority rate when favourites rise with the anticipated rate; stage 542 shows that this
can fail. Here the condition is replaced by continuity. Household `k` has favourite rate `t k τ` when it anticipates
the rate `τ`.

(i) `lmed`: the lower weighted median, written as the least over half-weight coalitions of the coalition's highest
    favourite. `lmed_lower`, `lmed_upper`: at least half the weight has favourite at or below it, and at least half at
    or above it, so it is a weighted median (with single-peaked values it is beaten by no rate, stage 494).
(ii) `lmed_mem`: the median is one of the favourites.
(iii) `lmed_cont`: if each favourite is continuous in `τ`, so is the median. This holds for any weights: the median is
      a least of greatests of continuous functions.
(iv) `foreseen_fixed`: if favourites are continuous and lie in `[0, 1]`, some anticipated rate `τ` is itself the
     weighted median of the favourites it induces.

Status: PROVED under continuity of favourites. Continuity holds when each household's value is continuous and has a
unique maximiser: stage 554 (`FavouriteContinuity`) proves this (Berge, unique-maximiser case) for jointly
continuous, strictly concave values; that stage 524's values have these properties is not proved. This replaces increasing differences (stage 534), which fails in stage 542's example. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ForeseenFixed

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Coalitions with at least half the weight, plus everyone. -/
def big (w : ι → ℝ) : Finset (Finset ι) :=
  insert Finset.univ (Finset.univ.filter fun S => ∑ k, w k ≤ 2 * ∑ k ∈ S, w k)

omit [Nonempty ι] in
theorem big_nonempty (w : ι → ℝ) : (big w).Nonempty := Finset.insert_nonempty _ _

/-- A coalition's highest favourite. -/
def top (t : ι → ℝ) (S : Finset ι) : ℝ := if h : S.Nonempty then S.sup' h t else 0

/-- (i) Lower weighted median. -/
def lmed (w t : ι → ℝ) : ℝ := (big w).inf' (big_nonempty w) (top t)

variable {w : ι → ℝ}

omit [Nonempty ι] in
theorem big_weight (hw : ∀ k, 0 ≤ w k) {S : Finset ι} (hS : S ∈ big w) :
    ∑ k, w k ≤ 2 * ∑ k ∈ S, w k := by
  rcases Finset.mem_insert.1 hS with h | h
  · subst h
    have : 0 ≤ ∑ k, w k := Finset.sum_nonneg fun k _ => hw k
    linarith
  · exact (Finset.mem_filter.1 h).2

omit [Nonempty ι] in
theorem big_ne (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k) {S : Finset ι} (hS : S ∈ big w) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have := big_weight hw hS
  simp at this
  linarith

omit [Nonempty ι] in
theorem lmed_spec (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k) (t : ι → ℝ) :
    ∃ S ∈ big w, ∃ hS : S.Nonempty, lmed w t = S.sup' hS t := by
  obtain ⟨S, hS, he⟩ := Finset.exists_mem_eq_inf' (big_nonempty w) (top t)
  have hne := big_ne hw hW hS
  refine ⟨S, hS, hne, ?_⟩
  unfold lmed
  rw [he]
  simp [top, hne]

omit [Nonempty ι] in
/-- (i) At least half the weight has favourite at or below the median. -/
theorem lmed_lower (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k) (t : ι → ℝ) :
    ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => t k ≤ lmed w t), w k := by
  obtain ⟨S, hS, hne, he⟩ := lmed_spec hw hW t
  refine (big_weight hw hS).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hw k) zero_le_two)
  intro k hk
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, he ▸ Finset.le_sup' t hk⟩

omit [Nonempty ι] in
/-- (i) At least half the weight has favourite at or above the median. -/
theorem lmed_upper (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k) (t : ι → ℝ) :
    ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => lmed w t ≤ t k), w k := by
  set m := lmed w t
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => t k < m) w
  have hnot : Finset.univ.filter (fun k => ¬ t k < m) = Finset.univ.filter (fun k => m ≤ t k) := by
    ext k; simp [not_lt]
  rw [hnot] at hsplit
  by_contra hc
  push Not at hc
  set L := Finset.univ.filter (fun k => t k < m)
  have hL : L ∈ big w := Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith⟩)
  have hLne := big_ne hw hW hL
  obtain ⟨i, hi, htop⟩ := Finset.exists_mem_eq_sup' hLne t
  have hle : m ≤ top t L := Finset.inf'_le (top t) hL
  rw [top, dite_eq_left hLne, htop] at hle
  exact absurd (Finset.mem_filter.1 hi).2 (not_lt.2 hle)

omit [Nonempty ι] in
/-- (ii) The median is one of the favourites. -/
theorem lmed_mem (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k) (t : ι → ℝ) : ∃ i, lmed w t = t i := by
  obtain ⟨S, -, hne, he⟩ := lmed_spec hw hW t
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne t
  exact ⟨i, he.trans hi⟩

omit [Nonempty ι] in
/-- (iii) Continuous favourites give a continuous median. -/
theorem lmed_cont {f : ι → ℝ → ℝ} {D : Set ℝ} (hf : ∀ k, ContinuousOn (f k) D) :
    ContinuousOn (fun τ => lmed w (fun k => f k τ)) D := by
  unfold lmed
  refine ContinuousOn.finset_inf'_apply (big_nonempty w) fun S _ => ?_
  by_cases hS : S.Nonempty
  · simp only [top, dite_eq_left hS]
    exact ContinuousOn.finset_sup'_apply hS fun k _ => hf k
  · simp only [top, dite_eq_right hS]
    exact continuousOn_const

omit [Nonempty ι] in
/-- (iv) Some anticipated rate is the weighted median of the favourites it induces. -/
theorem foreseen_fixed (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k) {f : ι → ℝ → ℝ}
    (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) (hI : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, f k τ ∈ Icc (0 : ℝ) 1) :
    ∃ τ ∈ Icc (0 : ℝ) 1, lmed w (fun k => f k τ) = τ ∧
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => f k τ ≤ τ), w k ∧
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => τ ≤ f k τ), w k := by
  have hmI : ∀ τ ∈ Icc (0 : ℝ) 1, lmed w (fun k => f k τ) ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    obtain ⟨i, hi⟩ := lmed_mem hw hW (fun k => f k τ)
    rw [hi]; exact hI i τ hτ
  let g := fun τ => lmed w (fun k => f k τ) - τ
  have hg : ContinuousOn g (Icc 0 1) := (lmed_cont hf).sub continuousOn_id
  have h0 : 0 ≤ g 0 := by
    have := (hmI 0 (left_mem_Icc.2 zero_le_one)).1; simp only [g]; linarith
  have h1 : g 1 ≤ 0 := by
    have := (hmI 1 (right_mem_Icc.2 zero_le_one)).2; simp only [g]; linarith
  obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_Icc' zero_le_one hg ⟨h1, h0⟩
  have he : lmed w (fun k => f k τ) = τ := by simp only [g] at hgτ; linarith
  refine ⟨τ, hτ, he, ?_, ?_⟩
  · have := lmed_lower hw hW (fun k => f k τ); rwa [he] at this
  · have := lmed_upper hw hW (fun k => f k τ); rwa [he] at this

end ForeseenFixed

end

#print axioms ForeseenFixed.lmed_lower
#print axioms ForeseenFixed.lmed_upper
#print axioms ForeseenFixed.lmed_cont
#print axioms ForeseenFixed.foreseen_fixed
