import ProfileUnique

/-! Stage 707 (draft): a selection rule for the anticipated vote profile (684/697's open item).

697 showed the foreseen profile need not be unique (self-fulfilling favourites) and is unique under contracting
favourites. Here, without any contraction, genericity or continuity: if voting weights do not depend on the
anticipated profile and favourites are MONOTONE in it (strategic complementarity: when others are expected to run
projects more intensively, each holder's favourite intensity does not fall), there is a LEAST foreseen profile.

(i)   `low_val`, `low_inf`: the "at least half the weight has favourite ≤ m" condition is closed under infima of m
      (the favourites take finitely many values).
(ii)  `low_of_not_high`: if the median condition fails from above at `m`, it already holds from below at some
      favourite value strictly under `m`.
(iii) `least_foreseen`: the coordinatewise infimum of the profiles at which every project's median lies weakly
      below the anticipation is itself foreseen, and lies below EVERY foreseen profile (a Tarski argument written
      out by hand on the cube).

The selection rule "least foreseen profile" is canonical (no tie-breaking), so 684's loop path is unique under it
(684: unique once a selection is fixed). In 697's counterexample (`fav τ = τ`) it picks `τ = 0`. The symmetric
argument gives a greatest foreseen profile (on paper).
Not claimed: monotonicity of 524/507 favourites in the anticipated profile (an assumption here); weights that react
to the anticipated profile; that the least profile is the one reached by adaptive learning.
Status: PROVED (REPL-checked 2026-12-01, no sorry). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset

namespace SelectProfile
open ControlVotesForeseen ForeseenLoop

variable {ι : Type*} [Fintype ι]

/-- Smaller favourites keep the lower median condition. -/
lemma low_anti {w t t' : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {m : ℝ} (htt : ∀ k, t' k ≤ t k)
    (h : Low w t m) : Low w t' m := by
  unfold Low at *
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact sum_le_sum_of_subset_of_nonneg
    (fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, (htt k).trans (Finset.mem_filter.1 hk).2⟩)
    fun k _ _ => hw k

/-- (i) The lower condition holds at a favourite value at or below `m`. -/
lemma low_val {w t : ι → ℝ} (_hw : ∀ k, 0 ≤ w k) {m : ℝ} (h : Low w t m)
    (hpos : 0 < ∑ k, w k) : ∃ k, t k ≤ m ∧ Low w t (t k) := by
  set A := univ.filter (fun k => t k ≤ m) with hA
  have hAne : A.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    unfold Low at h
    rw [← hA, hc, sum_empty] at h
    linarith
  obtain ⟨k, hk, hmax⟩ := A.exists_max_image t hAne
  have hkm : t k ≤ m := (Finset.mem_filter.1 hk).2
  refine ⟨k, hkm, ?_⟩
  unfold Low at h ⊢
  have : univ.filter (fun i => t i ≤ t k) = A := by
    ext i
    rw [Finset.mem_filter, hA, Finset.mem_filter]
    constructor
    · rintro ⟨-, hi⟩; exact ⟨Finset.mem_univ _, hi.trans hkm⟩
    · rintro ⟨-, hi⟩; exact ⟨Finset.mem_univ _, hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩
  rw [this]; exact h

/-- (i) The lower condition is closed under infima. -/
lemma low_inf {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {M : Set ℝ} (hM : M.Nonempty)
    (hlow : ∀ m ∈ M, Low w t m) : Low w t (sInf M) := by
  by_cases hpos : 0 < ∑ k, w k
  · set V := univ.filter (fun k => Low w t (t k)) with hV
    obtain ⟨m0, hm0⟩ := hM
    obtain ⟨k1, -, hk1⟩ := low_val hw (hlow m0 hm0) hpos
    have hVne : V.Nonempty := ⟨k1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk1⟩⟩
    obtain ⟨k0, hk0, hmin⟩ := V.exists_min_image t hVne
    have hk0' : Low w t (t k0) := (Finset.mem_filter.1 hk0).2
    have hlb : t k0 ≤ sInf M := le_csInf ⟨m0, hm0⟩ fun m hm => by
      obtain ⟨k, hkm, hk⟩ := low_val hw (hlow m hm) hpos
      exact (hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)).trans hkm
    exact low_mono hw hk0' hlb
  · push Not at hpos
    unfold Low
    have : 0 ≤ ∑ k ∈ univ.filter (fun k => t k ≤ sInf M), w k := sum_nonneg fun k _ => hw k
    linarith

/-- (ii) Failure of the upper condition at `m` gives the lower condition strictly below `m`. -/
lemma low_of_not_high {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (ht : ∀ k, 0 ≤ t k) {m : ℝ}
    (h : ¬ High w t m) : ∃ m', 0 ≤ m' ∧ m' < m ∧ Low w t m' := by
  unfold High at h
  push Not at h
  set A := univ.filter (fun k => ¬ m ≤ t k) with hA
  have hsplit := sum_filter_add_sum_filter_not univ (fun k => m ≤ t k) w
  have hB0 : 0 ≤ ∑ k ∈ univ.filter (fun k => m ≤ t k), w k := sum_nonneg fun k _ => hw k
  have hAne : A.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    rw [← hA, hc, sum_empty] at hsplit
    linarith
  obtain ⟨k, hk, hmax⟩ := A.exists_max_image t hAne
  have hkm : t k < m := by
    have := (mem_filter.1 hk).2; push Not at this; exact this
  refine ⟨t k, ht k, hkm, ?_⟩
  unfold Low
  have hsub : A ⊆ univ.filter (fun i => t i ≤ t k) := fun i hi => by
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmax i hi⟩
  have := sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hw i
  linarith

/-- (iii) A least foreseen profile exists under monotone favourites and fixed weights. -/
theorem least_foreseen {J Hh : Type*} [Fintype J] [Fintype Hh]
    {fav : J → Hh → (J → ℝ) → ℝ} {wc : J → Hh → ℝ} (hw : ∀ j k, 0 ≤ wc j k)
    (hI : ∀ j k τ, fav j k τ ∈ Set.Icc (0 : ℝ) 1)
    (hmono : ∀ j k (τ τ' : J → ℝ), τ ≤ τ' → fav j k τ ≤ fav j k τ') :
    ∃ τ ∈ Fore fav (fun j k _ => wc j k), ∀ τ' ∈ Fore fav (fun j k _ => wc j k), τ ≤ τ' := by
  let P : Set (J → ℝ) := {τ | τ ∈ cube J ∧ ∀ j, Low (wc j) (fun k => fav j k τ) (τ j)}
  have one_mem : (fun _ => (1 : ℝ)) ∈ P := by
    refine ⟨fun _ _ => ⟨zero_le_one, le_rfl⟩, fun j => ?_⟩
    unfold Low
    rw [filter_true_of_mem fun k _ => (hI j k _).2]
    have : 0 ≤ ∑ k, wc j k := sum_nonneg fun k _ => hw j k
    linarith
  let τs : J → ℝ := fun j => sInf ((fun τ : J → ℝ => τ j) '' P)
  have hne : ∀ j, ((fun τ : J → ℝ => τ j) '' P).Nonempty := fun j => ⟨_, ⟨_, one_mem, rfl⟩⟩
  have hbdd : ∀ j, BddBelow ((fun τ : J → ℝ => τ j) '' P) := fun j =>
    ⟨0, by rintro _ ⟨τ, hτ, rfl⟩; exact (hτ.1 j (Set.mem_univ _)).1⟩
  have hle : ∀ τ ∈ P, τs ≤ τ := fun τ hτ j => csInf_le (hbdd j) ⟨τ, hτ, rfl⟩
  have hcube : τs ∈ cube J := fun j _ =>
    ⟨le_csInf (hne j) (by rintro _ ⟨τ, hτ, rfl⟩; exact (hτ.1 j (Set.mem_univ _)).1),
      hle _ one_mem j⟩
  have hlow : ∀ j, Low (wc j) (fun k => fav j k τs) (τs j) := fun j =>
    low_inf (hw j) (hne j) (by
      rintro _ ⟨τ, hτ, rfl⟩
      exact low_anti (hw j) (fun k => hmono j k _ _ (hle τ hτ)) (hτ.2 j))
  have hhigh : ∀ j, High (wc j) (fun k => fav j k τs) (τs j) := by
    intro j
    by_contra hH
    obtain ⟨m', hm0, hmlt, hml⟩ := low_of_not_high (hw j) (fun k => (hI j k τs).1) hH
    let τ' := Function.update τs j m'
    have hτ'le : τ' ≤ τs := fun i => by
      by_cases hi : i = j
      · subst hi; simp only [τ', Function.update_self]; exact hmlt.le
      · simp only [τ', Function.update_of_ne hi]; exact le_rfl
    have hτ'P : τ' ∈ P := by
      refine ⟨fun i _ => ?_, fun i => ?_⟩
      · by_cases hi : i = j
        · subst hi; simp only [τ', Function.update_self]
          exact ⟨hm0, hmlt.le.trans (hcube i (Set.mem_univ _)).2⟩
        · simp only [τ', Function.update_of_ne hi]; exact hcube i (Set.mem_univ _)
      · have hfa : ∀ k, fav i k τ' ≤ fav i k τs := fun k => hmono i k _ _ hτ'le
        by_cases hi : i = j
        · subst hi
          have : τ' i = m' := Function.update_self _ _ _
          rw [this]; exact low_anti (hw i) hfa hml
        · have : τ' i = τs i := Function.update_of_ne hi _ _
          rw [this]; exact low_anti (hw i) hfa (hlow i)
    have := hle τ' hτ'P j
    have h2 : τ' j = m' := Function.update_self _ _ _
    linarith
  refine ⟨τs, ⟨hcube, fun j => ⟨hlow j, hhigh j⟩⟩, fun τ' hτ' => hle τ' ⟨hτ'.1, fun j => (hτ'.2 j).1⟩⟩

end SelectProfile

end

#print axioms SelectProfile.least_foreseen
