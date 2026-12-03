import ForeseenLoop

/-! Stage 697 (draft): is 684's anticipated vote profile unique? (684 open item)

684 proves that a foreseen profile `τ ∈ Fore` exists (each project's anticipated mixture is a holding-weighted
median of the favourites it induces), and that the loop path is unique once a selection from `Fore` is fixed.
Two results settle the uniqueness question.

(i)  `not_unique`: uniqueness FAILS in general. Take one project and one holder whose favourite is whatever mixture is
     anticipated (`fav τ = τ`: the anticipated way of running the project is the one the holder then wants, because
     prices have already adjusted to it). Every `τ ∈ [0,1]` is then foreseen. Multiplicity is genuine, a
     self-fulfilling coordination problem, not an artefact of the proof.
(ii) `profile_unique`: uniqueness HOLDS when (a) voting weights do not depend on the anticipated profile,
     (b) they are generic (no coalition of holders has exactly half of a project's weight), and (c) favourites
     react to the anticipated profile by less than one for one: `|fav τ − fav τ'| ≤ L ‖τ − τ'‖` with `L < 1`
     (sup norm). Key step, `med_lip`: under (b) a weighted median moves by at most as much as the favourites do.
     With (ii) in force, 684's path is unique outright, since every selection from a one-point set is the same.

Not claimed: uniqueness under weights that react to `τ` (then generic weights alone do not give the median
bound); a characterisation of when (c) holds for 524/507 favourites.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Finset

namespace ProfileUnique
open ControlVotesForeseen ForeseenLoop

/-- (i) With a self-fulfilling favourite every mixture is foreseen. -/
theorem all_foreseen (τ : Unit → ℝ) (hτ : τ ∈ cube Unit) :
    τ ∈ Fore (fun j (_ : Unit) τ' => τ' j) (fun _ _ _ => 1) := by
  refine ⟨hτ, fun j => ⟨?_, ?_⟩⟩
  · unfold Low; simp
  · unfold High; simp

/-- (i) Uniqueness fails: two different foreseen profiles. -/
theorem not_unique : ∃ (fav w : Unit → Unit → (Unit → ℝ) → ℝ) (τ τ' : Unit → ℝ),
    τ ∈ Fore fav w ∧ τ' ∈ Fore fav w ∧ τ ≠ τ' := by
  refine ⟨fun j _ τ' => τ' j, fun _ _ _ => 1, fun _ => 0, fun _ => 1,
    all_foreseen _ (fun _ _ => ⟨le_rfl, zero_le_one⟩), all_foreseen _ (fun _ _ => ⟨zero_le_one, le_rfl⟩), ?_⟩
  intro h
  have := congrFun h ()
  norm_num at this

variable {ι : Type*} [Fintype ι]

/-- Generic weights: no coalition holds exactly half. -/
def Generic (w : ι → ℝ) : Prop := ∀ A : Finset ι, 2 * ∑ k ∈ A, w k ≠ ∑ k, w k

/-- (ii) A weighted median moves no more than the favourites. -/
lemma med_lip {w t t' : ι → ℝ} {m m' ε : ℝ} (hw : ∀ k, 0 ≤ w k) (hgen : Generic w)
    (hlo : Low w t m) (hhi : High w t' m') (ht : ∀ k, t' k ≤ t k + ε) : m' ≤ m + ε := by
  by_contra hlt
  push_neg at hlt
  set A := univ.filter (fun k => t k ≤ m)
  set B := univ.filter (fun k => m' ≤ t' k)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro k hA hB
    simp only [A, B, mem_filter, mem_univ, true_and] at hA hB
    linarith [ht k]
  have hsum : ∑ k ∈ A, w k + ∑ k ∈ B, w k ≤ ∑ k, w k := by
    rw [← sum_union hdisj]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hw k
  have h1 : ∑ k, w k ≤ 2 * ∑ k ∈ A, w k := hlo
  have h2 : ∑ k, w k ≤ 2 * ∑ k ∈ B, w k := hhi
  exact hgen A (by linarith)

/-- (ii) Uniqueness of the foreseen profile under fixed generic weights and contracting favourites. -/
theorem profile_unique {J Hh : Type*} [Fintype J] [Fintype Hh]
    {fav : J → Hh → (J → ℝ) → ℝ} {wc : J → Hh → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hL : L < 1)
    (hw : ∀ j k, 0 ≤ wc j k) (hgen : ∀ j, Generic (wc j))
    (hlip : ∀ j k (τ τ' : J → ℝ), |fav j k τ - fav j k τ'| ≤ L * ‖τ - τ'‖)
    {τ τ' : J → ℝ} (hτ : τ ∈ Fore fav (fun j k _ => wc j k))
    (hτ' : τ' ∈ Fore fav (fun j k _ => wc j k)) : τ = τ' := by
  set D := ‖τ - τ'‖
  have hj : ∀ j, |τ j - τ' j| ≤ L * D := fun j => by
    have a1 : τ' j ≤ τ j + L * D :=
      med_lip (hw j) (hgen j) (hτ.2 j).1 (hτ'.2 j).2 fun k => by
        have := hlip j k τ τ'
        rw [abs_le] at this; linarith
    have a2 : τ j ≤ τ' j + L * D :=
      med_lip (hw j) (hgen j) (hτ'.2 j).1 (hτ.2 j).2 fun k => by
        have := hlip j k τ τ'
        rw [abs_le] at this; linarith
    rw [abs_le]; constructor <;> linarith
  have hD : D ≤ L * D := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hL0 (norm_nonneg _))).2 fun j => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]; exact hj j
  have hD0 : D = 0 := by
    have := norm_nonneg (τ - τ')
    nlinarith
  exact sub_eq_zero.1 (norm_eq_zero.1 hD0)

end ProfileUnique

end

#print axioms ProfileUnique.not_unique
#print axioms ProfileUnique.profile_unique
