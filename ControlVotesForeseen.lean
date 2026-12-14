import FixedPointTheorems.kakutani
import ForeseenUndefeated

/-! Stage 657 (draft): ALL of stage 524's control votes foreseen at once, with different beliefs and share weights.

Stage 645 found a foreseen design mixture for ONE project (a 1-D connectedness argument, weights moving with
prices). In 524 each project `j ∈ J` has its own control vote, and every holder's favourite mixture for `j` depends
on the mixtures anticipated for ALL projects (through prices and incomes). Here the anticipated profile is
`τ ∈ [0,1]^J`; holder `k`'s favourite for project `j` is `fav j k τ ∈ [0,1]` and its voting weight (holding) is
`w j k τ ≥ 0`, both continuous in `τ` (645 `holder_strict` + 651 `cont_of_unique`).

`Med j τ m`: `m` is a weighted median for project `j` at `τ` (at least half of the weight has favourite `≤ m` and
at least half `≥ m`). The set of such `m` is a closed interval; its graph is closed (`low_closed`, `high_closed`:
each condition is a finite union over coalitions `S` of closed conditions).

`foreseen_profile` (Kakutani, `FixedPointTheorems.kakutani`): some `τ ∈ [0,1]^J` has `Med j τ (τ j)` for EVERY `j`.
By 653 (`median_undefeated`, single-peaked values per 645), for each project no rival mixture beats `τ j` in the
holding-weighted vote, given the other projects at `τ`. So prices formed at `τ` anticipate every control vote.

Not claimed: uniqueness; robustness to joint deviations across projects (each vote is held project by project, as in
524). Continuity of favourites and holdings uses 651's conditions (verified on paper).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset

namespace ControlVotesForeseen

variable {J ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]

/-- At least half the weight has favourite at most `m`. -/
def Low (w t : ι → ℝ) (m : ℝ) : Prop := ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => t k ≤ m), w k

/-- At least half the weight has favourite at least `m`. -/
def High (w t : ι → ℝ) (m : ℝ) : Prop := ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => m ≤ t k), w k

omit [DecidableEq ι] in
lemma low_iff {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (m : ℝ) :
    Low w t m ↔ ∃ S : Finset ι, (∀ k ∈ S, t k ≤ m) ∧ ∑ k, w k ≤ 2 * ∑ k ∈ S, w k := by
  constructor
  · intro h; exact ⟨_, fun k hk => (mem_filter.1 hk).2, h⟩
  · rintro ⟨S, hS, hW⟩
    refine hW.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
      (fun k _ _ => hw k)) zero_le_two)
    exact mem_filter.2 ⟨mem_univ _, hS k hk⟩

omit [DecidableEq ι] in
lemma high_iff {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (m : ℝ) :
    High w t m ↔ ∃ S : Finset ι, (∀ k ∈ S, m ≤ t k) ∧ ∑ k, w k ≤ 2 * ∑ k ∈ S, w k := by
  constructor
  · intro h; exact ⟨_, fun k hk => (mem_filter.1 hk).2, h⟩
  · rintro ⟨S, hS, hW⟩
    refine hW.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
      (fun k _ _ => hw k)) zero_le_two)
    exact mem_filter.2 ⟨mem_univ _, hS k hk⟩

omit [DecidableEq ι] in
lemma low_mono {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {m m' : ℝ} (h : Low w t m) (hm : m ≤ m') : Low w t m' := by
  obtain ⟨S, hS, hW⟩ := (low_iff hw m).1 h
  exact (low_iff hw m').2 ⟨S, fun k hk => (hS k hk).trans hm, hW⟩

omit [DecidableEq ι] in
lemma high_mono {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {m m' : ℝ} (h : High w t m) (hm : m' ≤ m) :
    High w t m' := by
  obtain ⟨S, hS, hW⟩ := (high_iff hw m).1 h
  exact (high_iff hw m').2 ⟨S, fun k hk => hm.trans (hS k hk), hW⟩

/-- The cube of anticipated profiles. -/
def cube (J : Type*) : Set (J → ℝ) := Set.pi univ fun _ => Icc (0 : ℝ) 1

variable {fav w : J → ι → (J → ℝ) → ℝ}

/-- The median correspondence. -/
def Φ (fav w : J → ι → (J → ℝ) → ℝ) (x : cube J) : Set (J → ℝ) :=
  {m | m ∈ cube J ∧ ∀ j, Low (fun k => w j k x) (fun k => fav j k x) (m j) ∧
    High (fun k => w j k x) (fun k => fav j k x) (m j)}

omit [DecidableEq ι] in
/-- A foreseen profile of control votes. -/
theorem foreseen_profile [Nonempty ι]
    (hfav : ∀ j k, Continuous (fav j k)) (hw : ∀ j k, Continuous (w j k))
    (hw0 : ∀ j k τ, 0 ≤ w j k τ) (hI : ∀ j k τ, fav j k τ ∈ Icc (0 : ℝ) 1) :
    ∃ τ ∈ cube J, ∀ j, Low (fun k => w j k τ) (fun k => fav j k τ) (τ j) ∧
      High (fun k => w j k τ) (fun k => fav j k τ) (τ j) := by
  have hcvx : Convex ℝ (cube J) := convex_pi fun _ _ => convex_Icc 0 1
  have hcmp : IsCompact (cube J) := isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (cube J).Nonempty := ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
  -- closed graph
  have hgraph : IsClosed {z : cube J × (J → ℝ) | z.2 ∈ Φ fav w z.1} := by
    have e : {z : cube J × (J → ℝ) | z.2 ∈ Φ fav w z.1} =
        {z : cube J × (J → ℝ) | z.2 ∈ cube J} ∩
        ⋂ j, ({z : cube J × (J → ℝ) | ∃ S : Finset ι, (∀ k ∈ S, fav j k z.1 ≤ z.2 j) ∧
            ∑ k, w j k z.1 ≤ 2 * ∑ k ∈ S, w j k z.1} ∩
          {z : cube J × (J → ℝ) | ∃ S : Finset ι, (∀ k ∈ S, z.2 j ≤ fav j k z.1) ∧
            ∑ k, w j k z.1 ≤ 2 * ∑ k ∈ S, w j k z.1}) := by
      ext z
      simp only [Φ, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨hc, h⟩
        exact ⟨hc, fun j => ⟨(low_iff (hw0 j · _) _).1 (h j).1, (high_iff (hw0 j · _) _).1 (h j).2⟩⟩
      · rintro ⟨hc, h⟩
        exact ⟨hc, fun j => ⟨(low_iff (hw0 j · _) _).2 (h j).1, (high_iff (hw0 j · _) _).2 (h j).2⟩⟩
    rw [e]
    have hc1 : Continuous fun z : cube J × (J → ℝ) => (z.1 : J → ℝ) := continuous_subtype_val.comp continuous_fst
    refine (hcmp.isClosed.preimage continuous_snd).inter (isClosed_iInter fun j => ?_)
    refine IsClosed.inter ?_ ?_
    · have : {z : cube J × (J → ℝ) | ∃ S : Finset ι, (∀ k ∈ S, fav j k z.1 ≤ z.2 j) ∧
          ∑ k, w j k z.1 ≤ 2 * ∑ k ∈ S, w j k z.1} = ⋃ S : Finset ι,
          ((⋂ k ∈ S, {z : cube J × (J → ℝ) | fav j k z.1 ≤ z.2 j}) ∩
            {z | ∑ k, w j k z.1 ≤ 2 * ∑ k ∈ S, w j k z.1}) := by
        ext z; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
      rw [this]
      refine isClosed_iUnion_of_finite fun S => (isClosed_biInter fun k _ => isClosed_le
        ((hfav j k).comp hc1) ((continuous_apply j).comp continuous_snd)).inter (isClosed_le ?_ ?_)
      · exact continuous_finsetSum _ fun k _ => (hw j k).comp hc1
      · exact continuous_const.mul (continuous_finsetSum _ fun k _ => (hw j k).comp hc1)
    · have : {z : cube J × (J → ℝ) | ∃ S : Finset ι, (∀ k ∈ S, z.2 j ≤ fav j k z.1) ∧
          ∑ k, w j k z.1 ≤ 2 * ∑ k ∈ S, w j k z.1} = ⋃ S : Finset ι,
          ((⋂ k ∈ S, {z : cube J × (J → ℝ) | z.2 j ≤ fav j k z.1}) ∩
            {z | ∑ k, w j k z.1 ≤ 2 * ∑ k ∈ S, w j k z.1}) := by
        ext z; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter]
      rw [this]
      refine isClosed_iUnion_of_finite fun S => (isClosed_biInter fun k _ => isClosed_le
        ((continuous_apply j).comp continuous_snd) ((hfav j k).comp hc1)).inter (isClosed_le ?_ ?_)
      · exact continuous_finsetSum _ fun k _ => (hw j k).comp hc1
      · exact continuous_const.mul (continuous_finsetSum _ fun k _ => (hw j k).comp hc1)
  -- values: inside the cube, convex, nonempty
  have hval : ∀ x, Φ fav w x ⊆ cube J ∧ Convex ℝ (Φ fav w x) ∧ (Φ fav w x).Nonempty := by
    intro x
    refine ⟨fun m hm => hm.1, ?_, ?_⟩
    · intro m₁ h₁ m₂ h₂ a b ha hb hab
      refine ⟨hcvx h₁.1 h₂.1 ha hb hab, fun j => ⟨?_, ?_⟩⟩
      · have hmin : min (m₁ j) (m₂ j) ≤ (a • m₁ + b • m₂) j := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith [mul_le_mul_of_nonneg_left (min_le_left (m₁ j) (m₂ j)) ha,
            mul_le_mul_of_nonneg_left (min_le_right (m₁ j) (m₂ j)) hb,
            show a * min (m₁ j) (m₂ j) + b * min (m₁ j) (m₂ j) = min (m₁ j) (m₂ j) by
              rw [← add_mul, hab, one_mul]]
        rcases min_choice (m₁ j) (m₂ j) with h | h
        · exact low_mono (hw0 j · _) (h ▸ (h₁.2 j).1) (h ▸ hmin)
        · exact low_mono (hw0 j · _) (h ▸ (h₂.2 j).1) (h ▸ hmin)
      · have hmax : (a • m₁ + b • m₂) j ≤ max (m₁ j) (m₂ j) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith [mul_le_mul_of_nonneg_left (le_max_left (m₁ j) (m₂ j)) ha,
            mul_le_mul_of_nonneg_left (le_max_right (m₁ j) (m₂ j)) hb,
            show a * max (m₁ j) (m₂ j) + b * max (m₁ j) (m₂ j) = max (m₁ j) (m₂ j) by
              rw [← add_mul, hab, one_mul]]
        rcases max_choice (m₁ j) (m₂ j) with h | h
        · exact high_mono (hw0 j · _) (h ▸ (h₁.2 j).2) (h ▸ hmax)
        · exact high_mono (hw0 j · _) (h ▸ (h₂.2 j).2) (h ▸ hmax)
    · have hmed : ∀ j, ∃ i, Low (fun k => w j k x) (fun k => fav j k x) (fav j i x) ∧
          High (fun k => w j k x) (fun k => fav j k x) (fav j i x) :=
        fun j => PoolVote.weighted_median (fun k => w j k x) (fun k => fav j k x) (hw0 j · _)
      choose i hi using hmed
      exact ⟨fun j => fav j (i j) x, fun j _ => hI j (i j) x, fun j => hi j⟩
  obtain ⟨x, hx⟩ := kakutani_fixed_point (cube J) hcvx hcmp hne (Φ fav w) hgraph hval
  exact ⟨x.1, x.2, hx.2⟩

end ControlVotesForeseen

end

#print axioms ControlVotesForeseen.foreseen_profile
