import ForeseenPoolCRRA

/-! Stage 653 (draft): the foreseen pooling rate of stage 652 is an undefeated choice in stage 524's own vote.

Stage 524's pool vote picks (`csel`) a rate that no rival defeats under weights `w` (`CUndef`). Stage 652 finds a
rate `τ` that is a weighted median of the favourites of households anticipating `τ`. Here:

(i)   `concave_between`: a concave value on `[0, 1]` with its peak at `t` is at least as high at `m` as at `x`
      whenever `m` lies between `t` and `x`.
(ii)  `median_undefeated`: ANY weighted median of the favourites (not only a favourite itself, as in 494's
      `condorcet`) is undefeated: for every rival `x`, the households whose favourite lies on the far side of the
      median from `x` hold at least half the weight and weakly prefer the median.
(iii) `foreseen_cundef`: hence the 652 rate satisfies `CUndef` at the incomes it induces; it is one of the choices
      524's vote may return, so with the selection rule that keeps an anticipated undefeated rate whenever there is
      one, the anticipated rate is the voted rate.

Limit: 524's `csel` is an arbitrary fixed choice among undefeated rates; when several rates are undefeated (an even
split), it may pick another. The rule above (prefer the anticipated rate among undefeated ones) closes this.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset

namespace ForeseenUndefeated

/-- (i) Between the peak and a rival, a concave value is at least the rival's value. -/
theorem concave_between {V : ℝ → ℝ} (hV : ConcaveOn ℝ (Icc (0 : ℝ) 1) V) {t m x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hpk : V x ≤ V t)
    (hm : m ∈ uIcc t x) : V x ≤ V m := by
  rcases le_total t x with h | h
  · rw [uIcc_of_le h] at hm
    have := hV.min_le_of_mem_Icc ht hx hm
    rwa [min_eq_right hpk] at this
  · rw [uIcc_of_ge h] at hm
    have := hV.min_le_of_mem_Icc hx ht hm
    rwa [min_eq_left hpk] at this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- (ii) Every weighted median of favourites is undefeated under concave values. -/
theorem median_undefeated {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {V : ι → ℝ → ℝ}
    (hV : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (V k)) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, V k x ≤ V k (t k)) {m : ℝ}
    (hlo : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => t k ≤ m), w k)
    (hhi : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => m ≤ t k), w k) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => V k x ≤ V k m), w k := by
  intro x hx
  have mono : ∀ Q : ι → Prop, [DecidablePred Q] → (∀ k, Q k → V k x ≤ V k m) →
      ∑ k ∈ univ.filter Q, w k ≤ ∑ k ∈ univ.filter (fun k => V k x ≤ V k m), w k := by
    intro Q _ hQ
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hw k)
    rw [mem_filter] at hk ⊢
    exact ⟨mem_univ _, hQ k hk.2⟩
  rcases le_total m x with hmx | hxm
  · refine hlo.trans (mul_le_mul_of_nonneg_left (mono _ fun k hk => ?_) zero_le_two)
    exact concave_between (hV k) (ht k) hx (hpk k x hx) (Set.mem_uIcc.2 (Or.inl ⟨hk, hmx⟩))
  · refine hhi.trans (mul_le_mul_of_nonneg_left (mono _ fun k hk => ?_) zero_le_two)
    exact concave_between (hV k) (ht k) hx (hpk k x hx) (Set.mem_uIcc.2 (Or.inr ⟨hxm, hk⟩))

omit [DecidableEq ι] in
/-- (iii) The foreseen rate is undefeated in 524's pool vote at the incomes it induces. -/
theorem foreseen_cundef {Sx : Type*} [Fintype Sx] {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k)
    {π y y' : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s) (hy : ∀ k s, 0 < y k s) (hy' : ∀ k s, 0 < y' k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {fav : ι → ℝ} (hfav : ∀ k, fav k ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ k, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC (δ k) (π k) (y k) (y' k) a ≤ CombinedCycle.VC (δ k) (π k) (y k) (y' k) (fav k))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hlo : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => fav k ≤ τ), w k)
    (hhi : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => τ ≤ fav k), w k) :
    CombinedCycle.CUndef δ π y y' w τ :=
  ⟨hτ, median_undefeated hw (fun k => CombinedCycle.VC_concave (hδ k) (hπ k) (hy k) (hy' k)) hfav hpk hlo hhi⟩

end ForeseenUndefeated

end

#print axioms ForeseenUndefeated.median_undefeated
#print axioms ForeseenUndefeated.foreseen_cundef
