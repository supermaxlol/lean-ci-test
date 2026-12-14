import UndefeatedUnique
import ForeseenFixed

/-! Stage 667 (draft): the exact-half tie in stage 524's pool vote, with a fixed tie rule (658's open item).

658 showed that, generically (no coalition holding exactly half the weight), 524's vote has a unique undefeated rate
and returns the foreseen rate. At the knife edge the undefeated rates form an interval and 653 used the rule "keep
the anticipated rate", which refers to anticipations. Here the tie rule is FIXED and anticipation-free:
"take the lowest undefeated rate" (`cselLow`).

(i)   `lmed_least`: if at least half the weight has favourite at or below `m`, then `lmed ≤ m` (550's lower median).
(ii)  `lowest_undefeated`: with strictly concave values (645 `holder_strict`), the undefeated rates have a least
      element and it is the lower weighted median `lmed` of the favourites, for ANY nonnegative weights, ties
      included (653: `lmed` is undefeated; 658: every undefeated rate is a median, hence `≥ lmed` by (i)).
(iii) `cselLow_eq`: so `cselLow = lmed w fav`.
(iv)  `foreseen_low`: with favourites continuous in the anticipated rate (550's hypothesis, 554/651), some anticipated
      rate `τ` satisfies `cselLow = τ` at the incomes it induces: the fixed tie rule returns the foreseen rate, ties
      included.

So 653's anticipation-dependent tie rule is not needed: the anticipation-free rule "lowest undefeated rate" gives a
foreseen rate for every weight vector. Any other fixed rule that picks a continuous selection works the same way;
the "highest undefeated rate" (upper median) is symmetric. Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset
open scoped Classical

namespace TieRule
open ForeseenFixed UndefeatedUnique

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
/-- (i) The lower median is at or below every rate that half the weight weakly undercuts. -/
theorem lmed_least {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k) {m : ℝ}
    (hm : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => t k ≤ m), w k) : lmed w t ≤ m := by
  set S := univ.filter (fun k => t k ≤ m)
  have hS : S ∈ big w := mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hm⟩)
  have hne := big_ne hw hW hS
  have hle : lmed w t ≤ top t S := inf'_le (top t) hS
  rw [top, dite_eq_left hne] at hle
  exact hle.trans (sup'_le hne t fun k hk => (mem_filter.1 hk).2)

/-- The anticipation-free tie rule: the lowest undefeated rate. -/
def cselLow {Sx : Type*} [Fintype Sx] (δ : ι → ℝ) (π y y' : ι → Sx → ℝ) (w : ι → ℝ) : ℝ :=
  sInf {m | CombinedCycle.CUndef δ π y y' w m}

variable {Sx : Type*} [Fintype Sx]

omit [Nonempty ι] in
/-- (ii) The least undefeated rate is the lower weighted median, ties included. -/
theorem lowest_undefeated {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k)
    {π y y' : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s) (hy : ∀ k s, 0 < y k s) (hy' : ∀ k s, 0 < y' k s)
    (hdiff : ∀ k, ∃ s, 0 < π k s ∧ y k s ≠ y' k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k)
    {fav : ι → ℝ} (hfav : ∀ k, fav k ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ k, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC (δ k) (π k) (y k) (y' k) a ≤ CombinedCycle.VC (δ k) (π k) (y k) (y' k) (fav k)) :
    IsLeast {m | CombinedCycle.CUndef δ π y y' w m} (lmed w fav) := by
  have hmI : lmed w fav ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨i, hi⟩ := lmed_mem hw hW fav
    rw [hi]; exact hfav i
  refine ⟨ForeseenUndefeated.foreseen_cundef hδ hπ hy hy' hw hfav hpk hmI (lmed_lower hw hW fav)
    (lmed_upper hw hW fav), fun m hm => ?_⟩
  have hmed := undefeated_median hw
    (fun k => BeliefVote.holder_strict (hδ k) (hπ k) (hy k) (hy' k) (hdiff k)) hfav hpk hm.1 hm.2
  exact lmed_least hw hW hmed.1

omit [Nonempty ι] in
/-- (iii) The tie rule returns the lower median. -/
theorem cselLow_eq {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k)
    {π y y' : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s) (hy : ∀ k s, 0 < y k s) (hy' : ∀ k s, 0 < y' k s)
    (hdiff : ∀ k, ∃ s, 0 < π k s ∧ y k s ≠ y' k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k)
    {fav : ι → ℝ} (hfav : ∀ k, fav k ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ k, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC (δ k) (π k) (y k) (y' k) a ≤ CombinedCycle.VC (δ k) (π k) (y k) (y' k) (fav k)) :
    cselLow δ π y y' w = lmed w fav :=
  (lowest_undefeated hδ hπ hy hy' hdiff hw hW hfav hpk).csInf_eq

omit [Nonempty ι] in
/-- (iv) The fixed tie rule returns a foreseen rate, ties included. Incomes `Y τ`, `Y' τ` and favourites `f k τ`
are those induced by the anticipated rate `τ`. -/
theorem foreseen_low {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s)
    {Y Y' : ℝ → ι → Sx → ℝ} (hY : ∀ τ k s, 0 < Y τ k s) (hY' : ∀ τ k s, 0 < Y' τ k s)
    (hdiff : ∀ τ k, ∃ s, 0 < π k s ∧ Y τ k s ≠ Y' τ k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hW : 0 < ∑ k, w k)
    {f : ι → ℝ → ℝ} (hf : ∀ k, ContinuousOn (f k) (Icc 0 1)) (hI : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, f k τ ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ k, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC (δ k) (π k) (Y τ k) (Y' τ k) a ≤ CombinedCycle.VC (δ k) (π k) (Y τ k) (Y' τ k) (f k τ)) :
    ∃ τ ∈ Icc (0 : ℝ) 1, cselLow δ π (Y τ) (Y' τ) w = τ := by
  obtain ⟨τ, hτ, hfix, -, -⟩ := foreseen_fixed hw hW hf hI
  refine ⟨τ, hτ, ?_⟩
  rw [cselLow_eq hδ hπ (hY τ) (hY' τ) (hdiff τ) hw hW (fun k => hI k τ hτ) (hpk τ hτ), hfix]

end TieRule

end

#print axioms TieRule.lowest_undefeated
#print axioms TieRule.cselLow_eq
#print axioms TieRule.foreseen_low
