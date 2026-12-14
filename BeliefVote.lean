import FavouriteContinuity
import StrictPoolCRRA

/-! Stage 645 (draft): prices that anticipate a majority vote on design when owners DISAGREE.

Stage 514 shows that with common beliefs the vote on how a project is run is unanimous and prices anticipate it,
and leaves OPEN the case of different beliefs, where owners disagree and the outcome is a majority vote. Stages
550/554 find a foreseen median only with FIXED vote weights; with share voting the weights are the holdings, which
themselves depend on the prices, hence on the anticipated design.

Setting: one project, two designs with payoffs `D0 s`, `D1 s`; a design mixture `a ∈ [0, 1]` pays
`(1 − a) D0 s + a D1 s`. When the market anticipates mixture `τ`, prices and holdings form; holder `k` then has
state income `A k τ s` under design 0 and `B k τ s` under design 1 (outside wealth plus its holding times the payoff,
`holder_diff`), and votes with weight `w k τ ≥ 0` (its holding). Its value of mixture `a` is stage 524's
`VC δ_k (π k) (A k τ) (B k τ) a` with its OWN belief `π k` and CRRA curvature `δ_k > −1`.

(i)   `median_fixed`: for ANY continuous favourites in `[0, 1]` and ANY continuous nonnegative weights (both
      depending on `τ`), some `τ ∈ [0, 1]` is a weighted median of the favourites at `τ` under the weights at `τ`.
      (Two closed sets, "half the weight at or below" and "half at or above", cover `[0, 1]` and contain `1`
      and `0`; `[0, 1]` is connected.)
(ii)  `holder_strict`: each holder's value is strictly concave in `a` on `[0, 1]` when it holds a positive amount and
      the designs pay differently in some state it believes possible (stage 585 / 561).
(iii) `foreseen_vote`: hence, if incomes and weights move continuously with the anticipated design, there is a
      design mixture `τ` that is the holding-weighted median of the favourite mixtures of holders who anticipate `τ`.
      With strictly concave (single-peaked) values a weighted median is beaten by no mixture in a share-weighted
      majority vote (stage 494), so prices formed at `τ` anticipate the vote outcome.

So the voting fixed point of 514's open case is CLOSED. What remains is an input, taken as a hypothesis:
a family of price equilibria indexed by the anticipated mixture whose incomes and holdings are continuous in it
(existence for each fixed `τ` with different beliefs is stage 386-type; continuity in `τ` is not proved here).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace BeliefVote

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- (i) A weighted median fixed point with weights that move with the anticipated rate. -/
theorem median_fixed {f w : ι → ℝ → ℝ} (hf : ∀ k, Continuous (f k)) (hw : ∀ k, Continuous (w k))
    (hw0 : ∀ k τ, 0 ≤ w k τ) (hI : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, f k τ ∈ Icc (0 : ℝ) 1) :
    ∃ τ ∈ Icc (0 : ℝ) 1,
      ∑ k, w k τ ≤ 2 * ∑ k ∈ univ.filter (fun k => f k τ ≤ τ), w k τ ∧
      ∑ k, w k τ ≤ 2 * ∑ k ∈ univ.filter (fun k => τ ≤ f k τ), w k τ := by
  set Lo : Set ℝ := ⋃ S : Finset ι, ({τ | ∀ k ∈ S, f k τ ≤ τ} ∩ {τ | ∑ k, w k τ ≤ 2 * ∑ k ∈ S, w k τ})
    with hLo
  set Hi : Set ℝ := ⋃ S : Finset ι, ({τ | ∀ k ∈ S, τ ≤ f k τ} ∩ {τ | ∑ k, w k τ ≤ 2 * ∑ k ∈ S, w k τ})
    with hHi
  have hsumc : Continuous fun τ => ∑ k, w k τ := continuous_finsetSum _ fun k _ => hw k
  have hSc : ∀ S : Finset ι, IsClosed {τ : ℝ | ∑ k, w k τ ≤ 2 * ∑ k ∈ S, w k τ} := fun S =>
    isClosed_le hsumc (continuous_const.mul (continuous_finsetSum _ fun k _ => hw k))
  have hLoc : IsClosed Lo := by
    refine isClosed_iUnion_of_finite fun S => IsClosed.inter ?_ (hSc S)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le (hf k) continuous_id
  have hHic : IsClosed Hi := by
    refine isClosed_iUnion_of_finite fun S => IsClosed.inter ?_ (hSc S)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le continuous_id (hf k)
  have hcover : Icc (0 : ℝ) 1 ⊆ Lo ∪ Hi := by
    intro τ _
    set S1 := univ.filter (fun k => f k τ ≤ τ)
    set S2 := univ.filter (fun k => τ ≤ f k τ)
    have hsplit := sum_filter_add_sum_filter_not univ (fun k => f k τ ≤ τ) (fun k => w k τ)
    have hnot : ∑ k ∈ univ.filter (fun k => ¬ f k τ ≤ τ), w k τ ≤ ∑ k ∈ S2, w k τ := by
      refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hw0 k τ
      simp only [mem_filter, not_le] at hk ⊢
      exact mem_filter.2 ⟨mem_univ _, hk.2.le⟩
    by_cases h1 : ∑ k, w k τ ≤ 2 * ∑ k ∈ S1, w k τ
    · left
      exact mem_iUnion.2 ⟨S1, fun k hk => (mem_filter.1 hk).2, h1⟩
    · right
      refine mem_iUnion.2 ⟨S2, fun k hk => (mem_filter.1 hk).2, ?_⟩
      show ∑ k, w k τ ≤ 2 * ∑ k ∈ S2, w k τ
      linarith
  have h1 : (Icc (0 : ℝ) 1 ∩ Lo).Nonempty :=
    ⟨1, right_mem_Icc.2 zero_le_one, mem_iUnion.2 ⟨Finset.univ, fun k _ => (hI k 1 (right_mem_Icc.2 zero_le_one)).2,
      show ∑ k, w k 1 ≤ 2 * ∑ k ∈ Finset.univ, w k 1 by
        have := sum_nonneg fun k (_ : k ∈ Finset.univ) => hw0 k 1; linarith⟩⟩
  have h0 : (Icc (0 : ℝ) 1 ∩ Hi).Nonempty :=
    ⟨0, left_mem_Icc.2 zero_le_one, mem_iUnion.2 ⟨Finset.univ, fun k _ => (hI k 0 (left_mem_Icc.2 zero_le_one)).1,
      show ∑ k, w k 0 ≤ 2 * ∑ k ∈ Finset.univ, w k 0 by
        have := sum_nonneg fun k (_ : k ∈ Finset.univ) => hw0 k 0; linarith⟩⟩
  obtain ⟨τ, hτ, hτL, hτH⟩ :=
    isPreconnected_closed_iff.1 isPreconnected_Icc Lo Hi hLoc hHic hcover h1 h0
  obtain ⟨S, hS, hSw⟩ := mem_iUnion.1 hτL
  obtain ⟨S', hS', hS'w⟩ := mem_iUnion.1 hτH
  refine ⟨τ, hτ, hSw.trans ?_, hS'w.trans ?_⟩
  · refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
      fun k _ _ => hw0 k τ) zero_le_two
    exact mem_filter.2 ⟨mem_univ k, hS k hk⟩
  · refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
      fun k _ _ => hw0 k τ) zero_le_two
    exact mem_filter.2 ⟨mem_univ k, hS' k hk⟩

variable {Sx : Type*} [Fintype Sx]

/-- A positive holding turns different design payoffs into different incomes. -/
theorem holder_diff {o x d0 d1 : ℝ} (hx : 0 < x) (hd : d0 ≠ d1) : o + x * d0 ≠ o + x * d1 := by
  intro h
  exact hd (mul_left_cancel₀ hx.ne' (add_left_cancel h))

/-- (ii) Each holder's value of the design mixture is strictly concave, for its own belief and curvature. -/
theorem holder_strict {δ : ℝ} (hδ : -1 < δ) {π A B : Sx → ℝ} (hπ : ∀ s, 0 ≤ π s) (hA : ∀ s, 0 < A s)
    (hB : ∀ s, 0 < B s) (hdiff : ∃ s, 0 < π s ∧ A s ≠ B s) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (CombinedCycle.VC δ π A B) :=
  StrictPoolCRRA.vc_strict_crra hδ hπ hA hB hdiff

/-- Clamp to `[0, 1]`. -/
def cl (a : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one a : ℝ)

lemma cl_cont : Continuous cl := continuous_subtype_val.comp continuous_projIcc

lemma cl_mem (a : ℝ) : cl a ∈ Icc (0 : ℝ) 1 := (Set.projIcc (0 : ℝ) 1 zero_le_one a).2

lemma cl_of_mem {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : cl a = a := by
  unfold cl; rw [Set.projIcc_of_mem _ ha]

lemma ut_contOn (δ : ℝ) : ContinuousOn (CombinedCycle.ut δ) (Ioi 0) := by
  unfold CombinedCycle.ut CrraOverlap.pw
  split_ifs
  · exact Real.continuousOn_log.mono fun x hx => ne_of_gt hx
  · refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)))

/-- The clamped value, continuous on `ℝ × ℝ`. -/
def V (δ : ℝ) (π : Sx → ℝ) (A B : ℝ → Sx → ℝ) (p : ℝ × ℝ) : ℝ :=
  CombinedCycle.VC δ π (A (cl p.1)) (B (cl p.1)) (cl p.2)

lemma V_cont {δ : ℝ} {π : Sx → ℝ} {A B : ℝ → Sx → ℝ} (hAc : ∀ s, Continuous fun τ => A τ s)
    (hBc : ∀ s, Continuous fun τ => B τ s) (hA : ∀ τ s, 0 < A τ s) (hB : ∀ τ s, 0 < B τ s) :
    Continuous (V δ π A B) := by
  unfold V CombinedCycle.VC
  refine continuous_finsetSum _ fun s _ => continuous_const.mul ?_
  refine (ut_contOn δ).comp_continuous ?_ fun p => ?_
  · unfold PoolVote.after
    have h1 := (hAc s).comp (cl_cont.comp (continuous_fst : Continuous fun p : ℝ × ℝ => p.1))
    have h2 := (hBc s).comp (cl_cont.comp (continuous_fst : Continuous fun p : ℝ × ℝ => p.1))
    have h3 := cl_cont.comp ((continuous_snd : Continuous fun p : ℝ × ℝ => p.2))
    exact ((continuous_const.sub h3).mul h1).add (h3.mul h2)
  · have hm := cl_mem p.2
    unfold PoolVote.after
    show 0 < (1 - cl p.2) * A (cl p.1) s + cl p.2 * B (cl p.1) s
    rcases eq_or_lt_of_le hm.1 with h | h
    · rw [← h]; simpa using hA (cl p.1) s
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hm.2]) (hA _ s).le) (mul_pos h (hB _ s))

omit [DecidableEq ι] in
/-- (iii) A foreseen holding-weighted majority design exists when owners disagree. -/
theorem foreseen_vote {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k) {π : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s)
    {A B : ι → ℝ → Sx → ℝ} (hAc : ∀ k s, Continuous fun τ => A k τ s)
    (hBc : ∀ k s, Continuous fun τ => B k τ s) (hA : ∀ k τ s, 0 < A k τ s) (hB : ∀ k τ s, 0 < B k τ s)
    (hdiff : ∀ k τ, ∃ s, 0 < π k s ∧ A k τ s ≠ B k τ s)
    {w : ι → ℝ → ℝ} (hw : ∀ k, Continuous (w k)) (hw0 : ∀ k τ, 0 ≤ w k τ) :
    ∃ fav : ι → ℝ → ℝ, (∀ k τ, fav k τ ∈ Icc (0 : ℝ) 1 ∧ ∀ a ∈ Icc (0 : ℝ) 1,
        CombinedCycle.VC (δ k) (π k) (A k (cl τ)) (B k (cl τ)) a
          ≤ CombinedCycle.VC (δ k) (π k) (A k (cl τ)) (B k (cl τ)) (fav k τ)) ∧
      ∃ τ ∈ Icc (0 : ℝ) 1,
        ∑ k, w k τ ≤ 2 * ∑ k ∈ univ.filter (fun k => fav k τ ≤ τ), w k τ ∧
        ∑ k, w k τ ≤ 2 * ∑ k ∈ univ.filter (fun k => τ ≤ fav k τ), w k τ := by
  have hsc : ∀ k τ, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun a => V (δ k) (π k) (A k) (B k) (τ, a)) := by
    intro k τ
    refine (holder_strict (hδ k) (hπ k) (hA k (cl τ)) (hB k (cl τ)) (hdiff k (cl τ))).congr fun a ha => ?_
    show _ = CombinedCycle.VC (δ k) (π k) (A k (cl τ)) (B k (cl τ)) (cl a)
    rw [cl_of_mem ha]
  choose fav hfc hfav using fun k =>
    FavouriteContinuity.favourite_continuous (V_cont (hAc k) (hBc k) (hA k) (hB k)) (hsc k)
  refine ⟨fav, fun k τ => ⟨(hfav k τ).1, fun a ha => ?_⟩, ?_⟩
  · have := (hfav k τ).2 a ha
    simp only [V, cl_of_mem ha, cl_of_mem (hfav k τ).1] at this
    exact this
  · exact median_fixed hfc hw hw0 fun k τ _ => (hfav k τ).1

end BeliefVote

end

#print axioms BeliefVote.median_fixed
#print axioms BeliefVote.holder_strict
#print axioms BeliefVote.foreseen_vote
