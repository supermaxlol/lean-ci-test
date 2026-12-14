import ForeseenUndefeated
import BeliefVote

/-! Stage 658 (draft): the undefeated pooling rate is unique, so stage 524's vote returns the foreseen rate.

Stage 653 showed that 652's foreseen rate is undefeated (`CUndef`) but left a tie rule: 524's `csel` picks
arbitrarily among undefeated rates. Here:

(i)   `strict_up`: a strictly concave value peaking at `t` is strictly higher at `x` than at `m` when `m < x ≤ t`
      (and symmetrically `strict_down`).
(ii)  `undefeated_median`: with strictly concave values (645 `holder_strict`), every undefeated rate is a weighted
      median of the favourites (the converse of 653): if less than half the weight had favourite `≤ m`, the rate
      just above `m` (the least favourite above `m`) would be strictly preferred by more than half.
(iii) `median_unique`: if no coalition holds exactly half the weight (`2 Σ_S w ≠ Σ w` for every `S`; e.g. an ODD
      number of households with equal weights), the weighted median is unique.
(iv)  `csel_eq`: hence the undefeated rate is unique and 524's `csel` returns exactly the foreseen rate of 652/653.
      No tie rule is needed.

Generic: the half-weight condition fails only on a finite union of hyperplanes of weights.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset

namespace UndefeatedUnique

/-- (i) Strictly increasing towards the peak from the left. -/
theorem strict_up {V : ℝ → ℝ} (hV : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) V) {t m x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) (hpk : ∀ z ∈ Icc (0 : ℝ) 1, V z ≤ V t)
    (hmx : m < x) (hxt : x ≤ t) : V m < V x := by
  have hmt : m < t := hmx.trans_le hxt
  -- `V m < V t`
  have hlt : V m < V t := by
    have h := hV.2 hm ht hmt.ne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • m + (1 / 2 : ℝ) • t ∈ Icc (0 : ℝ) 1 := by
      simp only [smul_eq_mul]; constructor <;> linarith [hm.1, hm.2, ht.1, ht.2]
    have := hpk _ hmid
    simp only [smul_eq_mul] at h this
    linarith
  rcases hxt.lt_or_eq with hxt' | rfl
  · set θ := (t - x) / (t - m)
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : 0 < 1 - θ := by
      have : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
      linarith
    have hx : θ • m + (1 - θ) • t = x := by
      simp only [smul_eq_mul, θ]; field_simp; ring
    have h := hV.2 hm ht hmt.ne hθ0 hθ1 (by ring)
    rw [hx] at h
    simp only [smul_eq_mul] at h
    nlinarith
  · exact hlt

/-- (i') Symmetric version. -/
theorem strict_down {V : ℝ → ℝ} (hV : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) V) {t m x : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hm : m ∈ Icc (0 : ℝ) 1) (hpk : ∀ z ∈ Icc (0 : ℝ) 1, V z ≤ V t)
    (hxm : x < m) (htx : t ≤ x) : V m < V x := by
  have hV' : StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun z => V (1 - z)) := by
    have e : Icc (0 : ℝ) 1 = (fun z => 1 - z) ⁻¹' Icc 0 1 := by
      ext z; simp only [Set.mem_Icc, Set.mem_preimage]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    refine ⟨convex_Icc 0 1, fun a ha b hb hab p q hp hq hpq => ?_⟩
    have := hV.2 (show 1 - a ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ha.2], by linarith [ha.1]⟩)
      (show 1 - b ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hb.2], by linarith [hb.1]⟩)
      (fun h => hab (by linarith)) hp hq hpq
    simp only [smul_eq_mul] at this ⊢
    convert this using 2; rw [show 1 - (p * a + q * b) = p * (1 - a) + q * (1 - b) by
      have : p + q = 1 := hpq; linear_combination -this]
  have := strict_up hV' (t := 1 - t) (m := 1 - m) (x := 1 - x)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hm.2], by linarith [hm.1]⟩
    (fun z hz => by simpa using hpk (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩)
    (by linarith) (by linarith)
  simpa using this

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- (ii) Every undefeated choice is a weighted median (strict concavity). -/
theorem undefeated_median {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k) {V : ι → ℝ → ℝ}
    (hV : ∀ k, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (V k)) (ht : ∀ k, t k ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ k, ∀ x ∈ Icc (0 : ℝ) 1, V k x ≤ V k (t k)) {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1)
    (hund : ∀ x ∈ Icc (0 : ℝ) 1, ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => V k x ≤ V k m), w k) :
    ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => t k ≤ m), w k ∧
    ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => m ≤ t k), w k := by
  constructor
  · by_contra hlo
    push Not at hlo
    set U := univ.filter (fun k => m < t k)
    have hsplit : ∑ k, w k = ∑ k ∈ univ.filter (fun k => t k ≤ m), w k + ∑ k ∈ U, w k := by
      rw [← sum_filter_add_sum_filter_not univ (fun k => t k ≤ m)]
      congr 1; apply sum_congr _ (fun _ _ => rfl); ext k; simp [U, not_le]
    have hUne : U.Nonempty := by
      by_contra hU
      rw [Finset.not_nonempty_iff_eq_empty.1 hU, sum_empty] at hsplit
      have := sum_nonneg fun k (_ : k ∈ Finset.univ) => hw k
      nlinarith
    obtain ⟨i, hiU, himin⟩ := U.exists_min_image t hUne
    have hmi : m < t i := (mem_filter.1 hiU).2
    have hsub : univ.filter (fun k => V k (t i) ≤ V k m) ⊆ univ.filter (fun k => t k ≤ m) := by
      intro k hk
      simp only [mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hkm
      push Not at hkm
      have := strict_up (hV k) (ht k) hm (hpk k) hmi (himin k (mem_filter.2 ⟨Finset.mem_univ _, hkm⟩))
      linarith
    have := hund (t i) (ht i)
    have h2 := sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
    linarith
  · by_contra hhi
    push Not at hhi
    set U := univ.filter (fun k => t k < m)
    have hsplit : ∑ k, w k = ∑ k ∈ univ.filter (fun k => m ≤ t k), w k + ∑ k ∈ U, w k := by
      rw [← sum_filter_add_sum_filter_not univ (fun k => m ≤ t k)]
      congr 1; apply sum_congr _ (fun _ _ => rfl); ext k; simp [U, not_le]
    have hUne : U.Nonempty := by
      by_contra hU
      rw [Finset.not_nonempty_iff_eq_empty.1 hU, sum_empty] at hsplit
      have := sum_nonneg fun k (_ : k ∈ Finset.univ) => hw k
      nlinarith
    obtain ⟨i, hiU, himax⟩ := U.exists_max_image t hUne
    have hmi : t i < m := (mem_filter.1 hiU).2
    have hsub : univ.filter (fun k => V k (t i) ≤ V k m) ⊆ univ.filter (fun k => m ≤ t k) := by
      intro k hk
      simp only [mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_contra hkm
      push Not at hkm
      have := strict_down (hV k) (ht k) hm (hpk k) hmi (himax k (mem_filter.2 ⟨Finset.mem_univ _, hkm⟩))
      linarith
    have := hund (t i) (ht i)
    have h2 := sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
    linarith

/-- (iii) No exact half-weight coalition: the weighted median is unique. -/
theorem median_unique {w t : ι → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hhalf : ∀ S : Finset ι, 2 * ∑ k ∈ S, w k ≠ ∑ k, w k) {m₁ m₂ : ℝ}
    (h₁ : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => t k ≤ m₁), w k ∧
      ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => m₁ ≤ t k), w k)
    (h₂ : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => t k ≤ m₂), w k ∧
      ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => m₂ ≤ t k), w k) : m₁ = m₂ := by
  -- with `a < b`, the coalitions {t ≤ a} and {b ≤ t} are disjoint, forcing both to hold exactly half
  have key : ∀ a b : ℝ, a < b → ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => t k ≤ a), w k →
      ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => b ≤ t k), w k → False := by
    intro a b hab hA hB
    have hdisj : Disjoint (univ.filter (fun k => t k ≤ a)) (univ.filter (fun k => b ≤ t k)) := by
      rw [disjoint_filter]; intro k _ h1 h2; linarith
    have hunion := sum_union hdisj (f := w)
    have hle : ∑ k ∈ univ.filter (fun k => t k ≤ a) ∪ univ.filter (fun k => b ≤ t k), w k ≤ ∑ k, w k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => hw k)
    exact hhalf (univ.filter (fun k => t k ≤ a)) (by linarith)
  rcases lt_trichotomy m₁ m₂ with h | h | h
  · exact (key m₁ m₂ h h₁.1 h₂.2).elim
  · exact h
  · exact (key m₂ m₁ h h₂.1 h₁.2).elim

/-- (iv) 524's vote returns the foreseen rate: the undefeated rate is unique. -/
theorem csel_eq {Sx : Type*} [Fintype Sx] {δ : ι → ℝ} (hδ : ∀ k, -1 < δ k)
    {π y y' : ι → Sx → ℝ} (hπ : ∀ k s, 0 ≤ π k s) (hy : ∀ k s, 0 < y k s) (hy' : ∀ k s, 0 < y' k s)
    (hdiff : ∀ k, ∃ s, 0 < π k s ∧ y k s ≠ y' k s)
    {w : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hhalf : ∀ S : Finset ι, 2 * ∑ k ∈ S, w k ≠ ∑ k, w k)
    {fav : ι → ℝ} (hfav : ∀ k, fav k ∈ Icc (0 : ℝ) 1)
    (hpk : ∀ k, ∀ a ∈ Icc (0 : ℝ) 1,
      CombinedCycle.VC (δ k) (π k) (y k) (y' k) a ≤ CombinedCycle.VC (δ k) (π k) (y k) (y' k) (fav k))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hlo : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => fav k ≤ τ), w k)
    (hhi : ∑ k, w k ≤ 2 * ∑ k ∈ univ.filter (fun k => τ ≤ fav k), w k) :
    CombinedCycle.csel δ π y y' w = τ := by
  have hU : CombinedCycle.CUndef δ π y y' w τ :=
    ForeseenUndefeated.foreseen_cundef hδ hπ hy hy' hw hfav hpk hτ hlo hhi
  have hs := CombinedCycle.csel_spec ⟨τ, hU⟩
  have hmed := undefeated_median hw
    (fun k => BeliefVote.holder_strict (hδ k) (hπ k) (hy k) (hy' k) (hdiff k)) hfav hpk hs.1 hs.2
  exact median_unique hw hhalf hmed ⟨hlo, hhi⟩

end UndefeatedUnique

end

#print axioms UndefeatedUnique.undefeated_median
#print axioms UndefeatedUnique.median_unique
#print axioms UndefeatedUnique.csel_eq
