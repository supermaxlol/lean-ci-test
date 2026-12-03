import DesignRule

/-! Stage 533 (draft): concave voter values give a majority winner on a grid of rates.

Stage 524 shows that each voter's expected value of the pooling rate is concave on `[0, 1]` (`VC_concave`), with
different beliefs and different CRRA. Stage 526 shows that single-peaked preferences over ordered designs have a
weighted median that no majority beats. This stage joins them.

(i) `singlePeaked_of_concave`: a concave function, read on any increasing grid inside `[0, 1]`, is single-peaked
    around its grid maximum.
(ii) `grid_favourite`: every voter has a favourite grid point.
(iii) `grid_condorcet`: with concave values, the weighted median of the grid favourites is beaten by no grid rate,
     by any majority of weight.
(iv) `uniform_grid`: the grid `i / n`, `i = 0..n`, satisfies the conditions.

Applied to 524: take `F k := VC (δ k) (π k) (y k) (y' k)` and `VC_concave`; see `CombinedGrid.lean`.

Limits: this stage compares grid rates only. The continuum statement (every rate in `[0, 1]` compared) is not
new: it is stage 494's `PoolVote.condorcet`, applied to 524 as `CombinedCycle.cundef_exists`. What this stage adds is
the link to stage 526's ordered-design rule (`DesignRule.median_undefeated`, `low`). -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ConcavePeak
open DesignRule

variable {D V : Type*} [LinearOrder D] [Fintype V]

/-- (i) Concave on `[0, 1]` and read on an increasing grid gives single-peaked preferences. -/
theorem singlePeaked_of_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) {g : D → ℝ}
    (hg : Monotone g) (hgI : ∀ d, g d ∈ Icc (0 : ℝ) 1) {p : D} (hp : ∀ d, f (g d) ≤ f (g p)) :
    SinglePeaked (fun d => f (g d)) p := by
  constructor
  · intro a b hab hbp
    have hz : g b ∈ segment ℝ (g a) (g p) := by
      rw [segment_eq_Icc (hg (hab.trans hbp))]; exact ⟨hg hab, hg hbp⟩
    have h := hf.ge_on_segment (hgI a) (hgI p) hz
    rw [min_eq_left (hp a)] at h
    exact h
  · intro a b hpb hba
    have hz : g b ∈ segment ℝ (g p) (g a) := by
      rw [segment_eq_Icc (hg (hpb.trans hba))]; exact ⟨hg hpb, hg hba⟩
    have h := hf.ge_on_segment (hgI p) (hgI a) hz
    rw [min_eq_right (hp a)] at h
    exact h

omit [LinearOrder D] in
/-- (ii) A favourite grid point exists. -/
theorem grid_favourite [Fintype D] [Nonempty D] (f : ℝ → ℝ) (g : D → ℝ) :
    ∃ p : D, ∀ d, f (g d) ≤ f (g p) := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset D) (fun d => f (g d))
    Finset.univ_nonempty
  exact ⟨p, fun d => hp d (Finset.mem_univ _)⟩

/-- (iii) Concave values: the median of grid favourites is beaten by no grid rate. -/
theorem grid_condorcet [Fintype D] [Nonempty D] {F : V → ℝ → ℝ}
    (hF : ∀ k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (F k)) {g : D → ℝ} (hg : Monotone g)
    (hgI : ∀ d, g d ∈ Icc (0 : ℝ) 1) {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∃ m : D, ∀ x : D,
      ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter (fun k => F k (g x) ≤ F k (g m)), w k := by
  choose p hp using fun k => grid_favourite (D := D) (F k) g
  refine ⟨low w p, fun x => ?_⟩
  exact median_undefeated (U := fun k d => F k (g d)) hw
    (fun k => singlePeaked_of_concave (hF k) hg hgI (hp k)) (low_median hw p) x

/-- The uniform grid `i / n`. -/
def grid (n : ℕ) (i : Fin (n + 1)) : ℝ := ((i : ℕ) : ℝ) / n

/-- (iv) The uniform grid is increasing and lies in `[0, 1]`. -/
theorem uniform_grid {n : ℕ} (hn : 0 < n) :
    Monotone (grid n) ∧ ∀ i, grid n i ∈ Icc (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) hn'.le, fun i => ⟨?_, ?_⟩⟩
  · exact div_nonneg (Nat.cast_nonneg _) hn'.le
  · rw [grid, div_le_one hn']
    exact_mod_cast Nat.lt_succ_iff.1 i.isLt

end ConcavePeak

end

#print axioms ConcavePeak.singlePeaked_of_concave
#print axioms ConcavePeak.grid_condorcet
#print axioms ConcavePeak.uniform_grid
