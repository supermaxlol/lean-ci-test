import CombinedCycle
import ConcavePeak

/-! Stage 533b (draft): stage 533 applied to stage 524's voters.

(i) `vc_grid_condorcet`: with stage 524's expected values `VC` (different beliefs, different CRRA with `δ > -1`,
    positive payoffs), the weighted median of grid favourites is beaten by no grid rate.

Limits: as in 533, only grid rates are compared here; the continuum version is `CombinedCycle.cundef_exists`. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace CombinedGrid
open CombinedCycle ConcavePeak

variable {D Sx Hh : Type*} [LinearOrder D] [Fintype D] [Nonempty D] [Fintype Sx] [Fintype Hh]

theorem vc_grid_condorcet {δ : Hh → ℝ} (hδ : ∀ h, -1 < δ h) {π y y' : Hh → Sx → ℝ}
    (hπ : ∀ h s, 0 ≤ π h s) (hy : ∀ h s, 0 < y h s) (hy' : ∀ h s, 0 < y' h s) {w : Hh → ℝ}
    (hw : ∀ h, 0 ≤ w h) {g : D → ℝ} (hg : Monotone g) (hgI : ∀ d, g d ∈ Icc (0 : ℝ) 1) :
    ∃ m : D, ∀ x : D, ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
      (fun k => VC (δ k) (π k) (y k) (y' k) (g x) ≤ VC (δ k) (π k) (y k) (y' k) (g m)), w k :=
  grid_condorcet (F := fun k => VC (δ k) (π k) (y k) (y' k))
    (fun k => VC_concave (hδ k) (hπ k) (hy k) (hy' k)) hg hgI hw

end CombinedGrid

end

#print axioms CombinedGrid.vc_grid_condorcet
