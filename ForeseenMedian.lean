import ConcavePeak
import ForeseenRate

/-! Stage 534 (draft): a foreseen majority rate.

Stage 525 finds a foreseen rate (the rate everyone anticipates is the rate the vote picks) when the vote map is
continuous or increasing. Stage 533 gives a majority winner on a grid. Here voters' values depend on the anticipated
rate `r`, and we ask for `r` equal to the winner.

(i) `fav_mono`: if a voter's value has strictly increasing differences in (anticipated rate, chosen design), every
    favourite rises weakly with the anticipated rate. This is the condition in a checkable form.
(ii) `foreseen_median`: if every favourite rises weakly with `r`, some `r` equals the lower median grid rate, and that
     median is a weighted median of favourites at `r`.
(iii) `foreseen_undefeated`: with concave values as well, that foreseen rate is beaten by no grid rate.

Status: proved under the increasing-favourites condition. That condition can FAIL for stage 524's values: stage 542
(`ForeseenCounter`) gives a two-household counterexample with common beliefs and log utility; stage 550
(`ForeseenFixed`) uses continuity of favourites instead. -/
noncomputable section
open scoped BigOperators
open scoped Classical
open Set

namespace ForeseenMedian
open DesignRule ConcavePeak

variable {D V : Type*} [LinearOrder D] [Fintype V]

/-- (i) Strictly increasing differences give increasing favourites. -/
theorem fav_mono {F : ℝ → D → ℝ}
    (hID : ∀ r r', r < r' → ∀ x y : D, x < y → F r' x - F r x < F r' y - F r y)
    {p : ℝ → D} (hp : ∀ r d, F r d ≤ F r (p r)) : Monotone p := by
  intro r r' hrr
  rcases hrr.lt_or_eq with h | h
  · by_contra hc
    have hlt : p r' < p r := not_le.1 hc
    have a := hID r r' h (p r') (p r) hlt
    have b := hp r (p r')
    have c := hp r' (p r)
    linarith
  · rw [h]

/-- (ii) Increasing favourites give a foreseen median rate. -/
theorem foreseen_median [Fintype D] [Nonempty D] {w : V → ℝ} (hw : ∀ k, 0 ≤ w k) {g : D → ℝ}
    (hg : Monotone g) (hgI : ∀ d, g d ∈ Icc (0 : ℝ) 1) {p : ℝ → V → D}
    (hp : ∀ k, MonotoneOn (fun r => p r k) (Icc 0 1)) :
    ∃ r ∈ Icc (0 : ℝ) 1, g (low w (p r)) = r ∧ Median w (p r) (low w (p r)) := by
  obtain ⟨r, hr, hfix⟩ := ForeseenRate.fixed_of_monotone (V := fun r => g (low w (p r)))
    (fun a ha b hb hab => hg (low_mono hw fun k => hp k ha hb hab)) (fun x _ => hgI _)
  exact ⟨r, hr, hfix, low_median hw (p r)⟩

/-- (iii) With concave values, the foreseen rate is beaten by no grid rate. -/
theorem foreseen_undefeated [Fintype D] [Nonempty D] {w : V → ℝ} (hw : ∀ k, 0 ≤ w k)
    {g : D → ℝ} (hg : Monotone g) (hgI : ∀ d, g d ∈ Icc (0 : ℝ) 1) {F : ℝ → V → ℝ → ℝ}
    (hF : ∀ r k, ConcaveOn ℝ (Icc (0 : ℝ) 1) (F r k)) {p : ℝ → V → D}
    (hfav : ∀ r k d, F r k (g d) ≤ F r k (g (p r k)))
    (hp : ∀ k, MonotoneOn (fun r => p r k) (Icc 0 1)) :
    ∃ r ∈ Icc (0 : ℝ) 1, g (low w (p r)) = r ∧ ∀ x : D, ∑ k, w k ≤
      2 * ∑ k ∈ Finset.univ.filter (fun k => F r k (g x) ≤ F r k (g (low w (p r)))), w k := by
  obtain ⟨r, hr, hfix, hmed⟩ := foreseen_median hw hg hgI hp
  exact ⟨r, hr, hfix, fun x => median_undefeated (U := fun k d => F r k (g d)) hw
    (fun k => singlePeaked_of_concave (hF r k) hg hgI (hfav r k)) hmed x⟩

end ForeseenMedian

end

#print axioms ForeseenMedian.fav_mono
#print axioms ForeseenMedian.foreseen_median
#print axioms ForeseenMedian.foreseen_undefeated
