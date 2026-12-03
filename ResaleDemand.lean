import FavouriteContinuity
import ResalePrice

/-! Stage 727 (draft): continuity of resale excess demand derived from household problems (717's open item).

717 proved a clearing resale price exists in `[0, q]` IF excess demand is continuous with the right boundary signs.
Here continuity is derived. Household `k` chooses a trade share `x ∈ [0, 1]` of its trade capacity `Xb k`
(`Xb k > 0`: a buyer of installed units; `Xb k < 0`: a seller of its installed units) to maximise `V k (p, x)`,
continuous in `(p, x)` and strictly concave in `x` (e.g. log of wealth affine in the trade). Other supply `sup p`
(e.g. 0) is continuous.

`resale_clears`: each household has a unique optimal share `g k p`, continuous in the price (FavouriteContinuity),
so excess demand `E p = Σ_k Xb k · g k p − sup p` is continuous, and when `E 0 ≥ 0 ≥ E q` a clearing resale price
exists in `[0, q]` (717 `clearing_exists`).
Not claimed: the boundary signs (assumed: at price 0 buyers want at least what is offered; at the new-unit price `q`
they prefer new units, so net demand for installed units is at most 0); uniqueness (needs excess demand strictly
falling in the price, a monotone-comparative-statics property not derived here).
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: closed by later stages: uniqueness given strictly rising outside supply (731); boundary signs (734) (731, 734).
-/
noncomputable section
open scoped BigOperators
open Set

namespace ResaleDemand

theorem resale_clears {ι : Type*} [Fintype ι] {V : ι → ℝ × ℝ → ℝ} (hV : ∀ k, Continuous (V k))
    (hsc : ∀ k p, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => V k (p, x))) (Xb : ι → ℝ)
    {sup : ℝ → ℝ} (hs : Continuous sup) {q : ℝ} (hq : 0 ≤ q) :
    ∃ g : ι → ℝ → ℝ, (∀ k, Continuous (g k)) ∧
      (∀ k p, g k p ∈ Icc (0 : ℝ) 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, V k (p, x) ≤ V k (p, g k p)) ∧
      (0 ≤ ∑ k, Xb k * g k 0 - sup 0 → ∑ k, Xb k * g k q - sup q ≤ 0 →
        ∃ p ∈ Icc 0 q, ∑ k, Xb k * g k p - sup p = 0) := by
  choose g hgc hg using fun k => FavouriteContinuity.favourite_continuous (hV k) (hsc k)
  refine ⟨g, hgc, hg, fun h0 hq' => ?_⟩
  have hc : Continuous fun p => ∑ k, Xb k * g k p - sup p :=
    (continuous_finset_sum _ fun k _ => continuous_const.mul (hgc k)).sub hs
  exact ResalePrice.clearing_exists (E := fun p => ∑ k, Xb k * g k p - sup p) hq hc.continuousOn h0 hq'

end ResaleDemand

end

#print axioms ResaleDemand.resale_clears
