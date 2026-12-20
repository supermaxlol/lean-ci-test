/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TransitionOptimal

/-!
# Resources with partial depreciation are concave in capital (Stage 979)

With depreciation `0 ≤ δ`, capital `K` yields the resources `f(K) = A K^α + (1 - δ) K` for
consumption and next period's capital: `c_t + K_{t+1} = f(K_t)`, that is
`K_{t+1} = (1-δ)K_t + I_t` with investment `I_t = A K_t^α - c_t`.

* `fK_concave`: `f(a) ≤ f(b) + R(b)(a - b)` for `a, b > 0`, where `R(b) = 1 - δ + α A b^(α-1)`
  is the gross return of Stage 937. So `R` is the slope of `f`, and `f` lies below each tangent.
* `fK_pos`: `f(K) > 0` for `K > 0` and `δ ≤ 1`.

This is the only property of technology that Stage 980 uses.

**Not claimed here.** Existence of an optimal path from an arbitrary start.
-/

noncomputable section

namespace RamseyConcave
open ModifiedGoldenRule DepreciationGolden TransitionOptimal

def fK (α A δ K : ℝ) : ℝ := A * K ^ α + (1 - δ) * K

theorem fK_concave (α A δ a b : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (ha : 0 < a)
    (hb : 0 < b) : fK α A δ a ≤ fK α A δ b + rgross α A δ b * (a - b) := by
  have h := mul_le_mul_of_nonneg_left (rpow_concave a b α ha hb hα.le hα1.le) hA.le
  have e : fK α A δ b + rgross α A δ b * (a - b) - fK α A δ a =
      A * (b ^ α + α * b ^ (α - 1) * (a - b)) - A * a ^ α := by
    unfold fK rgross mpk; ring
  linarith

theorem fK_pos (α A δ K : ℝ) (hA : 0 < A) (hδ1 : δ ≤ 1) (hK : 0 < K) : 0 < fK α A δ K := by
  unfold fK
  have h1 := mul_pos hA (Real.rpow_pos_of_pos hK α)
  have h2 : 0 ≤ (1 - δ) * K := mul_nonneg (by linarith) hK.le
  linarith

/-- Connect witness (Stage 979): `fK_concave` and `fK_pos` at `α = 1 / 2`,
`A = 1`, `δ = 0`, `a = 4`, `b = 1`: resources at `4` lie below the tangent
at `1`, and resources at `4` are positive. -/
theorem witness_fK_concave :
    fK (1 / 2) 1 0 4 ≤ fK (1 / 2) 1 0 1 + rgross (1 / 2) 1 0 1 * (4 - 1) ∧
      0 < fK (1 / 2) 1 0 4 := by
  exact ⟨fK_concave _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    fK_pos _ _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩

/-- Connect NEGATIVE (Stage 979): dropping the named hypothesis `hα1`
(`α < 1`) in the same model breaks `fK_concave`: at `α = 2` resources are
convex, `fK 2 = 6` lies strictly above the tangent value `5` at `b = 1`. -/
theorem fK_concave_NEGATIVE :
    ¬ fK 2 1 0 2 ≤ fK 2 1 0 1 + rgross 2 1 0 1 * (2 - 1) := by
  norm_num [fK, DepreciationGolden.rgross, ModifiedGoldenRule.mpk]

end RamseyConcave

#print axioms RamseyConcave.fK_concave
#print axioms RamseyConcave.fK_pos
#print axioms RamseyConcave.witness_fK_concave
#print axioms RamseyConcave.fK_concave_NEGATIVE
