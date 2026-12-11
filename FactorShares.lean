/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ProductionHolder
import WageGrant
import DepreciationGolden

/-!
# How output is split between the holder and the others (Stage 928)

In the stationary state of Stages 917 and 921 (no depreciation), the capital holder consumes its
capital income `(R* - 1) K*` plus a wage share, and every other household consumes a wage share.
This stage computes the split.

* `capital_income`: `mpk(K) K = α A K^α`. Capital income is the fraction `α` of output.
* `holder_share`: with `n` equal wage shares, the holder consumes the fraction
  `α + (1 - α) / n` of output.
* `other_share`: every other household consumes `(1 - α) / n`.
* `holder_ratio`: the holder consumes `1 + α n / (1 - α)` times what any other household does.
* `capital_income_d`: with depreciation, capital income net of wear is `α Y - δ K`.

So the gap between the holder and the others is set by the technology `α` and the number of
households `n`. Patience decides who holds the capital. It does not change the size of the gap
in the stationary state.

**Not claimed here.** Welfare comparisons across households with different patience.
-/

noncomputable section

namespace FactorShares
open ModifiedGoldenRule ProductionHolder WageGrant DepreciationGolden

theorem capital_income (α A K : ℝ) (hK : 0 < K) : mpk α A K * K = α * (A * K ^ α) := by
  have := euler_exhaust α A K hK
  unfold wage at this
  linear_combination this

theorem holder_income (α A b : ℝ) (hα : 0 < α) (hA : 0 < A) (hb : 0 < b) (hb1 : b < 1) :
    (rstar α A b - 1) * kstar α A b = α * (A * kstar α A b ^ α) := by
  have := capital_income α A (kstar α A b) (kstar_pos α A b hα hA hb hb1)
  unfold rstar
  linear_combination this

theorem holder_share (α A b n : ℝ) (hα : 0 < α) (hA : 0 < A) (hb : 0 < b) (hb1 : b < 1)
    (hn : 0 < n) :
    ((rstar α A b - 1) * kstar α A b + wage α A (kstar α A b) / n) /
        (A * kstar α A b ^ α) = α + (1 - α) / n := by
  have hK := kstar_pos α A b hα hA hb hb1
  have hp : 0 < kstar α A b ^ α := Real.rpow_pos_of_pos hK α
  rw [holder_income α A b hα hA hb hb1]
  unfold wage
  field_simp
  ring

theorem other_share (α A b n : ℝ) (hα : 0 < α) (hA : 0 < A) (hb : 0 < b) (hb1 : b < 1)
    (hn : 0 < n) :
    (wage α A (kstar α A b) / n) / (A * kstar α A b ^ α) = (1 - α) / n := by
  have hK := kstar_pos α A b hα hA hb hb1
  have hp : 0 < kstar α A b ^ α := Real.rpow_pos_of_pos hK α
  unfold wage
  field_simp

theorem holder_ratio (α A b n : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hb : 0 < b)
    (hb1 : b < 1) (hn : 0 < n) :
    ((rstar α A b - 1) * kstar α A b + wage α A (kstar α A b) / n) /
        (wage α A (kstar α A b) / n) = 1 + α * n / (1 - α) := by
  have hK := kstar_pos α A b hα hA hb hb1
  have hp : 0 < kstar α A b ^ α := Real.rpow_pos_of_pos hK α
  have h1 : (1 - α) ≠ 0 := by linarith
  rw [holder_income α A b hα hA hb hb1]
  unfold wage
  field_simp
  ring

theorem capital_income_d (α A δ K : ℝ) (hK : 0 < K) :
    (rgross α A δ K - 1) * K = α * (A * K ^ α) - δ * K := by
  have := capital_income α A K hK
  unfold rgross
  linear_combination this

end FactorShares

#print axioms FactorShares.capital_income
#print axioms FactorShares.holder_income
#print axioms FactorShares.holder_share
#print axioms FactorShares.other_share
#print axioms FactorShares.holder_ratio
#print axioms FactorShares.capital_income_d
