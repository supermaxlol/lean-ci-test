/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstitutionComparison

/-!
# Nested kernel geometry (Stage 1484)

Full Formula roadmap 1467--1516, Stage 1484: `NestedKernelGeometry`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `crossoverGap`
* `gap_pos_above_crossover`
* `gap_neg_below_crossover`
* `gap_zero_at_crossover`
* `below_crossover_nested_loses_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the crossover point, the global-share parameter and the gap slope.
**Derived:** the crossover gap, its sign on each side, and the NEGATIVE.

**Built on.** `ConstitutionComparison`: `ownership_vs_debt`, `no_dominance`. This stage states the nested-versus-flat crossover gap at a stated crossover point; no constitution is redefined.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
imported here.

**Not claimed.** No claim that the stated crossover is the empirical one, or that nesting always wins. Witness numbers are stated
numbers, not measurements.
-/

namespace NestedKernelGeometry

noncomputable section

def crossoverGap (crossover : ℝ) (share : ℝ) (slope : ℝ) : ℝ :=
  slope * (share - crossover)

theorem gap_pos_above_crossover (crossover : ℝ) (share : ℝ)
    (slope : ℝ) (h1 : 0 < slope) (h2 : crossover < share) :
    0 < crossoverGap crossover share slope := by
  unfold crossoverGap
  exact mul_pos h1 (by linarith)

theorem gap_neg_below_crossover (crossover : ℝ) (share : ℝ)
    (slope : ℝ) (h1 : 0 < slope) (h2 : share < crossover) :
    crossoverGap crossover share slope < 0 := by
  unfold crossoverGap
  exact mul_neg_of_pos_of_neg h1 (by linarith)

theorem gap_zero_at_crossover (crossover : ℝ) (slope : ℝ) :
    crossoverGap crossover crossover slope = 0 := by
  unfold crossoverGap; ring

/-- NEGATIVE: below the crossover the nested gap is negative although
the slope is positive. -/
theorem below_crossover_nested_loses_NEGATIVE :
    crossoverGap (1 / 5) (1 / 10) 2 = -1 / 5 ∧
    crossoverGap (1 / 5) (1 / 10) 2 < 0 := by
  unfold crossoverGap; norm_num

theorem headline (crossover : ℝ) (share : ℝ) (slope : ℝ)
    (h1 : 0 < slope) (h2 : crossover < share) :
    0 < crossoverGap crossover share slope ∧
    crossoverGap crossover crossover slope = 0 :=
  ⟨gap_pos_above_crossover crossover share slope h1 h2,
   gap_zero_at_crossover crossover slope⟩

theorem witness_concrete : crossoverGap (1 / 5) (2 / 5) 5 = 1 := by
  unfold crossoverGap; norm_num

/-- Cited landed leg, whole: `ConstitutionComparison.ownership_vs_debt`. -/
theorem cited_leg {Y : ℕ → ℝ} {a : ℕ → ℝ} {P : ℕ → ℝ}
    (hY : ∀ k : ℕ, 0 ≤ Y k) (ha : ∀ k : ℕ, 0 < a k)
    (ha1 : ∀ k : ℕ, a k ≤ 1) (hY0 : 0 < Y 0) {k : ℕ}
    (hk : Y k + DebtCascade.pD Y P k < P k) :
    (∀ n : ℕ, DebtCascade.pO Y a n ≤ ∑ j ∈ Finset.range n, Y j) ∧
    (∀ n : ℕ, 0 < DebtCascade.pO Y a (n + 1)) ∧
    DebtCascade.pD Y P (k + 1) < P k :=
  ConstitutionComparison.ownership_vs_debt hY ha ha1 hY0 hk

#print axioms NestedKernelGeometry.crossoverGap
#print axioms NestedKernelGeometry.gap_pos_above_crossover
#print axioms NestedKernelGeometry.gap_neg_below_crossover
#print axioms NestedKernelGeometry.gap_zero_at_crossover
#print axioms NestedKernelGeometry.below_crossover_nested_loses_NEGATIVE
#print axioms NestedKernelGeometry.headline
#print axioms NestedKernelGeometry.witness_concrete
#print axioms NestedKernelGeometry.cited_leg

end

end NestedKernelGeometry
