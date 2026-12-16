/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SelfReproduction

/-!
# PhysicalReproductionExistence (Stage 1535)

TEER roadmap 1517--1616, Stage 1535: `PhysicalReproductionExistence`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `SelfReproduction.one_good_stock` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `SelfReproduction.one_good_stock`)
* `ha0_drop_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace PhysicalReproductionExistence

noncomputable section

theorem headline {a c : ℝ} (ha : a < 1) (ha0 : 0 ≤ a) (hc : 0 ≤ c) :
    c ≤ c / (1 - a) := by
  have h := SelfReproduction.one_good_stock (a := a) (c := c) ha
  have hstock : 0 ≤ c / (1 - a) := div_nonneg hc (by linarith)
  have hmul : 0 ≤ a * (c / (1 - a)) := mul_nonneg ha0 hstock
  linarith

/-- NEGATIVE: same consumption `c = 2`, with `ha0` dropped. At
`a = -1` the stock is `1`, below consumption `2`, and the headline
inequality fails. No division by zero is used. -/
theorem ha0_drop_NEGATIVE :
    (-1 : ℝ) < 1 ∧ ¬ 0 ≤ (-1 : ℝ) ∧ 0 ≤ (2 : ℝ) ∧
      ¬ (2 : ℝ) ≤ 2 / (1 - (-1)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem witness_concrete :
    (1 / 4 : ℝ) < 1 ∧ 0 ≤ (1 / 4 : ℝ) ∧ 0 ≤ (6 : ℝ) ∧
      (6 : ℝ) ≤ 6 / (1 - 1 / 4) := by
  exact ⟨by norm_num, by norm_num, by norm_num,
    headline (a := 1 / 4) (c := 6) (by norm_num) (by norm_num)
      (by norm_num)⟩

#print axioms PhysicalReproductionExistence.headline
#print axioms PhysicalReproductionExistence.ha0_drop_NEGATIVE
#print axioms PhysicalReproductionExistence.witness_concrete

end

end PhysicalReproductionExistence
