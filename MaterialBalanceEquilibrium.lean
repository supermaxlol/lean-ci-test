/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SelfReproduction

/-!
# MaterialBalanceEquilibrium (Stage 1530)

TEER roadmap 1517--1616, Stage 1530: `MaterialBalanceEquilibrium`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `SelfReproduction.one_good_stock` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `SelfReproduction.one_good_stock`)
* `ha_drop_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace MaterialBalanceEquilibrium

noncomputable section

theorem headline {a c : ℝ} (ha : a < 1) (hc : 0 < c) :
    c / (1 - a) - c = a * (c / (1 - a)) ∧ 0 < c / (1 - a) := by
  have h := SelfReproduction.one_good_stock (a := a) (c := c) ha
  exact ⟨by linarith, div_pos hc (by linarith)⟩

/-- NEGATIVE: same consumption `c = 3`, with `ha` dropped. At
`a = 2` the stock `3 / (1 - 2)` is negative, so the headline
conjunction fails. No division by zero is used. -/
theorem ha_drop_NEGATIVE :
    ¬ (2 : ℝ) < 1 ∧ 0 < (3 : ℝ) ∧
      ¬ ((3 : ℝ) / (1 - 2) - 3 = 2 * ((3 : ℝ) / (1 - 2)) ∧
        0 < (3 : ℝ) / (1 - 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem witness_concrete :
    (1 / 2 : ℝ) < 1 ∧ 0 < (3 : ℝ) ∧
      ((3 : ℝ) / (1 - 1 / 2) - 3 = 1 / 2 * ((3 : ℝ) / (1 - 1 / 2)) ∧
        0 < (3 : ℝ) / (1 - 1 / 2)) := by
  exact ⟨by norm_num, by norm_num,
    headline (a := 1 / 2) (c := 3) (by norm_num) (by norm_num)⟩

#print axioms MaterialBalanceEquilibrium.headline
#print axioms MaterialBalanceEquilibrium.ha_drop_NEGATIVE
#print axioms MaterialBalanceEquilibrium.witness_concrete

end

end MaterialBalanceEquilibrium
