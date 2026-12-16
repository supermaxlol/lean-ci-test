/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HawkinsSimon

/-!
# InputOutputRequirementMatrix (Stage 1528)

TEER roadmap 1517--1616, Stage 1528: `InputOutputRequirementMatrix`. Separate draft, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `HawkinsSimon.productive_iff_solution` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `HawkinsSimon.productive_iff_solution`)
* `positive_ne_zero_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace InputOutputRequirementMatrix

noncomputable section

theorem headline {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA0 : ∀ i j, 0 ≤ A i j)
    (hprod : HawkinsSimon.Productive A) :
    ∃ c x : n → ℝ, (∀ i, 0 < c i) ∧ (∀ i, 0 ≤ x i) ∧ x - A.mulVec x = c := by
  obtain ⟨c, x, hc, hx, hEq⟩ :=
    (HawkinsSimon.productive_iff_solution hA0).mp hprod
  exact ⟨c, x, hc, hx, by nth_rewrite 1 [hEq]; abel⟩

/-- NEGATIVE boundary for the bridge statement. -/
theorem positive_ne_zero_NEGATIVE :
    ¬ ∃ c : Fin 1 → ℝ, (∀ i, 0 < c i) ∧ c = 0 := by
  rintro ⟨c, hc, rfl⟩
  exact lt_irrefl 0 (hc 0)

theorem witness_concrete :
    ∃ c x : Fin 1 → ℝ, (∀ i, 0 < c i) ∧ (∀ i, 0 ≤ x i) ∧
      x = (0 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x + c :=
  ⟨Function.const (Fin 1) 1, Function.const (Fin 1) 1,
    by intro i; simp [Function.const], by intro i; simp [Function.const], by ext i; simp [Function.const]⟩

#print axioms InputOutputRequirementMatrix.headline
#print axioms InputOutputRequirementMatrix.positive_ne_zero_NEGATIVE
#print axioms InputOutputRequirementMatrix.witness_concrete

end

end InputOutputRequirementMatrix
