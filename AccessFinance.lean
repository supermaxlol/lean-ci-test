/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import IssuanceLevers
import GrantKeepsEveryone

/-!
# Access to assets and finance (Stage 1085)

An asset is sold in whole units at price `P > 0`, or in fractions.

* `whole_unit_excludes` (NEGATIVE): with whole units only, a household with wealth `0 ≤ m < P`
  can buy nothing.
* `fractional_access`: with fractions, every household with `m > 0` holds a positive share
  `m / P` and spends exactly `m`.
* `fractional_proportional`: fractional holdings are proportional to wealth, so the asset's
  return reaches each holder in proportion to what it put in.
* `pooled_access`: households pooling wealth `∑ m` into one fund that buys the asset hold
  shares `m i / ∑ m` of it.

**Built on earlier stages.** The equal grant keeps every household's share positive (Stage 904,
`floor_pos_904`); the issuance floor rises with the issuance rate and vanishes exactly without
the equal part (Stage 933, `floor_mono_933`, `floor_zero_933`).

**Not claimed here.** Transaction costs of fractional ownership, or credit for buying whole units.
-/

noncomputable section
open scoped BigOperators

namespace AccessFinance

/-- **NEGATIVE.** -/
theorem whole_unit_excludes {P m : ℝ} (hm : m < P) {k : ℕ} (hk : (k : ℝ) * P ≤ m) (hm0 : 0 ≤ m) : k = 0 := by
  by_contra h
  have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  nlinarith

theorem fractional_access {P m : ℝ} (hP : 0 < P) (hm : 0 < m) : 0 < m / P ∧ m / P * P = m :=
  ⟨div_pos hm hP, div_mul_cancel₀ m hP.ne'⟩

theorem fractional_proportional (P m m' R : ℝ) :
    m / P * R * m' = m' / P * R * m := by ring

theorem pooled_access {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : 0 < ∑ i, m i) :
    ∑ i, m i / ∑ j, m j = 1 := by
  rw [← Finset.sum_div, div_self hm.ne']

alias floor_pos_904 := GrantKeepsEveryone.floor_pos
alias floor_mono_933 := IssuanceLevers.floor_mono_gamma
alias floor_zero_933 := IssuanceLevers.floor_zero_iff

end AccessFinance

#print axioms AccessFinance.whole_unit_excludes
#print axioms AccessFinance.fractional_access
#print axioms AccessFinance.fractional_proportional
#print axioms AccessFinance.pooled_access
