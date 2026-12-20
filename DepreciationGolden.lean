/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ModifiedGoldenRule

/-!
# The return on capital with depreciation (Stage 922)

Stage 916 had no depreciation. Here a fraction `δ ≥ 0` of capital wears out each date, so
the gross return is `R(K) = 1 - δ + α A K^(α - 1)`. Write `D = 1 - β (1 - δ)`.

* `kstar_d_pos`: the stock `K*_δ = (α A β / D)^(1 / (1 - α))` is positive.
* `golden_rule_d`: at `K*_δ` the patient holder's condition `β R(K*_δ) = 1` holds.
* `golden_unique_d`: `K*_δ` is the only positive stock where it holds.
* `kstar_d_zero`: with `δ = 0` it is Stage 916's `K*`.
* `kstar_d_anti`: faster wear lowers the stationary stock: `δ1 < δ2` gives `K*_δ2 < K*_δ1`.
* `others_d`: every less patient household has `β_i R(K*_δ) ≤ 1`, so Stage 908's test still
  says it holds no capital.

So depreciation changes the size of the capital stock, not who holds it.

The economic reading is a wear rate `0 ≤ δ ≤ 1`. The proofs need only `δ ≥ 0`, so they cover that
range; values above one have no physical meaning here and are not used anywhere in the argument.

**Not claimed here.** Wages and resource clearing with depreciation (Stage 921 has `δ = 0`),
and the path to the stationary state.
-/

noncomputable section

namespace DepreciationGolden
open ModifiedGoldenRule

def kstar_d (α A β δ : ℝ) : ℝ := (α * A * β / (1 - β * (1 - δ))) ^ (1 / (1 - α))

def rgross (α A δ K : ℝ) : ℝ := 1 - δ + mpk α A K

theorem D_pos (β δ : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    0 < 1 - β * (1 - δ) := by
  nlinarith

theorem kstar_d_pos (α A β δ : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 ≤ δ) : 0 < kstar_d α A β δ := by
  unfold kstar_d
  exact Real.rpow_pos_of_pos (div_pos (by positivity) (D_pos β δ hβ hβ1 hδ0)) _

/-- **At `K*_δ` the patient holder's Euler condition holds.** -/
theorem golden_rule_d (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    β * rgross α A δ (kstar_d α A β δ) = 1 := by
  have hD := D_pos β δ hβ hβ1 hδ0
  have hx : 0 < α * A * β / (1 - β * (1 - δ)) := div_pos (by positivity) hD
  have he : 1 / (1 - α) * (α - 1) = -1 := by
    have : (1 : ℝ) - α ≠ 0 := by linarith
    field_simp
    ring
  have hp : kstar_d α A β δ ^ (α - 1) = (α * A * β / (1 - β * (1 - δ)))⁻¹ := by
    unfold kstar_d
    rw [← Real.rpow_mul hx.le, he, Real.rpow_neg_one]
  unfold rgross mpk
  rw [hp, inv_div]
  have h1 : α * A * β ≠ 0 := by positivity
  field_simp
  ring

/-- **`K*_δ` is the only positive stock where the patient holder is content.** -/
theorem golden_unique_d (α A β δ K : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hK : 0 < K)
    (h : β * rgross α A δ K = 1) : K = kstar_d α A β δ := by
  have hD := D_pos β δ hβ hβ1 hδ0
  have hx : 0 < α * A * β / (1 - β * (1 - δ)) := div_pos (by positivity) hD
  have hne : α * A * β ≠ 0 := by positivity
  have hp : K ^ (α - 1) = (α * A * β / (1 - β * (1 - δ)))⁻¹ := by
    rw [inv_div, eq_div_iff hne]
    unfold rgross mpk at h
    linear_combination h
  have hα0 : α - 1 ≠ 0 := by linarith
  have hK1 : K = (K ^ (α - 1)) ^ (1 / (α - 1)) := by
    rw [← Real.rpow_mul hK.le, mul_one_div_cancel hα0, Real.rpow_one]
  have e : (1 : ℝ) / (1 - α) = -(1 / (α - 1)) := by
    rw [← div_neg, neg_sub]
  rw [hK1, hp, Real.inv_rpow hx.le]
  unfold kstar_d
  rw [e, Real.rpow_neg hx.le]

theorem kstar_d_zero (α A β : ℝ) : kstar_d α A β 0 = kstar α A β := by
  unfold kstar_d kstar
  rw [sub_zero, mul_one]

/-- **Faster wear lowers the stationary capital stock.** -/
theorem kstar_d_anti (α A β δ1 δ2 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (h0 : 0 ≤ δ1) (h12 : δ1 < δ2) :
    kstar_d α A β δ2 < kstar_d α A β δ1 := by
  have hD1 := D_pos β δ1 hβ hβ1 h0
  have hD2 := D_pos β δ2 hβ hβ1 (by linarith)
  have hlt : 1 - β * (1 - δ1) < 1 - β * (1 - δ2) := by nlinarith
  have hnum : 0 < α * A * β := by positivity
  have hb : α * A * β / (1 - β * (1 - δ2)) < α * A * β / (1 - β * (1 - δ1)) :=
    div_lt_div_of_pos_left hnum hD1 hlt
  have hexp : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  unfold kstar_d
  exact Real.rpow_lt_rpow (div_pos hnum hD2).le hb hexp

/-- **Less patient households still hold no capital.** -/
theorem others_d (α A b δ β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hb : 0 < b)
    (hb1 : b < 1) (hδ0 : 0 ≤ δ) (hle : β ≤ b) :
    β * rgross α A δ (kstar_d α A b δ) ≤ 1 := by
  have h := golden_rule_d α A b δ hα hα1 hA hb hb1 hδ0
  have hR : 0 < rgross α A δ (kstar_d α A b δ) := by nlinarith
  nlinarith

/-- Connect witness (Stage 922): `golden_rule_d` and `kstar_d_pos` at
`α = β = 1 / 2`, `A = 1`, `δ = 0`: the stationary capital is positive and
`β` times its gross return is exactly `1`. -/
theorem witness_golden_rule_d :
    0 < kstar_d (1 / 2) 1 (1 / 2) 0 ∧
      (1 / 2) * rgross (1 / 2) 1 0 (kstar_d (1 / 2) 1 (1 / 2) 0) = 1 := by
  refine ⟨kstar_d_pos _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    golden_rule_d _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

/-- Connect NEGATIVE (Stage 922): dropping the named hypothesis `hβ1`
(`β < 1`) in the same parameter shape breaks `D_pos`, the positivity the
golden-rule proof divides by: at `β = 2`, `δ = 0`, `1 - β * (1 - δ) = -1`. -/
theorem D_pos_NEGATIVE : ¬ (0 : ℝ) < 1 - 2 * (1 - 0) := by
  norm_num

end DepreciationGolden

#print axioms DepreciationGolden.D_pos
#print axioms DepreciationGolden.kstar_d_pos
#print axioms DepreciationGolden.golden_rule_d
#print axioms DepreciationGolden.golden_unique_d
#print axioms DepreciationGolden.kstar_d_zero
#print axioms DepreciationGolden.kstar_d_anti
#print axioms DepreciationGolden.others_d
#print axioms DepreciationGolden.witness_golden_rule_d
#print axioms DepreciationGolden.D_pos_NEGATIVE
