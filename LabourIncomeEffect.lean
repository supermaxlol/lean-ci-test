/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourChoice

/-!
# Who works less: the corner and the income effect (Stage 954)

Continuing Stage 953.

* `corner`: if non-labour income is large, `w ≤ φ m` with `m > 0`, then not working is optimal:
  `u(ℓ) ≤ u(0)` for every `ℓ ∈ [0, 1)`.
* `no_income`: with no non-labour income, labour is `1 / (1 + φ)`, whatever the wage.
* `income_effect`: more non-labour income means less labour, `m₁ ≤ m₂ ⇒ ℓ*(m₂) ≤ ℓ*(m₁)`.
* `holder_works_less`: a household with positive capital income works strictly less than one
  without, at the same wage and taste for leisure.

So once labour is chosen, ownership feeds back into labour supply: capital holders work less.
Labour weights then depend on the ownership distribution.

**Not claimed here.** The joint fixed point of labour choice, wages, saving and ownership. That is
open.
-/

noncomputable section

namespace LabourIncomeEffect
open LabourChoice

variable {w φ : ℝ}

theorem corner (m : ℝ) (hw : 0 < w) (hm : 0 < m) (hφ : 0 < φ) (hc : w ≤ φ * m) (ℓ : ℝ)
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ < 1) : util w m φ ℓ ≤ util w m φ 0 := by
  have hpos : 0 < m + w * ℓ := by nlinarith
  have h1 := log_diff_le _ _ hpos hm
  have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - ℓ)
  have h2' := mul_le_mul_of_nonneg_left h2 hφ.le
  have e : (m + w * ℓ - m) / m = w * ℓ / m := by congr 1; ring
  have h3 : w * ℓ / m ≤ φ * ℓ := by
    rw [div_le_iff₀ hm]
    nlinarith
  unfold util
  simp only [mul_zero, add_zero, sub_zero, Real.log_one]
  linarith

theorem no_income (hw : 0 < w) (hφ : 0 < φ) : lstar w 0 φ = 1 / (1 + φ) := by
  have h1 : (1 + φ) ≠ 0 := by linarith
  unfold lstar
  field_simp
  ring

theorem income_effect (hw : 0 < w) (hφ : 0 < φ) (m₁ m₂ : ℝ) (h : m₁ ≤ m₂) :
    lstar w m₂ φ ≤ lstar w m₁ φ := by
  unfold lstar
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem holder_works_less (hw : 0 < w) (hφ : 0 < φ) (m : ℝ) (hm : 0 < m) :
    lstar w m φ < lstar w 0 φ := by
  unfold lstar
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith

end LabourIncomeEffect

#print axioms LabourIncomeEffect.corner
#print axioms LabourIncomeEffect.no_income
#print axioms LabourIncomeEffect.income_effect
#print axioms LabourIncomeEffect.holder_works_less
