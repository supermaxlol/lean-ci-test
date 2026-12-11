/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import HolderFixedPoint

/-!
# How the holder's hours respond to workers' hours and to capital income (Stage 974)

Setting of Stage 965: wage `w > 0`, capital income per unit of labour `ρ`, leisure weight
`φ > 0`, worker labour `L_w`. Total labour is `L* = w((1+φ)L_w + 1)/((1+φ)w + φρ)`.

* `hours_formula`: the holder's hours are `L* - L_w = (w - φρL_w)/((1+φ)w + φρ)`.
* `hours_fall`: with `ρ > 0`, more worker labour strictly lowers the holder's hours.
* `total_rises`: more worker labour still raises total labour.
* `total_falls_rho`: with `L_w ≥ 0`, a higher `ρ` lowers total labour (weakly).

So worker labour and holder labour are partial substitutes: the holder works less when workers
work more, because its capital income rises with total labour, but total labour still rises.

**Not claimed here.** Responses of the wage or of `ρ` themselves (they are taken as given).
-/

noncomputable section

namespace HolderHoursResponse
open HolderFixedPoint

variable {w ρ φ : ℝ}

theorem hours_formula (hw : 0 < w) (hρ : 0 ≤ ρ) (hφ : 0 < φ) (Lw : ℝ) :
    Lstar w ρ φ Lw - Lw = (w - φ * ρ * Lw) / ((1 + φ) * w + φ * ρ) := by
  have hd := den_pos hw hρ hφ
  unfold Lstar
  field_simp
  ring

theorem hours_fall (hw : 0 < w) (hρ : 0 < ρ) (hφ : 0 < φ) (Lw Lw' : ℝ) (h : Lw < Lw') :
    Lstar w ρ φ Lw' - Lw' < Lstar w ρ φ Lw - Lw := by
  have hd := den_pos hw hρ.le hφ
  rw [hours_formula hw hρ.le hφ, hours_formula hw hρ.le hφ]
  apply div_lt_div_of_pos_right _ hd
  have := mul_pos hφ hρ
  nlinarith

theorem total_rises (hw : 0 < w) (hρ : 0 ≤ ρ) (hφ : 0 < φ) (Lw Lw' : ℝ) (h : Lw ≤ Lw') :
    Lstar w ρ φ Lw ≤ Lstar w ρ φ Lw' := by
  have hd := den_pos hw hρ hφ
  unfold Lstar
  apply div_le_div_of_nonneg_right _ hd.le
  have : 0 ≤ 1 + φ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h this]

theorem total_falls_rho (hw : 0 < w) (hφ : 0 < φ) (Lw : ℝ) (hLw : 0 ≤ Lw) (ρ ρ' : ℝ)
    (hρ : 0 ≤ ρ) (h : ρ ≤ ρ') : Lstar w ρ' φ Lw ≤ Lstar w ρ φ Lw := by
  have hd := den_pos hw hρ hφ
  unfold Lstar
  have h0 : 0 ≤ (1 + φ) * Lw + 1 := by nlinarith
  exact div_le_div_of_nonneg_left (mul_nonneg hw.le h0) hd
    (by nlinarith [mul_le_mul_of_nonneg_left h hφ.le])

end HolderHoursResponse

#print axioms HolderHoursResponse.hours_formula
#print axioms HolderHoursResponse.hours_fall
#print axioms HolderHoursResponse.total_rises
#print axioms HolderHoursResponse.total_falls_rho
