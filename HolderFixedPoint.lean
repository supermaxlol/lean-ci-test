/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourIncomeEffect

/-!
# Total labour when the holder's hours feed back into its income (Stage 965)

Wage-only households supply the total `L_w > 0` (Stage 957). The capital holder chooses hours as
in Stage 953, at the wage `w > 0`. Its capital income grows with total labour: `m = ρ L` with
`ρ ≥ 0`. (With constant returns, capital in use is proportional to labour; Stage 966.) Total labour
must then solve `L = L_w + ℓ*(w, ρ L, φ)`.

* `fixed`: `L* = w((1 + φ) L_w + 1) / ((1 + φ) w + φ ρ)` solves it.
* `unique`: no other `L` solves it.
* `interior_iff`: the holder's hours at `L*` are non-negative exactly when `φ ρ L_w ≤ w`.
* `idle_if`: if `w ≤ φ ρ L_w` and `ρ > 0`, then at `L = L_w` the holder's best choice is not to
  work. Total labour is then `L_w`.

So once the wage and the capital income per unit of labour are known, total labour and the holder's
hours are pinned down, in both the interior and the corner case.

**Not claimed here.** That the wage and `ρ` are themselves set by the same equilibrium. Stage 966
does this at the stationary state only.
-/

noncomputable section

namespace HolderFixedPoint
open LabourChoice LabourIncomeEffect

def Lstar (w ρ φ Lw : ℝ) : ℝ := w * ((1 + φ) * Lw + 1) / ((1 + φ) * w + φ * ρ)

variable {w ρ φ Lw : ℝ}

theorem den_pos (hw : 0 < w) (hρ : 0 ≤ ρ) (hφ : 0 < φ) : 0 < (1 + φ) * w + φ * ρ := by
  positivity

theorem fixed (hw : 0 < w) (hρ : 0 ≤ ρ) (hφ : 0 < φ) :
    Lstar w ρ φ Lw = Lw + lstar w (ρ * Lstar w ρ φ Lw) φ := by
  have hd := den_pos hw hρ hφ
  have h1 : (1 + φ) ≠ 0 := by linarith
  unfold Lstar lstar
  field_simp
  ring

theorem unique (hw : 0 < w) (hρ : 0 ≤ ρ) (hφ : 0 < φ) (L : ℝ)
    (h : L = Lw + lstar w (ρ * L) φ) : L = Lstar w ρ φ Lw := by
  have hd := den_pos hw hρ hφ
  have hq : (1 + φ) * w ≠ 0 := by positivity
  unfold lstar at h
  have e2 : (w - φ * (ρ * L)) / ((1 + φ) * w) * ((1 + φ) * w) = w - φ * (ρ * L) :=
    div_mul_cancel₀ _ hq
  have e3 : L * ((1 + φ) * w) = Lw * ((1 + φ) * w) + (w - φ * (ρ * L)) := by
    rw [← e2]
    nth_rewrite 1 [h]
    ring
  unfold Lstar
  rw [eq_div_iff hd.ne']
  linear_combination e3

theorem interior_iff (hw : 0 < w) (hρ : 0 ≤ ρ) (hφ : 0 < φ) :
    φ * (ρ * Lstar w ρ φ Lw) ≤ w ↔ φ * (ρ * Lw) ≤ w := by
  have hd := den_pos hw hρ hφ
  have hφ1 : (0 : ℝ) < 1 + φ := by linarith
  have e : φ * (ρ * Lstar w ρ φ Lw) = w * (φ * ρ * ((1 + φ) * Lw + 1)) / ((1 + φ) * w + φ * ρ) := by
    unfold Lstar
    ring
  have e1 : φ * ρ * ((1 + φ) * Lw + 1) = (1 + φ) * (φ * (ρ * Lw)) + φ * ρ := by ring
  rw [e, div_le_iff₀ hd, e1]
  constructor
  · intro h
    have h' : (1 + φ) * (φ * (ρ * Lw)) + φ * ρ ≤ (1 + φ) * w + φ * ρ :=
      le_of_mul_le_mul_left (by linarith) hw
    have h'' : (1 + φ) * (φ * (ρ * Lw)) ≤ (1 + φ) * w := by linarith
    exact le_of_mul_le_mul_left h'' hφ1
  · intro h
    have h' : (1 + φ) * (φ * (ρ * Lw)) ≤ (1 + φ) * w := mul_le_mul_of_nonneg_left h hφ1.le
    have h'' : (1 + φ) * (φ * (ρ * Lw)) + φ * ρ ≤ (1 + φ) * w + φ * ρ := by linarith
    exact mul_le_mul_of_nonneg_left h'' hw.le

theorem hours_nonneg (hw : 0 < w) (hρ : 0 ≤ ρ) (hφ : 0 < φ) (hin : φ * (ρ * Lw) ≤ w) :
    0 ≤ lstar w (ρ * Lstar w ρ φ Lw) φ := by
  have hq : 0 < (1 + φ) * w := by positivity
  unfold lstar
  rw [le_div_iff₀ hq, zero_mul, sub_nonneg]
  exact (interior_iff hw hρ hφ).2 hin

theorem idle_if (hw : 0 < w) (hρ : 0 < ρ) (hφ : 0 < φ) (hLw : 0 < Lw)
    (hc : w ≤ φ * (ρ * Lw)) (ℓ : ℝ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ < 1) :
    util w (ρ * Lw) φ ℓ ≤ util w (ρ * Lw) φ 0 :=
  corner _ hw (mul_pos hρ hLw) hφ hc ℓ hℓ0 hℓ1

end HolderFixedPoint

#print axioms HolderFixedPoint.den_pos
#print axioms HolderFixedPoint.fixed
#print axioms HolderFixedPoint.unique
#print axioms HolderFixedPoint.interior_iff
#print axioms HolderFixedPoint.hours_nonneg
#print axioms HolderFixedPoint.idle_if
