/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import HolderIdleThreshold
import HolderHoursResponse

/-!
# The holder's hours in the joint stationary state (Stage 978)

Combine Stage 974 (holder hours `L* - L_w = (w - φρL_w)/((1+φ)w + φρ)`) with Stage 976 (`ρ/w`
in deep parameters) at the joint stationary state.

* `hours_nonneg_iff`: the holder's stationary hours are non-negative exactly when
  `φ L_w α (1-β) ≤ (1-α)(1 - β(1-δ))`.
* `hours_pos_iff`: they are strictly positive exactly when the strict inequality holds.
* `more_workers_less_holder`: more worker labour strictly lowers the holder's stationary hours.

So a patient holder with a large workforce, or a high value of leisure, chooses not to work.
Whether it does is decided by `α, β, δ, φ, L_w` alone.

**Not claimed here.** The corner case is not re-solved here: when the condition fails, the
formula gives negative hours, and the true choice is zero hours (Stage 965, `idle_if`).
-/

noncomputable section

namespace JointHolderHours
open HolderFixedPoint HolderHoursResponse HolderIdleThreshold DepreciationGolden
  LabourCapitalCRS

theorem hours_nonneg_iff (α A β δ φ Lw : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hφ : 0 < φ) :
    0 ≤ Lstar (wk α A β δ) (rho α A β δ) φ Lw - Lw ↔
      φ * Lw * α * (1 - β) ≤ (1 - α) * (1 - β * (1 - δ)) := by
  obtain ⟨hw, hρ, -⟩ := stationary α A β δ hα hα1 hA hβ hβ1 hδ0
  have hw' : 0 < wk α A β δ := hw
  have hρ' : 0 < rho α A β δ := hρ
  have hd := den_pos hw' hρ'.le hφ
  rw [hours_formula hw' hρ'.le hφ, le_div_iff₀ hd, zero_mul, sub_nonneg, ← works_iff α A β δ φ Lw
    hα hα1 hA hβ hβ1 hδ0]
  constructor <;> intro h <;> linarith

theorem hours_pos_iff (α A β δ φ Lw : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hφ : 0 < φ) :
    0 < Lstar (wk α A β δ) (rho α A β δ) φ Lw - Lw ↔
      φ * Lw * α * (1 - β) < (1 - α) * (1 - β * (1 - δ)) := by
  obtain ⟨hw, hρ, -⟩ := stationary α A β δ hα hα1 hA hβ hβ1 hδ0
  have hw' : 0 < wk α A β δ := hw
  have hρ' : 0 < rho α A β δ := hρ
  have hd := den_pos hw' hρ'.le hφ
  rw [hours_formula hw' hρ'.le hφ, lt_div_iff₀ hd, zero_mul, sub_pos, ← works_strict_iff α A β δ φ
    Lw hα hα1 hA hβ hβ1 hδ0]
  constructor <;> intro h <;> linarith

theorem more_workers_less_holder (α A β δ φ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hφ : 0 < φ) (Lw Lw' : ℝ) (h : Lw < Lw') :
    Lstar (wk α A β δ) (rho α A β δ) φ Lw' - Lw' < Lstar (wk α A β δ) (rho α A β δ) φ Lw - Lw := by
  obtain ⟨hw, hρ, -⟩ := stationary α A β δ hα hα1 hA hβ hβ1 hδ0
  have hw' : 0 < wk α A β δ := hw
  have hρ' : 0 < rho α A β δ := hρ
  exact hours_fall hw' hρ' hφ Lw Lw' h

end JointHolderHours

#print axioms JointHolderHours.hours_nonneg_iff
#print axioms JointHolderHours.hours_pos_iff
#print axioms JointHolderHours.more_workers_less_holder
