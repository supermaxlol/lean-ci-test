/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourCapitalCRS

/-!
# When the holder works, in terms of deep parameters only (Stage 976)

At the patient stationary stock `k* = K*_δ` (Stage 966), write `w = (1-α)A k*^α` for the wage
and `ρ = (R(k*) - 1) k*` for the holder's net capital income per unit of labour.

* `ratio`: `α w (1 - β) = (1 - α) ρ (1 - β(1-δ))`. The ratio `ρ / w` does not depend on `A`.
* `works_iff`: the holder's hours are non-negative (Stage 965) exactly when
  `φ L_w α (1-β) ≤ (1-α)(1 - β(1-δ))`.
* `works_strict_iff`: the strict version.
* `labour_share`: labour's share of net output is
  `w/(ρ + w) = (1-α)(1-β(1-δ)) / ((1-α)(1-β(1-δ)) + α(1-β))`.

So whether the capital holder works depends only on `α, β, δ`, its leisure weight `φ` and worker
labour `L_w`, not on productivity `A`.

**Not claimed here.** Any statement away from the stationary state.
-/

noncomputable section

namespace HolderIdleThreshold
open ModifiedGoldenRule WageGrant DepreciationGolden LabourCapitalCRS

def wk (α A β δ : ℝ) : ℝ := wage α A (kstar_d α A β δ)

def rho (α A β δ : ℝ) : ℝ := (rgross α A δ (kstar_d α A β δ) - 1) * kstar_d α A β δ

theorem ratio (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    α * wk α A β δ * (1 - β) = (1 - α) * rho α A β δ * (1 - β * (1 - δ)) := by
  have hk := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  have h1 := euler_exhaust α A (kstar_d α A β δ) hk
  have h2 := golden_rule_d α A β δ hα hα1 hA hβ hβ1 hδ0
  unfold wk rho
  unfold wage at h1 ⊢
  unfold rgross at h2 ⊢
  linear_combination (-(1 - α) * (1 - β)) * h1 + (-(1 - α) * δ * kstar_d α A β δ) * h2

theorem works_iff (α A β δ φ Lw : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    φ * (rho α A β δ * Lw) ≤ wk α A β δ ↔
      φ * Lw * α * (1 - β) ≤ (1 - α) * (1 - β * (1 - δ)) := by
  obtain ⟨-, hρ, -⟩ := stationary α A β δ hα hα1 hA hβ hβ1 hδ0
  have hρ' : 0 < rho α A β δ := hρ
  have hr := ratio α A β δ hα hα1 hA hβ hβ1 hδ0
  have hc : 0 < α * (1 - β) := mul_pos hα (by linarith)
  have e1 : rho α A β δ * (φ * Lw * α * (1 - β)) = α * (1 - β) * (φ * (rho α A β δ * Lw)) := by
    ring
  have e2 : rho α A β δ * ((1 - α) * (1 - β * (1 - δ))) = α * (1 - β) * wk α A β δ := by
    linear_combination -hr
  constructor
  · intro h
    refine le_of_mul_le_mul_left ?_ hρ'
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h hc.le
  · intro h
    refine le_of_mul_le_mul_left ?_ hc
    rw [← e1, ← e2]
    exact mul_le_mul_of_nonneg_left h hρ'.le

theorem works_strict_iff (α A β δ φ Lw : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    φ * (rho α A β δ * Lw) < wk α A β δ ↔
      φ * Lw * α * (1 - β) < (1 - α) * (1 - β * (1 - δ)) := by
  obtain ⟨-, hρ, -⟩ := stationary α A β δ hα hα1 hA hβ hβ1 hδ0
  have hρ' : 0 < rho α A β δ := hρ
  have hr := ratio α A β δ hα hα1 hA hβ hβ1 hδ0
  have hc : 0 < α * (1 - β) := mul_pos hα (by linarith)
  have e1 : rho α A β δ * (φ * Lw * α * (1 - β)) = α * (1 - β) * (φ * (rho α A β δ * Lw)) := by
    ring
  have e2 : rho α A β δ * ((1 - α) * (1 - β * (1 - δ))) = α * (1 - β) * wk α A β δ := by
    linear_combination -hr
  constructor
  · intro h
    refine lt_of_mul_lt_mul_left ?_ hρ'.le
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left h hc
  · intro h
    refine lt_of_mul_lt_mul_left ?_ hc.le
    rw [← e1, ← e2]
    exact mul_lt_mul_of_pos_left h hρ'

theorem labour_share (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    wk α A β δ / (rho α A β δ + wk α A β δ) =
      (1 - α) * (1 - β * (1 - δ)) / ((1 - α) * (1 - β * (1 - δ)) + α * (1 - β)) := by
  obtain ⟨hw, hρ, -⟩ := stationary α A β δ hα hα1 hA hβ hβ1 hδ0
  have hw' : 0 < wk α A β δ := hw
  have hρ' : 0 < rho α A β δ := hρ
  have hD := D_pos β δ hβ hβ1 hδ0
  have hr := ratio α A β δ hα hα1 hA hβ hβ1 hδ0
  have h1 : 0 < (1 - α) * (1 - β * (1 - δ)) := mul_pos (by linarith) hD
  have h2 : 0 < α * (1 - β) := mul_pos hα (by linarith)
  have n1 : rho α A β δ + wk α A β δ ≠ 0 := ne_of_gt (by linarith)
  have n2 : (1 - α) * (1 - β * (1 - δ)) + α * (1 - β) ≠ 0 := ne_of_gt (by linarith)
  rw [div_eq_div_iff n1 n2]
  linear_combination hr

end HolderIdleThreshold

#print axioms HolderIdleThreshold.ratio
#print axioms HolderIdleThreshold.works_iff
#print axioms HolderIdleThreshold.works_strict_iff
#print axioms HolderIdleThreshold.labour_share
