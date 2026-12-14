/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourAllTypes

/-!
# Aggregate labour supply over household types (Stage 1004)

Stage 1003 gave the hours `lopt w m φ = max 0 ℓ*` of one household type. Here there are finitely
many types `i`, each with population mass `μ i ≥ 0`, leisure weight `φ i > 0` and non-labour
income `m i ≥ 0`. At the wage `w > 0`, aggregate labour supply is

  `Lsup w = Σ μ_i lopt w (m i) (φ i)`.

* `lopt_continuousOn`: one type's hours are continuous in the wage on `(0, ∞)`.
* `lopt_monotone_wage`: one type's hours never fall when the wage rises. The reason is that
  `ℓ* = 1 / (1 + φ) - φ m / ((1 + φ) w)` and `φ m ≥ 0`.
* `Lsup_continuousOn`: aggregate supply is continuous in the wage on `(0, ∞)`.
* `Lsup_monotone`: aggregate supply never falls when the wage rises.
* `Lsup_bounds`: `0 ≤ Lsup w ≤ Σ μ_i`.
* `Lsup_lt_total`: if some type has positive mass, `Lsup w < Σ μ_i`. Nobody works every hour.
* `Lsup_wage_only`: if every type has `m i = 0`, then `Lsup w = Σ μ_i / (1 + φ_i)`, whatever
  the wage.

**Not claimed here.** Any property of the wage itself. Here the wage is a given positive number.
Stage 1006 sets it from production.
-/

noncomputable section
open scoped BigOperators
open Set

namespace LabourAggregate
open LabourChoice LabourAllTypes

theorem lopt_continuousOn (m φ : ℝ) (hφ : 0 < φ) :
    ContinuousOn (fun w => lopt w m φ) (Ioi 0) := by
  have hden : ∀ w ∈ Ioi (0 : ℝ), (1 + φ) * w ≠ 0 := fun w hw =>
    (mul_pos (by linarith) (Set.mem_Ioi.mp hw)).ne'
  have h : ContinuousOn (fun w : ℝ => (w - φ * m) / ((1 + φ) * w)) (Ioi 0) :=
    ContinuousOn.div₀ (by fun_prop) (by fun_prop) hden
  have hmax : Continuous fun x : ℝ => max 0 x := continuous_const.max continuous_id
  exact hmax.comp_continuousOn h

theorem lopt_monotone_wage {m φ : ℝ} (hm : 0 ≤ m) (hφ : 0 < φ) :
    MonotoneOn (fun w => lopt w m φ) (Ioi 0) := by
  intro a ha b hb hab
  have ha' : 0 < a := Set.mem_Ioi.mp ha
  have hb' : 0 < b := Set.mem_Ioi.mp hb
  have hda : 0 < (1 + φ) * a := mul_pos (by linarith) ha'
  have hdb : 0 < (1 + φ) * b := mul_pos (by linarith) hb'
  have key : lstar a m φ ≤ lstar b m φ := by
    unfold lstar
    rw [div_le_div_iff₀ hda hdb]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + φ) (mul_nonneg hφ.le hm))
      (sub_nonneg.2 hab)]
  show max 0 (lstar a m φ) ≤ max 0 (lstar b m φ)
  exact max_le_max (le_refl 0) key

variable {I : Type*} [Fintype I]

/-- Aggregate labour supply at the wage `w`. -/
def Lsup (μ m φ : I → ℝ) (w : ℝ) : ℝ := ∑ i, μ i * lopt w (m i) (φ i)

theorem Lsup_continuousOn (μ m φ : I → ℝ) (hφ : ∀ i, 0 < φ i) :
    ContinuousOn (Lsup μ m φ) (Ioi 0) := by
  show ContinuousOn (fun w => ∑ i, μ i * lopt w (m i) (φ i)) (Ioi 0)
  exact continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_const.mul (lopt_continuousOn (m i) (φ i) (hφ i))

theorem Lsup_monotone (μ m φ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hm : ∀ i, 0 ≤ m i)
    (hφ : ∀ i, 0 < φ i) : MonotoneOn (Lsup μ m φ) (Ioi 0) := by
  intro a ha b hb hab
  show ∑ i, μ i * lopt a (m i) (φ i) ≤ ∑ i, μ i * lopt b (m i) (φ i)
  refine Finset.sum_le_sum fun i _ => ?_
  have h : lopt a (m i) (φ i) ≤ lopt b (m i) (φ i) := lopt_monotone_wage (hm i) (hφ i) ha hb hab
  exact mul_le_mul_of_nonneg_left h (hμ i)

theorem Lsup_bounds (μ m φ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hm : ∀ i, 0 ≤ m i)
    (hφ : ∀ i, 0 < φ i) {w : ℝ} (hw : 0 < w) :
    0 ≤ Lsup μ m φ w ∧ Lsup μ m φ w ≤ ∑ i, μ i := by
  unfold Lsup
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (lopt_mem hw (hm i) (hφ i)).1
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (hμ i) (lopt_mem hw (hm i) (hφ i)).2.le

theorem Lsup_lt_total (μ m φ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hm : ∀ i, 0 ≤ m i)
    (hφ : ∀ i, 0 < φ i) {w : ℝ} (hw : 0 < w) (i0 : I) (hμ0 : 0 < μ i0) :
    Lsup μ m φ w < ∑ i, μ i := by
  unfold Lsup
  apply Finset.sum_lt_sum
  · exact fun i _ => mul_le_of_le_one_right (hμ i) (lopt_mem hw (hm i) (hφ i)).2.le
  · exact ⟨i0, Finset.mem_univ i0, mul_lt_of_lt_one_right hμ0 (lopt_mem hw (hm i0) (hφ i0)).2⟩

theorem Lsup_wage_only (μ m φ : I → ℝ) (hm0 : ∀ i, m i = 0) (hφ : ∀ i, 0 < φ i) {w : ℝ}
    (hw : 0 < w) : Lsup μ m φ w = ∑ i, μ i / (1 + φ i) := by
  unfold Lsup
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hm0 i, wage_only hw (hφ i)]
  ring

end LabourAggregate

#print axioms LabourAggregate.lopt_continuousOn
#print axioms LabourAggregate.lopt_monotone_wage
#print axioms LabourAggregate.Lsup_continuousOn
#print axioms LabourAggregate.Lsup_monotone
#print axioms LabourAggregate.Lsup_bounds
#print axioms LabourAggregate.Lsup_lt_total
#print axioms LabourAggregate.Lsup_wage_only
