/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Labour chosen, not given (Stage 953)

So far labour weights were primitives. Here a household chooses how much to work. It has
non-labour income `m ≥ 0` (for example capital income), wage `w > 0`, and weight `φ > 0` on
leisure. Working `ℓ ∈ [0, 1)` gives utility

  `u(ℓ) = log (m + w ℓ) + φ log (1 - ℓ)`.

* `lstar_mem`: when `φ m ≤ w`, the choice `ℓ* = (w - φ m) / ((1 + φ) w)` lies in `[0, 1)`.
* `foc`: at `ℓ*`, `w (1 - ℓ*) = φ (m + w ℓ*)`. The marginal gain from work equals the marginal
  loss of leisure.
* `optimal`: `u(ℓ) ≤ u(ℓ*)` for every feasible `ℓ < 1`.

The proof uses only `log x ≤ x - 1`, applied to both terms, and the first-order condition.

**Not claimed here.** Labour supply inside the full economy, where `w` and `m` depend on the
capital stock. Stage 954 gives the corner case and how labour responds to non-labour income.
-/

noncomputable section

namespace LabourChoice

def lstar (w m φ : ℝ) : ℝ := (w - φ * m) / ((1 + φ) * w)

def util (w m φ ℓ : ℝ) : ℝ := Real.log (m + w * ℓ) + φ * Real.log (1 - ℓ)

theorem log_diff_le (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  rw [← Real.log_div hx.ne' hy.ne']
  have := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have e : (x - y) / y = x / y - 1 := by rw [sub_div, div_self hy.ne']
  linarith

variable {w m φ : ℝ}

theorem lstar_mem (hw : 0 < w) (hm : 0 ≤ m) (hφ : 0 < φ) (hint : φ * m ≤ w) :
    0 ≤ lstar w m φ ∧ lstar w m φ < 1 := by
  have hd : 0 < (1 + φ) * w := by positivity
  refine ⟨div_nonneg (by linarith) hd.le, ?_⟩
  rw [lstar, div_lt_one hd]
  nlinarith [mul_nonneg hφ.le hm]

theorem foc (hw : 0 < w) (hφ : 0 < φ) :
    w * (1 - lstar w m φ) = φ * (m + w * lstar w m φ) := by
  have h1 : (1 + φ) ≠ 0 := by linarith
  unfold lstar
  field_simp
  ring

theorem cons_pos (hw : 0 < w) (hm : 0 ≤ m) (hφ : 0 < φ) : 0 < m + w * lstar w m φ := by
  have e : m + w * lstar w m φ = (m + w) / (1 + φ) := by
    have h1 : (1 + φ) ≠ 0 := by linarith
    unfold lstar
    field_simp
    ring
  rw [e]
  exact div_pos (by linarith) (by linarith)

theorem optimal (hw : 0 < w) (hm : 0 ≤ m) (hφ : 0 < φ) (hint : φ * m ≤ w) (ℓ : ℝ)
    (hℓ1 : ℓ < 1) (hpos : 0 < m + w * ℓ) : util w m φ ℓ ≤ util w m φ (lstar w m φ) := by
  set L := lstar w m φ with hL
  have hx : 0 < m + w * L := cons_pos hw hm hφ
  have hy : 0 < 1 - L := by
    have h := (lstar_mem hw hm hφ hint).2
    rw [← hL] at h
    linarith
  have key := foc (m := m) hw hφ
  rw [← hL] at key
  have h1 := log_diff_le _ _ hpos hx
  have h2 := log_diff_le (1 - ℓ) (1 - L) (by linarith) hy
  have h2' := mul_le_mul_of_nonneg_left h2 hφ.le
  have e : (m + w * ℓ - (m + w * L)) * (1 - L) + (m + w * L) * (φ * ((1 - ℓ) - (1 - L))) = 0 := by
    linear_combination (ℓ - L) * key
  have hz : (m + w * ℓ - (m + w * L)) / (m + w * L) + φ * (((1 - ℓ) - (1 - L)) / (1 - L)) = 0 := by
    rw [mul_div_assoc', div_add_div _ _ hx.ne' hy.ne', e, zero_div]
  unfold util
  linarith

/-- Concrete witness. Wage two, non-labour income one and leisure weight
one. The chosen hours are one quarter, they are feasible, and working zero
hours is no better, by `optimal`. -/
theorem labour_choice_witness :
    lstar 2 1 1 = 1 / 4 ∧ (0 ≤ lstar 2 1 1 ∧ lstar 2 1 1 < 1) ∧
      util 2 1 1 0 ≤ util 2 1 1 (lstar 2 1 1) := by
  refine ⟨by unfold lstar; norm_num,
    lstar_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  exact optimal (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
    (by norm_num) (by norm_num)

/-- NEGATIVE. Drop the interior hypothesis `φ * m ≤ w`. With wage one,
non-labour income two and leisure weight one, the formula gives hours
minus one half, outside the feasible set. -/
theorem lstar_mem_NEGATIVE :
    ¬ (0 : ℝ) ≤ lstar 1 2 1 := by
  unfold lstar
  norm_num

/-- Composition inside the stage. At the same wage, income and leisure
weight, the chosen hours are optimal and meet the first-order condition. -/
theorem optimal_foc_composition (hw : 0 < w) (hm : 0 ≤ m) (hφ : 0 < φ)
    (hint : φ * m ≤ w) (ℓ : ℝ) (hℓ1 : ℓ < 1) (hpos : 0 < m + w * ℓ) :
    util w m φ ℓ ≤ util w m φ (lstar w m φ) ∧
      w * (1 - lstar w m φ) = φ * (m + w * lstar w m φ) :=
  ⟨optimal hw hm hφ hint ℓ hℓ1 hpos, foc hw hφ⟩


end LabourChoice

#print axioms LabourChoice.log_diff_le
#print axioms LabourChoice.lstar_mem
#print axioms LabourChoice.foc
#print axioms LabourChoice.cons_pos
#print axioms LabourChoice.optimal
#print axioms LabourChoice.labour_choice_witness
#print axioms LabourChoice.lstar_mem_NEGATIVE
#print axioms LabourChoice.optimal_foc_composition
