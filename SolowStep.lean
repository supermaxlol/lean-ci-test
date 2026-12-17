/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Partial depreciation: the one-step map (Stage 951)

Stages 945 to 948 needed full depreciation. Here `0 < δ ≤ 1`. Reinvest a fixed share `s` of
output:

  `F(K) = s A K^α + (1 - δ) K`.

* `kss_pos`, `kss_pow`: the rest stock `K_s = (s A / δ)^(1/(1-α))` is positive and
  `K_s^(1-α) = s A / δ`.
* `fixed`: `F(K_s) = K_s`.
* `mono`: `F` is increasing.
* `grow`: below `K_s` the stock rises, `K < F(K)`.
* `shrink`: above `K_s` it falls, `F(K) < K`.

**Not claimed here.** The saving share `s` is fixed, not chosen. Convergence is Stage 952.
-/

noncomputable section

namespace SolowStep

def fs (α A δ s K : ℝ) : ℝ := s * A * K ^ α + (1 - δ) * K

def kss (α A δ s : ℝ) : ℝ := (s * A / δ) ^ (1 - α)⁻¹

variable {α A δ s : ℝ}

theorem kss_pos (hA : 0 < A) (hδ : 0 < δ) (hs : 0 < s) : 0 < kss α A δ s :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hs hA) hδ) _

theorem kss_pow (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) (hs : 0 < s) :
    kss α A δ s ^ (1 - α) = s * A / δ :=
  Real.rpow_inv_rpow (div_pos (mul_pos hs hA) hδ).le (by linarith)

theorem split (K : ℝ) (hK : 0 < K) : K = K ^ α * K ^ (1 - α) := by
  have e : α + (1 - α) = 1 := by ring
  rw [← Real.rpow_add hK, e, Real.rpow_one]

theorem fixed (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) (hs : 0 < s) :
    fs α A δ s (kss α A δ s) = kss α A δ s := by
  have hK := kss_pos (α := α) hA hδ hs
  have e := split (α := α) _ hK
  rw [kss_pow hα1 hA hδ hs] at e
  have e2 : s * A * kss α A δ s ^ α = δ * kss α A δ s := by
    calc s * A * kss α A δ s ^ α = δ * (kss α A δ s ^ α * (s * A / δ)) := by
          field_simp
      _ = δ * kss α A δ s := by rw [← e]
  unfold fs
  linear_combination e2

theorem mono (hα : 0 < α) (hA : 0 < A) (hδ1 : δ ≤ 1) (hs : 0 < s) (K K' : ℝ) (hK : 0 < K)
    (hKK : K ≤ K') : fs α A δ s K ≤ fs α A δ s K' := by
  have h := Real.rpow_le_rpow hK.le hKK hα.le
  have a := mul_le_mul_of_nonneg_left h (mul_pos hs hA).le
  have b := mul_le_mul_of_nonneg_left hKK (by linarith : (0 : ℝ) ≤ 1 - δ)
  unfold fs
  linarith

theorem grow (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) (hs : 0 < s) (K : ℝ) (hK : 0 < K)
    (hlt : K < kss α A δ s) : K < fs α A δ s K := by
  have hp := Real.rpow_lt_rpow hK.le hlt (by linarith : (0 : ℝ) < 1 - α)
  rw [kss_pow hα1 hA hδ hs] at hp
  have hp' : K ^ (1 - α) * δ < s * A := (lt_div_iff₀ hδ).1 hp
  have hq := mul_lt_mul_of_pos_left hp' (Real.rpow_pos_of_pos hK α)
  have e : δ * K = K ^ α * (K ^ (1 - α) * δ) := by
    conv_lhs => rw [split (α := α) K hK]
    ring
  unfold fs
  nlinarith [hq, e]

theorem shrink (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) (hs : 0 < s) (K : ℝ)
    (hgt : kss α A δ s < K) : fs α A δ s K < K := by
  have hK : 0 < K := (kss_pos (α := α) hA hδ hs).trans hgt
  have hp := Real.rpow_lt_rpow (kss_pos (α := α) hA hδ hs).le hgt (by linarith : (0 : ℝ) < 1 - α)
  rw [kss_pow hα1 hA hδ hs] at hp
  have hp' : s * A < K ^ (1 - α) * δ := (div_lt_iff₀ hδ).1 hp
  have hq := mul_lt_mul_of_pos_left hp' (Real.rpow_pos_of_pos hK α)
  have e : δ * K = K ^ α * (K ^ (1 - α) * δ) := by
    conv_lhs => rw [split (α := α) K hK]
    ring
  unfold fs
  nlinarith [hq, e]

/-- Concrete witness. Capital share one half, productivity two, depreciation
one half and saving share one half. The rest stock is four, the map fixes
it, stock one grows and stock nine shrinks. -/
theorem solow_step_witness :
    kss (1 / 2) 2 (1 / 2) (1 / 2) = 4 ∧
    fs (1 / 2) 2 (1 / 2) (1 / 2) (kss (1 / 2) 2 (1 / 2) (1 / 2)) =
      kss (1 / 2) 2 (1 / 2) (1 / 2) ∧
    (1 : ℝ) < fs (1 / 2) 2 (1 / 2) (1 / 2) 1 ∧
    fs (1 / 2) 2 (1 / 2) (1 / 2) 9 < 9 := by
  have hk : kss (1 / 2) 2 (1 / 2) (1 / 2) = 4 := by
    unfold kss
    norm_num [Real.rpow_two]
  refine ⟨hk, fixed (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    grow (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)
      (by rw [hk]; norm_num),
    shrink (by norm_num) (by norm_num) (by norm_num) (by norm_num) 9
      (by rw [hk]; norm_num)⟩

/-- NEGATIVE. Drop the hypothesis `0 < s`. With saving share zero the map
sends stock one to one half, so the growth conclusion below the rest stock
fails. -/
theorem grow_NEGATIVE :
    ¬ (1 : ℝ) < fs (1 / 2) 2 (1 / 2) 0 1 := by
  unfold fs
  norm_num

/-- Composition inside the stage. At the same parameters the map fixes the
rest stock, grows every positive stock below it and shrinks every stock
above it. -/
theorem fixed_grow_shrink_composition (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ)
    (hs : 0 < s) (K K' : ℝ) (hK : 0 < K) (hlt : K < kss α A δ s)
    (hgt : kss α A δ s < K') :
    fs α A δ s (kss α A δ s) = kss α A δ s ∧ K < fs α A δ s K ∧
      fs α A δ s K' < K' :=
  ⟨fixed hα1 hA hδ hs, grow hα1 hA hδ hs K hK hlt,
    shrink hα1 hA hδ hs K' hgt⟩


end SolowStep

#print axioms SolowStep.kss_pos
#print axioms SolowStep.kss_pow
#print axioms SolowStep.fixed
#print axioms SolowStep.mono
#print axioms SolowStep.grow
#print axioms SolowStep.shrink
#print axioms SolowStep.solow_step_witness
#print axioms SolowStep.grow_NEGATIVE
#print axioms SolowStep.fixed_grow_shrink_composition
