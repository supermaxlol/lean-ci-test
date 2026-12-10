/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import SelfReproduction

/-!
# Balanced growth at a positive rate (Stage 879)

Stage 876 proved that a productive technology reproduces one stock forever. This module proves
that it can also grow. Goods `G`, a non-negative input-output matrix `A`; output at date `t + 1`
needs the inputs `A x_{t+1}` at date `t`. A balanced path at growth factor `1 + γ` has stock
`x_t = (1 + γ) ^ t x` and consumption `c_t = (1 + γ) ^ t c`.

**Proved.**
* `balanced_path_iff`: the balanced path is feasible at every date (`stock = inputs +
  consumption`) exactly when `x = (1 + γ) A x + c`.
* `growth_rate_exists`: if `A` is productive (and there is at least one good), some `γ > 0` and
  some strictly positive `x` have `(1 + γ) A x < x` in every good.
* `positive_balanced_growth`: so a productive technology supports a balanced path that grows at
  a positive rate forever, with strictly positive stock and strictly positive consumption in
  every good at every date.
* `no_balanced_growth`: the exact failure boundary. If some row vector `q` has
  `q ≤ (1 + γ) q A` and `q · c > 0`, no non-negative stock supports balanced growth at factor
  `1 + γ` with consumption `c`.

**Not claimed.** The largest growth rate is not computed (that is the Perron–Frobenius root of
`A`); households, prices and labour are not part of this module; labour must grow at the same
rate for the path to be an equilibrium, and that is not modelled here.
-/

noncomputable section
open scoped BigOperators

namespace BalancedGrowth

open SelfReproduction

variable {G : Type*} [Fintype G]

/-- **Balanced paths.** The path `x_t = (1 + γ) ^ t x`, `c_t = (1 + γ) ^ t c`, with inputs
`A x_{t+1}` at date `t`, is feasible at every date exactly when `x = (1 + γ) A x + c`. -/
theorem balanced_path_iff (A : G → G → ℝ) (γ : ℝ) (x c : G → ℝ) :
    (∀ (t : ℕ) g, mulVec A (fun g => (1 + γ) ^ (t + 1) * x g) g + (1 + γ) ^ t * c g =
      (1 + γ) ^ t * x g) ↔
    ∀ g, x g = (1 + γ) * mulVec A x g + c g := by
  constructor
  · intro h g
    have h0 := h 0 g
    rw [mulVec_smul] at h0
    linear_combination -h0
  · intro hx t g
    rw [mulVec_smul]
    linear_combination (-(1 + γ) ^ t) * hx g

/-- **A positive growth rate exists.** A productive technology has some `γ > 0` and a strictly
positive bundle `x` with `(1 + γ) A x < x` in every good. -/
theorem growth_rate_exists [Nonempty G] {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ x : G → ℝ, (∀ g, 0 < x g) ∧ ∀ g, (1 + γ) * mulVec A x g < x g := by
  obtain ⟨xb, hxb, hAxb⟩ := hP
  obtain ⟨r, hrd⟩ : ∃ r : G → ℝ, r = fun g => (xb g - mulVec A xb g) / xb g := ⟨_, rfl⟩
  have hr : ∀ g, 0 < r g := fun g => by
    rw [hrd]; exact div_pos (sub_pos.mpr (hAxb g)) (hxb g)
  have hrg : ∀ g, r g * xb g = xb g - mulVec A xb g := fun g => by
    rw [hrd]; exact div_mul_cancel₀ _ (hxb g).ne'
  obtain ⟨γ₀, hγd⟩ : ∃ γ₀ : ℝ, γ₀ = Finset.univ.inf' Finset.univ_nonempty r := ⟨_, rfl⟩
  have hγ₀ : 0 < γ₀ := by
    obtain ⟨g, -, hg⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := G)) r
    rw [hγd, hg]; exact hr g
  refine ⟨γ₀ / 2, by linarith, xb, hxb, fun g => ?_⟩
  have h1 : γ₀ ≤ r g := by rw [hγd]; exact Finset.inf'_le _ (Finset.mem_univ g)
  have hAx0 : 0 ≤ mulVec A xb g :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hA g j) (hxb j).le
  have h2 : γ₀ * xb g ≤ xb g - mulVec A xb g := by
    rw [← hrg g]; exact mul_le_mul_of_nonneg_right h1 (hxb g).le
  have h3 : γ₀ * mulVec A xb g ≤ γ₀ * xb g := mul_le_mul_of_nonneg_left (hAxb g).le hγ₀.le
  have h4 := hAxb g
  nlinarith

/-- **Positive balanced growth.** A productive technology supports a path that grows at a
positive rate `γ` forever, with strictly positive stock and strictly positive consumption of
every good at every date. -/
theorem positive_balanced_growth [Nonempty G] {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ x c : G → ℝ, (∀ g, 0 < x g) ∧ (∀ g, 0 < c g) ∧
      ∀ (t : ℕ) g, mulVec A (fun g => (1 + γ) ^ (t + 1) * x g) g + (1 + γ) ^ t * c g =
        (1 + γ) ^ t * x g := by
  obtain ⟨γ, hγ, x, hx, hgr⟩ := growth_rate_exists hA hP
  refine ⟨γ, hγ, x, fun g => x g - (1 + γ) * mulVec A x g, hx,
    fun g => sub_pos.mpr (hgr g), ?_⟩
  exact (balanced_path_iff A γ x _).mpr fun g => by ring

/-- **Failure boundary.** If some row vector `q` has `q ≤ (1 + γ) q A` and `q · c > 0`, no
non-negative stock supports balanced growth at factor `1 + γ` with consumption `c`. -/
theorem no_balanced_growth {A : G → G → ℝ} {γ : ℝ} {q c : G → ℝ}
    (hqA : ∀ j, q j ≤ (1 + γ) * vecMul q A j) (hqc : 0 < ∑ g, q g * c g) :
    ¬ ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = (1 + γ) * mulVec A x g + c g := by
  have hv : ∀ j, vecMul q (fun g j => (1 + γ) * A g j) j = (1 + γ) * vecMul q A j :=
    fun j => by
      unfold vecMul; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
  have hm : ∀ (x : G → ℝ) g, mulVec (fun g j => (1 + γ) * A g j) x g =
      (1 + γ) * mulVec A x g := fun x g => by
    unfold mulVec; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rintro ⟨x, hx0, hx⟩
  exact no_reproduction (A := fun g j => (1 + γ) * A g j) (fun j => by rw [hv]; exact hqA j)
    hqc ⟨x, hx0, fun g => by rw [hm]; exact hx g⟩

end BalancedGrowth

#print axioms BalancedGrowth.balanced_path_iff
#print axioms BalancedGrowth.growth_rate_exists
#print axioms BalancedGrowth.positive_balanced_growth
#print axioms BalancedGrowth.no_balanced_growth
