/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourIncomeEffect
import VotedOwnership

/-!
# Wage-only households: labour weights derived (Stage 957)

Stages 925 and 944 took labour weights `ℓ i` as given. Using the choice of Stage 953, a household
with no non-labour income works `1 / (1 + φ_i)`, at any wage.

* `wage_free`: the chosen hours of a wage-only household are the same at every wage.
* `weights_simplex`: the normalised hours `ℓ i = e_i / ∑ e_j`, with `e_i = 1 / (1 + φ_i)`, are
  positive and sum to one.
* `weights_chosen`: `ℓ i · ∑ e_j` equals household `i`'s chosen hours, at any wage `w > 0`.
* `wage_income`: its labour income is `w / (1 + φ_i)`, proportional to the wage.

So for households without capital income, the given labour weights of earlier stages are what they
would choose, and they do not move with the wage.

**Not claimed here.** Households with capital income choose differently (Stages 954 and 958), so
for them the weights are not wage-free.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace WorkersInelastic
open LabourChoice LabourIncomeEffect VotedOwnership

variable {I : Type*} [Fintype I]

theorem wage_free (w w' φ : ℝ) (hw : 0 < w) (hw' : 0 < w') (hφ : 0 < φ) :
    lstar w 0 φ = lstar w' 0 φ := by
  rw [no_income hw hφ, no_income hw' hφ]

theorem weights_simplex [Nonempty I] (φ : I → ℝ) (hφ : ∀ i, 0 < φ i) :
    (∀ i, 0 < (1 / (1 + φ i)) / ∑ j, 1 / (1 + φ j)) ∧
      Simplex (fun i => (1 / (1 + φ i)) / ∑ j, 1 / (1 + φ j)) := by
  have he : ∀ i, 0 < 1 / (1 + φ i) := fun i => by have := hφ i; positivity
  have hS : 0 < ∑ j, 1 / (1 + φ j) := sum_pos (fun j _ => he j) univ_nonempty
  refine ⟨fun i => div_pos (he i) hS, fun i => (div_pos (he i) hS).le, ?_⟩
  rw [← sum_div, div_self hS.ne']

theorem weights_chosen [Nonempty I] (φ : I → ℝ) (hφ : ∀ i, 0 < φ i) (w : ℝ) (hw : 0 < w)
    (i : I) :
    (1 / (1 + φ i)) / (∑ j, 1 / (1 + φ j)) * (∑ j, 1 / (1 + φ j)) = lstar w 0 (φ i) := by
  have he : ∀ i, 0 < 1 / (1 + φ i) := fun i => by have := hφ i; positivity
  have hS : 0 < ∑ j, 1 / (1 + φ j) := sum_pos (fun j _ => he j) univ_nonempty
  rw [div_mul_cancel₀ _ hS.ne', no_income hw (hφ i)]

theorem wage_income (w φ : ℝ) (hw : 0 < w) (hφ : 0 < φ) : w * lstar w 0 φ = w / (1 + φ) := by
  rw [no_income hw hφ]
  ring

end WorkersInelastic

#print axioms WorkersInelastic.wage_free
#print axioms WorkersInelastic.weights_simplex
#print axioms WorkersInelastic.weights_chosen
#print axioms WorkersInelastic.wage_income
