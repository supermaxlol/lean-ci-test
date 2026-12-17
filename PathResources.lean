/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DepreciationWage

/-!
# Resources balance at every date, from any holdings (Stage 943)

Stage 927 checked the goods market only at the stationary state. This stage checks it at every
date, for any capital holdings and any saving choices.

At a date, household `i` holds capital `k i ≥ 0`. Total capital is `K = ∑ k i > 0`. Output is
`Y = A K^α`. Each household earns the gross return `R(K) = 1 - δ + α A K^(α-1)` on its capital and
a wage `ℓ i · w(K)`, with `w(K) = (1 - α) A K^α` and labour weights summing to one. It then chooses
next-date holdings `k' i` and consumes the rest: `c i = R(K) k i + ℓ i w(K) - k' i`.

* `income_total`: total household income is `(1 - δ) K + Y`. Production pays out exactly what it
  makes, and the undepreciated stock comes back to its owners.
* `accumulation`: so for any choices, `∑ k' = (1 - δ) K + (Y - C)`. The capital identity is not
  assumed. It follows from the budgets.
* `net_income`: income net of the capital held is `Y - δ K`, net product.
* `path_accumulation`: along any path of holdings with positive total, the identity holds at every
  date.
* `share_simplex`: ownership shares `k i / K` lie in the simplex at every date.

So the goods market clears at every date by aggregation of budgets, with no stationarity.

**Not claimed here.** That the choices are optimal, or that consumption stays non-negative. Those
are the household problem, not the accounting.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace PathResources
open ModifiedGoldenRule WageGrant DepreciationGolden

variable {I : Type*} [Fintype I]

/-- Income of household `i` at holdings `k`. -/
def income (α A δ : ℝ) (ℓ k : I → ℝ) (i : I) : ℝ :=
  rgross α A δ (∑ j, k j) * k i + ℓ i * wage α A (∑ j, k j)

/-- Consumption of household `i` when it moves from holdings `k` to `k'`. -/
def consumption (α A δ : ℝ) (ℓ k k' : I → ℝ) (i : I) : ℝ :=
  income α A δ ℓ k i - k' i

theorem income_total (α A δ : ℝ) (ℓ k : I → ℝ) (hK : 0 < ∑ j, k j) (hℓ : ∑ i, ℓ i = 1) :
    ∑ i, income α A δ ℓ k i = (1 - δ) * (∑ j, k j) + A * (∑ j, k j) ^ α := by
  unfold income
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, hℓ, one_mul]
  have := euler_exhaust α A (∑ j, k j) hK
  unfold rgross
  linear_combination this

theorem accumulation (α A δ : ℝ) (ℓ k k' : I → ℝ) (hK : 0 < ∑ j, k j) (hℓ : ∑ i, ℓ i = 1) :
    ∑ i, k' i = (1 - δ) * (∑ j, k j) +
      (A * (∑ j, k j) ^ α - ∑ i, consumption α A δ ℓ k k' i) := by
  unfold consumption
  rw [sum_sub_distrib, income_total α A δ ℓ k hK hℓ]
  ring

theorem net_income (α A δ : ℝ) (ℓ k : I → ℝ) (hK : 0 < ∑ j, k j) (hℓ : ∑ i, ℓ i = 1) :
    ∑ i, (income α A δ ℓ k i - k i) = A * (∑ j, k j) ^ α - δ * (∑ j, k j) := by
  rw [sum_sub_distrib, income_total α A δ ℓ k hK hℓ]
  ring

theorem path_accumulation (α A δ : ℝ) (ℓ : I → ℝ) (kp : ℕ → I → ℝ)
    (hK : ∀ t, 0 < ∑ j, kp t j) (hℓ : ∑ i, ℓ i = 1) (t : ℕ) :
    ∑ i, kp (t + 1) i = (1 - δ) * (∑ j, kp t j) +
      (A * (∑ j, kp t j) ^ α - ∑ i, consumption α A δ ℓ (kp t) (kp (t + 1)) i) :=
  accumulation α A δ ℓ (kp t) (kp (t + 1)) (hK t) hℓ

theorem share_simplex (k : I → ℝ) (hk : ∀ i, 0 ≤ k i) (hK : 0 < ∑ j, k j) :
    (∀ i, 0 ≤ k i / ∑ j, k j) ∧ ∑ i, k i / ∑ j, k j = 1 := by
  refine ⟨fun i => div_nonneg (hk i) hK.le, ?_⟩
  rw [← sum_div, div_self hK.ne']

/-- Concrete witness. One household, capital share zero, productivity two,
depreciation one half, labour weight one and capital four. Total income is
four, by `income_total`. -/
theorem income_total_witness :
    ∑ i : Fin 1, income 0 2 (1 / 2) (fun _ => 1) (fun _ => 4) i = 4 := by
  have h := income_total (I := Fin 1) 0 2 (1 / 2) (fun _ => 1) (fun _ => 4)
    (by simp) (by simp)
  norm_num at h ⊢
  exact h

/-- NEGATIVE. Drop the hypothesis that labour weights sum to one. With
labour weight zero at the same numbers, total income is two, not four, so
the income identity fails. -/
theorem income_total_NEGATIVE :
    ∑ i : Fin 1, income 0 2 (1 / 2) (fun _ => 0) (fun _ => 4) i ≠ 4 := by
  simp [income, rgross, mpk]

/-- Composition with Stage 923. Net household income in this stage and the
stationary consumption total of `DepreciationWage.resources_d` are the same
net product, at the same technology and total capital. -/
theorem net_income_resources_composition [DecidableEq I] [Nonempty I]
    (α A δ : ℝ) (ℓ k : I → ℝ) (i0 : I) (hK : 0 < ∑ j, k j)
    (hℓ : ∑ i, ℓ i = 1) :
    ∑ i, (income α A δ ℓ k i - k i) = A * (∑ j, k j) ^ α - δ * (∑ j, k j) ∧
    ∑ i, ((if i = i0 then (rgross α A δ (∑ j, k j) - 1) * (∑ j, k j) else 0) +
        wage α A (∑ j, k j) / (Fintype.card I : ℝ)) =
      A * (∑ j, k j) ^ α - δ * (∑ j, k j) :=
  ⟨net_income α A δ ℓ k hK hℓ,
    DepreciationWage.resources_d α A δ (∑ j, k j) i0 hK⟩


end PathResources

#print axioms PathResources.income_total
#print axioms PathResources.accumulation
#print axioms PathResources.net_income
#print axioms PathResources.path_accumulation
#print axioms PathResources.share_simplex
#print axioms PathResources.income_total_witness
#print axioms PathResources.income_total_NEGATIVE
#print axioms PathResources.net_income_resources_composition
