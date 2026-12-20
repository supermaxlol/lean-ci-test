/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DiminishingWelfare
import GovernanceWelfare

/-!
# Taxation, redistribution and common infrastructure (Stage 1087)

Incomes `y i` of `N` households. A flat levy `τ ∈ [0, 1]` funds an equal transfer, so household
`i` ends with `post τ y i = (1 - τ) y i + τ ȳ`, where `ȳ` is mean income. A share `σ` of the
levy can instead fund common infrastructure `G = σ τ ∑ y`, used by all.

* `post_total`: the levy and transfer keep total income unchanged.
* `post_gap`: every income gap shrinks to `(1 - τ)` of what it was.
* `post_rank`: with `τ < 1` the order of incomes is kept.
* `infrastructure_budget`: transfers plus infrastructure spend exactly the levy.

**Built on earlier stages.** With concave utility, moving income from richer to poorer raises
welfare (Stage 362, `pigou_dalton_362`) and equal division maximises it (`equal_max_362`).
Pro-rata payouts reward contribution and equal payouts do not (Stage 432, `pro_rata_432`,
`equal_no_incentive_432`).

**Not claimed here.** How the levy changes effort or saving; no optimal levy is derived.
-/

noncomputable section
open scoped BigOperators

namespace TaxRedistribution

variable {ι : Type*} [Fintype ι]

def mean (y : ι → ℝ) : ℝ := (∑ j, y j) / Fintype.card ι

def post (τ : ℝ) (y : ι → ℝ) (i : ι) : ℝ := (1 - τ) * y i + τ * mean y

theorem post_total [Nonempty ι] (τ : ℝ) (y : ι → ℝ) : ∑ i, post τ y i = ∑ i, y i := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold post mean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp; ring

theorem post_gap (τ : ℝ) (y : ι → ℝ) (i j : ι) : post τ y i - post τ y j = (1 - τ) * (y i - y j) := by
  unfold post; ring

theorem post_rank {τ : ℝ} (hτ : τ < 1) {y : ι → ℝ} {i j : ι} (h : y i ≤ y j) :
    post τ y i ≤ post τ y j := by
  have := post_gap τ y j i
  nlinarith

theorem infrastructure_budget (σ τ Y : ℝ) : (1 - σ) * τ * Y + σ * τ * Y = τ * Y := by ring

alias pigou_dalton_362 := DiminishingWelfare.pigou_dalton
alias equal_max_362 := DiminishingWelfare.equal_maximises
alias pro_rata_432 := GovernanceWelfare.pro_rata_incentive
alias equal_no_incentive_432 := GovernanceWelfare.equal_no_incentive

/-- Connect witness (Stage 1087): `post_total` and `post_rank` at `τ = 1 / 2`,
incomes `![0, 10]`: redistribution preserves the total `10` and the poorer
household stays no richer after tax. -/
theorem witness_post_total :
    (∑ i, post (1 / 2) ![0, 10] i) = 10 ∧
      post (1 / 2) ![0, 10] 0 ≤ post (1 / 2) ![0, 10] 1 := by
  refine ⟨?_, post_rank (by norm_num) (by norm_num)⟩
  have h := post_total (ι := Fin 2) (1 / 2) ![0, 10]
  norm_num [Fin.sum_univ_two] at h ⊢
  exact h

/-- Connect NEGATIVE (Stage 1087): dropping the named hypothesis `hτ`
(`τ < 1`) in the same model breaks `post_rank`: at `τ = 2` the ranking
reverses, post-tax incomes are `10` and `0`. -/
theorem post_rank_NEGATIVE : ¬ post 2 ![0, 10] 0 ≤ post 2 ![0, 10] 1 := by
  norm_num [post, mean, Fin.sum_univ_two]

end TaxRedistribution

#print axioms TaxRedistribution.post_total
#print axioms TaxRedistribution.post_gap
#print axioms TaxRedistribution.post_rank
#print axioms TaxRedistribution.infrastructure_budget
#print axioms TaxRedistribution.witness_post_total
#print axioms TaxRedistribution.post_rank_NEGATIVE
