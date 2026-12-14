/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import GovernanceWelfare
import ConstitutionEquilibrium

/-!
# Comparing governance systems (Stage 1088)

A payout `T` is shared among `N` holders with ownership shares `x` (summing to one) by a mixed
rule: a part `1 - μ` pro rata and a part `μ` equally, `μ ∈ [0, 1]`.

* `mix_total`: every rule in the family pays out exactly `T`.
* `mix_floor`: every holder gets at least `μ T / N`.
* `mix_gap`: the difference between two holders is `(1 - μ) T` times the difference in their
  shares. This is the reward for holding more.
* `mix_tradeoff` (NEGATIVE): the guaranteed floor per holder times `N`, plus the reward rate,
  is always `T`. A rule cannot raise both.

**Built on earlier stages.** Pure pro-rata and pure equal payouts are the two ends (Stage 432,
`pro_rata_not_utilitarian_432`, `equal_violates_rights_432`, `full_payout_432`). A constitution
setting these rules together exists (Stage 806, `constitution_806`).

**Not claimed here.** Which `μ` is best; that depends on welfare weights this stage does not fix.
-/

noncomputable section
open scoped BigOperators

namespace GovernanceComparison

variable {ι : Type*} [Fintype ι]

def mix (μ T : ℝ) (x : ι → ℝ) (i : ι) : ℝ := (1 - μ) * T * x i + μ * T / Fintype.card ι

theorem mix_total [Nonempty ι] {x : ι → ℝ} (hx : ∑ i, x i = 1) (μ T : ℝ) :
    ∑ i, mix μ T x i = T := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mix
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp; ring

theorem mix_floor {μ T : ℝ} (hμ : μ ≤ 1) (hT : 0 ≤ T) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    μ * T / Fintype.card ι ≤ mix μ T x i := by
  unfold mix
  have : 0 ≤ (1 - μ) * T * x i := mul_nonneg (mul_nonneg (by linarith) hT) (hx i)
  linarith

theorem mix_gap (μ T : ℝ) (x : ι → ℝ) (i j : ι) :
    mix μ T x i - mix μ T x j = (1 - μ) * T * (x i - x j) := by
  unfold mix; ring

/-- **NEGATIVE.** -/
theorem mix_tradeoff [Nonempty ι] (μ T : ℝ) :
    (Fintype.card ι : ℝ) * (μ * T / Fintype.card ι) + (1 - μ) * T = T := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp; ring

alias pro_rata_not_utilitarian_432 := GovernanceWelfare.pro_rata_not_utilitarian
alias equal_violates_rights_432 := GovernanceWelfare.equal_violates_rights
alias full_payout_432 := GovernanceWelfare.full_payout_pareto
alias constitution_806 := ConstitutionEquilibrium.constitution_exists

end GovernanceComparison

#print axioms GovernanceComparison.mix_total
#print axioms GovernanceComparison.mix_floor
#print axioms GovernanceComparison.mix_gap
#print axioms GovernanceComparison.mix_tradeoff
