/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ProductiveNetwork
import ClaimantHouseholds

/-!
# Ownership and finance across enterprises (Stage 1075)

Enterprises `G` own shares of each other. `C g j ≥ 0` is the share of enterprise `j` held by
enterprise `g`, and the rest `o j = 1 - ∑ g C g j` is held by households. Each enterprise has its
own operating income `y g ≥ 0`. Its gross value counts its own income plus its holdings:
`V g = y g + ∑ j C g j V j`.

* `values_exist_unique`: if the cross-holding matrix is productive (some strictly positive
  valuation exceeds what holdings alone would give), gross values exist, are non-negative and
  are unique.
* `no_double_count`: what households hold, `∑ j o j V j`, equals total operating income
  `∑ g y g`. Cross-holdings inflate gross values but add nothing to what outside owners own.
* `gross_exceeds`: total gross value is at least total operating income.

**Built on earlier stages.** Existence and uniqueness are Stage 1070's network result applied
to the holding matrix. Outside claimants with column shares that sum to one are Stage 776
(`col_sum_776`, `income_kept_776`).

**Not claimed here.** No trading of the cross-holdings and no control rights; values are
accounting values.
-/

noncomputable section
open scoped BigOperators

namespace EnterpriseOwnership

open SelfReproduction

variable {G : Type*} [Fintype G]

theorem values_exist_unique {C : G → G → ℝ} (hC : ∀ g j, 0 ≤ C g j) (hP : Productive C)
    {y : G → ℝ} (hy : ∀ g, 0 ≤ y g) :
    ∃! V : G → ℝ, (∀ g, 0 ≤ V g) ∧ ∀ g, V g = mulVec C V g + y g :=
  ProductiveNetwork.network_output hC hP hy

/-- Household share of enterprise `j`. -/
def outside (C : G → G → ℝ) (j : G) : ℝ := 1 - ∑ g, C g j

/-- **No double counting.** -/
theorem no_double_count {C : G → G → ℝ} {y V : G → ℝ}
    (hV : ∀ g, V g = mulVec C V g + y g) :
    ∑ j, outside C j * V j = ∑ g, y g := by
  have h := ProductiveNetwork.value_added_identity (fun _ => (1 : ℝ)) hV
  unfold ProductiveNetwork.valueAdded vecMul at h
  simp only [one_mul] at h
  exact h

theorem gross_exceeds {C : G → G → ℝ} (hC : ∀ g j, 0 ≤ C g j) {y V : G → ℝ}
    (hV0 : ∀ g, 0 ≤ V g) (hV : ∀ g, V g = mulVec C V g + y g) :
    ∑ g, y g ≤ ∑ g, V g := by
  apply Finset.sum_le_sum
  intro g _
  have : 0 ≤ mulVec C V g := Finset.sum_nonneg fun j _ => mul_nonneg (hC g j) (hV0 j)
  linarith [hV g]

alias col_sum_776 := ClaimantHouseholds.col_sum
alias income_kept_776 := ClaimantHouseholds.income_kept

end EnterpriseOwnership

#print axioms EnterpriseOwnership.values_exist_unique
#print axioms EnterpriseOwnership.no_double_count
#print axioms EnterpriseOwnership.gross_exceeds
