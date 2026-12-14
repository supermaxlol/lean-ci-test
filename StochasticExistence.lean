/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ContingentOwnership
import BeliefPrices
import NegishiHetero
import OverlapHeteroExistence

/-!
# Existence of the stochastic multi-household equilibrium (Stage 1046)

Households own shares `θ i > 0` of output (`∑ θ = 1`), share the belief `π` and have log
utility. Output in state `s` is `Y s > 0`, and the claim on state `s` costs `q s = π s / Y s`.

* `budget_exact`: the allocation `c s i = θ i Y s` costs each household exactly the value of its
  endowment share, `θ i`.
* `clears`: it exhausts output in every state.
* `equilibrium_efficient`: it maximises the `θ`-weighted expected log utility over every
  allocation that exhausts output (Stage 1045). So the equilibrium exists and is efficient.

Built on earlier stages: Stage 597 through Stage 1043 for different beliefs (`representative_597`,
reused there). Stage 749's `a3_hetero` (`a3_hetero_749`): an equilibrium with reserve income
exists for any numbers of households, issues and states, with heterogeneous beliefs and joint
failure allowed. Stage 490's `overlap_hetero_exists` (`overlap_490`): existence with
overlapping generations and heterogeneous households.

**Not claimed here.** Existence for the dynamic stochastic economy with production, saving and
many households at once. That is the open item of Stage 1028 with shocks added. Status of the
block goal: PARTIAL.
-/

namespace StochasticExistence

open Finset BigOperators

variable {I S : Type*} [Fintype I] [Fintype S]

omit [Fintype I] in
theorem budget_exact {θ : I → ℝ} {π Y : S → ℝ} (hπ : ∑ s, π s = 1) (hY : ∀ s, 0 < Y s) (i : I) :
    ∑ s, π s / Y s * (θ i * Y s) = θ i := by
  have : ∀ s, π s / Y s * (θ i * Y s) = θ i * π s := fun s => by
    field_simp [(hY s).ne']
  simp_rw [this, ← Finset.mul_sum, hπ, mul_one]

omit [Fintype S] in
theorem clears {θ : I → ℝ} (hθ : ∑ i, θ i = 1) (Y : S → ℝ) (s : S) :
    ∑ i, θ i * Y s = Y s := by
  rw [← Finset.sum_mul, hθ, one_mul]

theorem equilibrium_efficient {θ : I → ℝ} {π Y : S → ℝ} {c : S → I → ℝ} (hθ0 : ∀ i, 0 < θ i)
    (hθ : ∑ i, θ i = 1) (hπ : ∀ s, 0 ≤ π s) (hY0 : ∀ s, 0 < Y s) (hc : ∀ s i, 0 < c s i)
    (hY : ∀ s, ∑ i, c s i = Y s) :
    ∑ s, π s * ∑ i, θ i * Real.log (c s i) ≤
      ∑ s, π s * ∑ i, θ i * Real.log (θ i * Y s) := by
  have h := ContingentOwnership.risk_sharing_optimal hθ0 hπ hY0 hc hY
  simpa [hθ] using h

/-- Stage 749: the reserve-income equilibrium with heterogeneous beliefs exists. -/
alias a3_hetero_749 := NegishiHetero.a3_hetero
/-- Stage 490: overlapping generations with heterogeneous households. -/
alias overlap_490 := OverlapHeteroExistence.overlap_hetero_exists

end StochasticExistence

#print axioms StochasticExistence.budget_exact
#print axioms StochasticExistence.clears
#print axioms StochasticExistence.equilibrium_efficient
#print axioms StochasticExistence.a3_hetero_749
#print axioms StochasticExistence.overlap_490
