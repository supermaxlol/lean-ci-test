/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import NetworkResilience
import EnterpriseOwnership
import BalancedGrowth
import GrowingFundedEquilibrium
import EnergyFundEquilibrium

/-!
# Integrated network equilibrium (Stage 1079)

A productive input-output network `A` with labour coefficients `l`, a wage `w ≥ 0` and a residual
return `π ≥ 0` to owners of the inputs advanced.

* `network_equilibrium`: if `A` is productive and `(1 + π) A` is productive by rows, then for
  every non-negative final demand `c` there is exactly one gross output `x` serving it, and there
  are non-negative ownership prices `p` with `p j = (1 + π) (p A) j + w l j`.
* `income_identity`: at those prices and that output, the value of final demand equals owners'
  residual income `π ∑ (p A) j x j` plus wages `w ∑ l j x j`. There is no third claimant: no
  interest is paid to anyone.
* `owners_get_residual`: owners of process `j` receive exactly `(1 + π)` times what they advance.

**Built on earlier stages.** Uniqueness and the value-added identity are Stage 1070; resilience is
Stage 1078; cross-holdings add nothing to outside ownership (Stage 1075, `no_double_count_1075`).
The households' side of this network, with log tastes and patience `β (1 + π) = 1`, is the
stationary ownership equilibrium of Stage 878 (`stationary_878`). Balanced growth at a positive
rate is Stage 879 (`balanced_growth_879`), and a growing economy with a fund that owns enterprises
is Stage 880 (`growing_funded_880`). The energy fund is Stage 817 (`energy_fund_817`).

**Status: PARTIAL for the roadmap goal.** This stage composes the network side with the earlier
household results by reference. It does not prove a single theorem in which many enterprises,
cross-holdings, factor choice and household saving are all chosen at once.

**Not claimed here.** Fixed coefficients; the return `π` and the wage `w` are given here, as in
Stage 876.
-/

noncomputable section
open scoped BigOperators

namespace IntegratedNetwork

open SelfReproduction

variable {G : Type*} [Fintype G]

theorem network_equilibrium {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {π : ℝ} (hπ : 0 ≤ π) (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j) {c : G → ℝ} (hc : ∀ g, 0 ≤ c g) :
    (∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g) ∧
    ∃ p : G → ℝ, (∀ j, 0 ≤ p j) ∧ ∀ j, p j = (1 + π) * vecMul p A j + w * l j :=
  ⟨ProductiveNetwork.network_output hA hP hc, ownership_prices hA hπ hPπ hw hl⟩

theorem income_identity {A : G → G → ℝ} {π w : ℝ} {l p c x : G → ℝ}
    (hp : ∀ j, p j = (1 + π) * vecMul p A j + w * l j)
    (hx : ∀ g, x g = mulVec A x g + c g) :
    ∑ g, p g * c g = π * ∑ j, vecMul p A j * x j + w * ∑ j, l j * x j := by
  rw [← ProductiveNetwork.value_added_identity p hx, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ProductiveNetwork.valueAdded
  rw [hp j]; ring

theorem owners_get_residual {A : G → G → ℝ} {π w : ℝ} {l p : G → ℝ}
    (hp : ∀ j, p j = (1 + π) * vecMul p A j + w * l j) (j : G) :
    p j - w * l j = (1 + π) * vecMul p A j :=
  owner_receipt hp j

alias no_double_count_1075 := EnterpriseOwnership.no_double_count
alias resilience_1078 := NetworkResilience.output_mono_demand
alias stationary_878 := StationaryOwnershipEquilibrium.stationary_ownership_equilibrium
alias balanced_growth_879 := BalancedGrowth.positive_balanced_growth
alias growing_funded_880 := GrowingFundedEquilibrium.growing_funded_equilibrium
alias energy_fund_817 := EnergyFundEquilibrium.fund_equilibrium

end IntegratedNetwork

#print axioms IntegratedNetwork.network_equilibrium
#print axioms IntegratedNetwork.income_identity
#print axioms IntegratedNetwork.owners_get_residual
