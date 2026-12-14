/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ProductiveNetwork
import SupplyChainRisk

/-!
# Network resilience (Stage 1078)

A productive network `A` serves final demand `c` with the gross output `x = A x + c` of
Stage 1070.

* `output_mono_demand`: if demand rises in every good, gross output rises in every good. A demand
  shock moves output in its own direction everywhere; it never sets off a fall elsewhere.
* `demand_drop_bounded`: after a fall in demand, output stays non-negative and never rises.
* `output_mono_technology`: if a productive technology `A'` needs at least as much of every
  input as `A`, it needs at least as much gross output to serve the same demand. An input-supply
  shock that raises requirements raises gross output needs everywhere.
* `unproductive_fails` (NEGATIVE): if a shock makes some row vector `q` have `q A ≥ q` with
  `q · c > 0`, no output serves the demand at all.

**Built on earlier stages.** Uniqueness and the fixed-point lemma are Stage 1070. The failure
side is Stage 876 (`no_output_876`). Ownership chains never default while debt chains pass
shortfalls on (Stage 1076, `own_reaches_1076`, `debt_cut_off_1076`).

**Not claimed here.** No quantity bound on the size of the response, no rerouting of inputs,
fixed coefficients.
-/

noncomputable section
open scoped BigOperators

namespace NetworkResilience

open SelfReproduction

variable {G : Type*} [Fintype G]

theorem output_mono_demand {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c c' x x' : G → ℝ} (hcc : ∀ g, c g ≤ c' g)
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g) (g : G) :
    x g ≤ x' g := by
  have := ProductiveNetwork.fixed_nonpos hA hP (d := fun h => x h - x' h) (fun h => by
    rw [ProductiveNetwork.mulVec_sub, hx h, hx' h]
    have := hcc h
    rw [← hx h, ← hx' h] at *
    linarith [hx h, hx' h]) g
  linarith

theorem demand_drop_bounded {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c c' x x' : G → ℝ} (hc' : ∀ g, 0 ≤ c' g) (hcc : ∀ g, c' g ≤ c g)
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g) (g : G) :
    0 ≤ x' g ∧ x' g ≤ x g := by
  refine ⟨?_, output_mono_demand hA hP hcc hx' hx g⟩
  obtain ⟨y, hy0, hy⟩ := leontief_solution hA hP hc'
  rw [ProductiveNetwork.leontief_unique hA hP hx' hy]
  exact hy0 g

theorem output_mono_technology {A A' : G → G → ℝ} (hA' : ∀ g j, 0 ≤ A' g j)
    (hP' : Productive A') (hAA : ∀ g j, A g j ≤ A' g j)
    {c x x' : G → ℝ} (hx0 : ∀ g, 0 ≤ x g)
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A' x' g + c g) (g : G) :
    x g ≤ x' g := by
  have hle : ∀ h, mulVec A x h ≤ mulVec A' x h := fun h =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAA h j) (hx0 j)
  have := ProductiveNetwork.fixed_nonpos hA' hP' (d := fun h => x h - x' h) (fun h => by
    rw [ProductiveNetwork.mulVec_sub]
    have e1 := hx h
    have e2 := hx' h
    have e3 := hle h
    linarith) g
  linarith

/-- **NEGATIVE.** -/
theorem unproductive_fails {A : G → G → ℝ} {q c : G → ℝ}
    (hqA : ∀ j, q j ≤ vecMul q A j) (hqc : 0 < ∑ g, q g * c g) :
    ¬ ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g :=
  no_reproduction hqA hqc

alias no_output_876 := SelfReproduction.no_reproduction
alias own_reaches_1076 := SupplyChainRisk.own_reaches
alias debt_cut_off_1076 := SupplyChainRisk.debt_cut_off

end NetworkResilience

#print axioms NetworkResilience.output_mono_demand
#print axioms NetworkResilience.demand_drop_bounded
#print axioms NetworkResilience.output_mono_technology
#print axioms NetworkResilience.unproductive_fails
