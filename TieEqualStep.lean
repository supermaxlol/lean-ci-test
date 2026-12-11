/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedShares

/-!
# Tied savers with equal saving fractions: one step (Stage 939)

Stage 930 showed that under a tie at the top patience, resting ownership is not pinned down by
the rest-point condition alone. This stage and the next three study the path. Let a set `S` of
households save the same fraction `q > 0` of their holdings, and let everyone else save nothing
(Stage 924: only the most patient hold). Write `m = Σ_{j ∈ S} s_j` for the savers' total share and
`c = (1 - λ) γ / n` for the equal part of issuance.

* `save_in`, `save_out`: after saving, a saver in `S` holds `s_i / m` of the carried shares and
  everyone else holds nothing.
* `diff_step`: for two savers `i, j ∈ S`, the gap after one step is `(1 + λ γ) / (1 + γ)` times
  the old gap divided by `m`.
* `mass_step`: after one step the savers hold `((1 + λ γ) + |S| c) / (1 + γ)` in total, whatever
  the start.
* `step_out`: after one step every non-saver holds the floor `c / (1 + γ)`.

**Not claimed here.** That equal saving fractions follow from the tied households' optimal plans;
Stage 919 shows any split of the capital is optimal, so this is one case among many.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace TieEqualStep
open VotedOwnership ConstrainedShares

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Saving fraction `q` on `S`, zero elsewhere. -/
def kS (S : Finset I) (q : ℝ) : I → ℝ := fun i => if i ∈ S then q else 0

omit [Fintype I] in
theorem kS_out (S : Finset I) (q : ℝ) (i : I) (hi : i ∉ S) : kS S q i = 0 := by
  simp [kS, hi]

theorem sum_kS (S : Finset I) (q : ℝ) (s : I → ℝ) :
    ∑ j, kS S q j * s j = q * ∑ j ∈ S, s j := by
  simp only [kS, ite_mul, zero_mul]
  rw [Fintype.sum_ite_mem, mul_sum]

theorem save_in (S : Finset I) (q : ℝ) (s : I → ℝ) (hq : 0 < q) (i : I) (hi : i ∈ S) :
    saveStep (kS S q) s i = s i / ∑ j ∈ S, s j := by
  simp only [saveStep]
  rw [sum_kS]
  simp only [kS, hi, ite_true]
  exact mul_div_mul_left (s i) _ hq.ne'

theorem save_out (S : Finset I) (q : ℝ) (s : I → ℝ) (i : I) (hi : i ∉ S) :
    saveStep (kS S q) s i = 0 := by
  simp only [saveStep]
  rw [kS_out S q i hi, zero_mul, zero_div]

theorem step_in (γ lam : ℝ) (S : Finset I) (q : ℝ) (s : I → ℝ) (hq : 0 < q) (i : I)
    (hi : i ∈ S) :
    stepK γ lam (kS S q) s i = ((1 + lam * γ) * (s i / ∑ j ∈ S, s j) +
      (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) := by
  simp only [stepK, issue]
  rw [save_in S q s hq i hi]

theorem step_out (γ lam : ℝ) (S : Finset I) (q : ℝ) (s : I → ℝ) (i : I) (hi : i ∉ S) :
    stepK γ lam (kS S q) s i = (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) := by
  simp only [stepK, issue]
  rw [save_out S q s i hi]
  ring

theorem diff_step (γ lam : ℝ) (S : Finset I) (q : ℝ) (s : I → ℝ) (hq : 0 < q) (i j : I)
    (hi : i ∈ S) (hj : j ∈ S) :
    stepK γ lam (kS S q) s i - stepK γ lam (kS S q) s j =
      (1 + lam * γ) / (1 + γ) * ((s i - s j) / ∑ k ∈ S, s k) := by
  rw [step_in γ lam S q s hq i hi, step_in γ lam S q s hq j hj]
  ring

theorem mass_step (γ lam : ℝ) (S : Finset I) (q : ℝ) (s : I → ℝ) (hq : 0 < q)
    (hm : 0 < ∑ j ∈ S, s j) :
    ∑ i ∈ S, stepK γ lam (kS S q) s i =
      ((1 + lam * γ) + (S.card : ℝ) * ((1 - lam) * γ / (Fintype.card I : ℝ))) / (1 + γ) := by
  rw [sum_congr rfl (fun i hi => step_in γ lam S q s hq i hi), ← sum_div, sum_add_distrib,
    ← mul_sum, ← sum_div, div_self hm.ne', sum_const, nsmul_eq_mul, mul_one]

end TieEqualStep

#print axioms TieEqualStep.kS_out
#print axioms TieEqualStep.sum_kS
#print axioms TieEqualStep.save_in
#print axioms TieEqualStep.save_out
#print axioms TieEqualStep.step_in
#print axioms TieEqualStep.step_out
#print axioms TieEqualStep.diff_step
#print axioms TieEqualStep.mass_step
