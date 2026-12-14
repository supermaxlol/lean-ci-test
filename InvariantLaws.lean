/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import MarkovShocks
import StationaryLaw
import StationaryUnique
import ShareLawConvergence
import ErgodicShares

/-!
# Stationary distributions and invariant measures (Stage 1047)

For a Markov kernel `P` on finitely many states (Stage 1040), a law `μ` is stationary when
`∑ s, μ s P s s' = μ s'`.

* `stationary_convex`: mixtures of stationary laws are stationary, so the stationary laws form a
  convex set.
* `uniform_doubly`: when every column of `P` also sums to one, the uniform law is stationary.
* `two_state_law`: the two-state shock of Stage 1041 has the stationary law
  `(q / (p + q), p / (p + q))`.

Built on earlier stages, for the share chain itself: Stage 613's `stationary`
(`share_law_613`): the share process has a stationary law. Stage 614's `unique`
(`share_law_unique_614`): it is unique above the floor. Stage 615's `converge`
(`share_law_converge_615`): the forward chain converges to it in law from every start. Stage
638's `share_one_ae` (`ergodic_share_638`): with dependent ergodic returns and no contributions,
the type with the largest long-run log return takes the whole share almost surely.

**Not claimed here.** Existence of a stationary law for every finite kernel (only the cases
above). Rates of convergence for the share chain.
-/

namespace InvariantLaws

open Finset BigOperators

variable {S : Type*} [Fintype S]

/-- `μ` is stationary for `P`. -/
def Stationary (P : S → S → ℝ) (μ : S → ℝ) : Prop := ∀ s', ∑ s, μ s * P s s' = μ s'

theorem stationary_convex {P : S → S → ℝ} {μ ν : S → ℝ} (hμ : Stationary P μ)
    (hν : Stationary P ν) (a : ℝ) :
    Stationary P fun s => a * μ s + (1 - a) * ν s := by
  intro s'
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hμ s', hν s']

theorem uniform_doubly {P : S → S → ℝ} (hcol : ∀ s', ∑ s, P s s' = 1) (c : ℝ) :
    Stationary P fun _ => c := by
  intro s'; rw [← Finset.mul_sum, hcol, mul_one]

theorem two_state_law {p q : ℝ} (h : 0 < p + q) :
    Stationary (MarkovShocks.kernel p q) ![q / (p + q), p / (p + q)] := by
  intro s'
  fin_cases s' <;> simp [MarkovShocks.kernel, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Stage 613: the share process has a stationary law. -/
alias share_law_613 := StationaryLaw.stationary
/-- Stage 614: it is unique above the floor. -/
alias share_law_unique_614 := StationaryUnique.unique
/-- Stage 615: convergence in law from every start. -/
alias share_law_converge_615 := ShareLawConvergence.converge
/-- Stage 638: dependent ergodic returns, one type takes all without contributions. -/
alias ergodic_share_638 := ErgodicShares.share_one_ae

end InvariantLaws

#print axioms InvariantLaws.stationary_convex
#print axioms InvariantLaws.uniform_doubly
#print axioms InvariantLaws.two_state_law
#print axioms InvariantLaws.share_law_613
#print axioms InvariantLaws.share_law_unique_614
#print axioms InvariantLaws.share_law_converge_615
#print axioms InvariantLaws.ergodic_share_638
