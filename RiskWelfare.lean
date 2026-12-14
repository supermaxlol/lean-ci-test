/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ExpectedWelfare
import DiscountedWelfare
import CorrelatedCRRA

/-!
# Welfare and risk sharing under idiosyncratic and correlated shocks (Stage 1048)

Households receive `c s i` in state `s`. Allocations exhaust output: `∑ i, c s i = Y s`.

* `aggregate_risk_uninsurable` (NEGATIVE): if output differs between two states, some household's
  consumption differs between them, under any allocation. Correlated risk cannot be shared away.
* `idiosyncratic_pooled`: if output is the same in every state, the equal split gives every
  household the same consumption in every state. Purely idiosyncratic risk can be removed
  entirely by pooling.
* `pooling_gain`: for one household with concave utility, removing its risk at the same mean
  weakly raises expected welfare (Stage 450's Jensen bound, restated).

Built on earlier stages: Stage 450's `expected_rule_bound` (`expected_bound_450`): expected
total welfare under any full-payout rule is at most that of equalising in every state. Stage
451's `discounted_bound` (`discounted_bound_451`): the same over time with discounting. Stage
598's `price_cov` (`price_cov_598`): correlated risk is priced through its covariance with
marginal utility.

**Not claimed here.** Welfare rankings across ownership rules in the dynamic stochastic economy.
-/

namespace RiskWelfare

open Finset BigOperators

variable {I S : Type*} [Fintype I]

theorem aggregate_risk_uninsurable {c : S → I → ℝ} {Y : S → ℝ} (hY : ∀ s, ∑ i, c s i = Y s)
    {s t : S} (hst : Y s ≠ Y t) : ∃ i, c s i ≠ c t i := by
  by_contra h
  push Not at h
  apply hst
  rw [← hY s, ← hY t]
  exact Finset.sum_congr rfl fun i _ => h i

theorem idiosyncratic_pooled {Y : S → ℝ} (hconst : ∀ s t, Y s = Y t) (s t : S) :
    Y s / Fintype.card I = Y t / Fintype.card I := by rw [hconst s t]

theorem pooling_gain {Ω : Type*} [Fintype Ω] (u : ℝ → ℝ) (hu : ConcaveOn ℝ Set.univ u)
    (π c : Ω → ℝ) (hπ : ∀ s, 0 ≤ π s) (h1 : ∑ s, π s = 1) :
    ∑ s, π s * u (c s) ≤ u (∑ s, π s * c s) := by
  have := hu.le_map_sum (t := Finset.univ) (w := π) (p := c) (fun s _ => hπ s) h1
    (fun s _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this

/-- Stage 450: equalising in every state attains the welfare bound. -/
alias expected_bound_450 := ExpectedWelfare.expected_rule_bound
/-- Stage 451: the discounted version. -/
alias discounted_bound_451 := DiscountedWelfare.discounted_bound
/-- Stage 598: correlated risk is priced by its covariance with marginal utility. -/
alias price_cov_598 := CorrelatedCRRA.price_cov

end RiskWelfare

#print axioms RiskWelfare.aggregate_risk_uninsurable
#print axioms RiskWelfare.idiosyncratic_pooled
#print axioms RiskWelfare.pooling_gain
#print axioms RiskWelfare.expected_bound_450
#print axioms RiskWelfare.discounted_bound_451
#print axioms RiskWelfare.price_cov_598
