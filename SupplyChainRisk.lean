/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DebtCascade
import CorrelatedFailure
import RiskWelfare

/-!
# Supply-chain risk sharing and default transmission (Stage 1076)

Enterprises `0, 1, 2, …` form a chain, as in Stage 809. Enterprise `k` has its own revenue
`Y k ≥ 0` and passes on either a fixed debt payment (capped by what it has) or an ownership
share `a k ∈ [0, 1]` of what it has.

* `own_total_le`: ownership payments down the chain never exceed the revenue earned upstream.
  Nothing is paid that was not earned.
* `own_reaches`: if every share is positive and the first enterprise earns something, every
  enterprise downstream receives something. A bad draw is shared, not cut off.
* `debt_cut_off` (NEGATIVE for debt): with debt, a shortfall at one link pays the next creditor
  less than promised, whatever happens further down.

**Built on earlier stages.** Stage 809 gives the chain, the contagion condition
(`contagion_809`), the default pass-through (`default_passes_809`), that ownership payments never
default (`own_never_defaults_809`) and the monotonicity in revenue (`own_mono_809`,
`debt_mono_809`). Correlated failures are priced at a discount by Stage 595
(`aggregate_discount_595`); aggregate risk cannot be insured away (Stage 1048,
`aggregate_risk_1048`).

**Not claimed here.** One chain, no cycles of claims (cyclic clearing is not proved), no cost of
default.
-/

noncomputable section
open scoped BigOperators

namespace SupplyChainRisk

open DebtCascade

theorem own_total_le {Y a : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y k) (ha : ∀ k, 0 ≤ a k) (ha1 : ∀ k, a k ≤ 1) :
    ∀ n, pO Y a n ≤ ∑ k ∈ Finset.range n, Y k
  | 0 => by simp [pO]
  | n + 1 => by
    rw [Finset.sum_range_succ]
    have h1 := own_never_defaults hY ha ha1 n
    have h2 := own_total_le hY ha ha1 n
    linarith

theorem own_reaches {Y a : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y k) (ha : ∀ k, 0 < a k) (hY0 : 0 < Y 0) :
    ∀ k, 0 < pO Y a (k + 1)
  | 0 => by simp only [pO]; simpa using mul_pos (ha 0) hY0
  | k + 1 => by
    simp only [pO] at *
    exact mul_pos (ha (k + 1)) (add_pos_of_nonneg_of_pos (hY (k + 1)) (own_reaches hY ha hY0 k))

/-- **NEGATIVE for debt.** A shortfall at link `k` is passed on to the next creditor. -/
theorem debt_cut_off {Y P : ℕ → ℝ} {k : ℕ} (hk : Y k + pD Y P k < P k) :
    pD Y P (k + 1) < P k := default_passes hk

alias contagion_809 := DebtCascade.contagion_iff
alias default_passes_809 := DebtCascade.default_passes
alias own_never_defaults_809 := DebtCascade.own_never_defaults
alias own_mono_809 := DebtCascade.own_mono
alias debt_mono_809 := DebtCascade.debt_mono
alias aggregate_discount_595 := CorrelatedFailure.aggregate_discount
alias aggregate_risk_1048 := RiskWelfare.aggregate_risk_uninsurable

end SupplyChainRisk

#print axioms SupplyChainRisk.own_total_le
#print axioms SupplyChainRisk.own_reaches
#print axioms SupplyChainRisk.debt_cut_off
