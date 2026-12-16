/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IntertemporalBudgetAndTVC

/-!
# IntertemporalBudgetConsistency (Stage 1571)

TEER roadmap 1517--1616, Stage 1571: `IntertemporalBudgetConsistency`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed intertemporal budget/TVC is cited whole; dated budget lines are not redefined.

**Results.**

* `IntertemporalAccount`
* `terminalWealth`
* `terminalWealth_nonneg`
* `spending_le_of_terminal_nonneg`
* `terminalWealth_eq_initial`
* `spending_exceeds_resources_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** initial wealth and the present values of income and spending.
**Derived:** terminal wealth and the no-negative-terminal-wealth criterion, the NEGATIVE, and the witness arithmetic.

**Built on.** `IntertemporalBudgetAndTVC`: `intertemporal_budget` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No transversality or no-bubble claim beyond the cited landed leg. Witness numbers are stated numbers,
not measurements.
-/

namespace IntertemporalBudgetConsistency

noncomputable section

structure IntertemporalAccount where
  initialWealth : ℝ
  incomeValue : ℝ
  spendingValue : ℝ

def terminalWealth (s : IntertemporalAccount) : ℝ :=
  s.initialWealth + s.incomeValue - s.spendingValue

theorem terminalWealth_nonneg (s : IntertemporalAccount) :
    s.spendingValue ≤ s.initialWealth + s.incomeValue → 0 ≤ terminalWealth s :=
  by intro h; unfold terminalWealth; linarith

theorem spending_le_of_terminal_nonneg (s : IntertemporalAccount) :
    0 ≤ terminalWealth s → s.spendingValue ≤ s.initialWealth + s.incomeValue :=
  by intro h; unfold terminalWealth at h; linarith

theorem terminalWealth_eq_initial (s : IntertemporalAccount) :
    s.incomeValue = s.spendingValue → terminalWealth s = s.initialWealth :=
  by intro h; unfold terminalWealth; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem spending_exceeds_resources_NEGATIVE :
    terminalWealth ⟨2, 3, 9⟩ = -4 ∧ ¬ 0 ≤ terminalWealth ⟨2, 3, 9⟩ :=
  by unfold terminalWealth; norm_num

/-- Cited landed leg, whole: `IntertemporalBudgetAndTVC.intertemporal_budget`, imported not
re-derived. -/
abbrev cited_leg := @IntertemporalBudgetAndTVC.intertemporal_budget

theorem headline (s : IntertemporalAccount) :
    s.spendingValue ≤ s.initialWealth + s.incomeValue → 0 ≤ terminalWealth s ∧ s.spendingValue ≤ s.initialWealth + s.incomeValue := by
  intro h; exact ⟨terminalWealth_nonneg s h, spending_le_of_terminal_nonneg s (terminalWealth_nonneg s h)⟩

theorem witness_concrete : terminalWealth ⟨5, 4, 6⟩ = 3 ∧ 0 ≤ terminalWealth ⟨5, 4, 6⟩ :=
  by unfold terminalWealth; norm_num

#print axioms IntertemporalBudgetConsistency.IntertemporalAccount
#print axioms IntertemporalBudgetConsistency.terminalWealth
#print axioms IntertemporalBudgetConsistency.terminalWealth_nonneg
#print axioms IntertemporalBudgetConsistency.spending_le_of_terminal_nonneg
#print axioms IntertemporalBudgetConsistency.terminalWealth_eq_initial
#print axioms IntertemporalBudgetConsistency.spending_exceeds_resources_NEGATIVE
#print axioms IntertemporalBudgetConsistency.cited_leg
#print axioms IntertemporalBudgetConsistency.headline
#print axioms IntertemporalBudgetConsistency.witness_concrete

end

end IntertemporalBudgetConsistency
