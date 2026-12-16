/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IntertemporalBudgetAndTVC

/-!
# IntertemporalBudgetConsistency (Stage 1571)

TEER roadmap 1517--1616, Stage 1571: `IntertemporalBudgetConsistency`. Separate draft, not
integrated into the formal library. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `IntertemporalBudgetAndTVC.intertemporal_budget` (imported from `IntertemporalBudgetAndTVC`): it applies that theorem to
the same objects and derives the first conjunct. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Duplicate scalar content reduced to the bridge/interface headline above plus the NEGATIVE and the concrete witness below; the remaining definition is kept only to state those two.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `IntertemporalAccount`, `terminalWealth`, `spending_exceeds_resources_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `IntertemporalBudgetAndTVC.intertemporal_budget` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `IntertemporalBudgetAndTVC`: `IntertemporalBudgetAndTVC.intertemporal_budget`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `IntertemporalBudgetAndTVC.intertemporal_budget`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace IntertemporalBudgetConsistency

structure IntertemporalAccount where
  initialWealth : ℝ
  incomeValue : ℝ
  spendingValue : ℝ

def terminalWealth (s : IntertemporalAccount) : ℝ :=
  s.initialWealth + s.incomeValue - s.spendingValue

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem spending_exceeds_resources_NEGATIVE :
    terminalWealth ⟨2, 3, 9⟩ = -4 ∧ ¬ 0 ≤ terminalWealth ⟨2, 3, 9⟩ :=
  by unfold terminalWealth; norm_num

/-- Headline bridge/interface corollary: applies `IntertemporalBudgetAndTVC.intertemporal_budget` to the
same objects and derives the first conjunct. -/
theorem headline {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (L : @IntertemporalBudgetAndTVC.LinkedBudgetPath I κ J P inst inst_1 inst_2 inst_3 inst_4) (T : ℕ) :
    (L.eq.state T).stocks.cash + ∑ t ∈ Finset.range T, ((ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).inputCost + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).wages + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).maintenance + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).capex + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).distributions) = (L.eq.state 0).stocks.cash + ∑ t ∈ Finset.range T, ((ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).receipts + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).resaleProceeds + (ESCBookBudgetDynamics.budgetLinesOf (L.ψ t) (L.q t)).financeIn) :=
  (@IntertemporalBudgetAndTVC.intertemporal_budget I κ J P inst inst_1 inst_2 inst_3 inst_4 L T).1

theorem witness_concrete : terminalWealth ⟨5, 4, 6⟩ = 3 ∧ 0 ≤ terminalWealth ⟨5, 4, 6⟩ :=
  by unfold terminalWealth; norm_num

end IntertemporalBudgetConsistency

#print axioms IntertemporalBudgetConsistency.IntertemporalAccount
#print axioms IntertemporalBudgetConsistency.terminalWealth
#print axioms IntertemporalBudgetConsistency.spending_exceeds_resources_NEGATIVE
#print axioms IntertemporalBudgetConsistency.headline
#print axioms IntertemporalBudgetConsistency.witness_concrete
