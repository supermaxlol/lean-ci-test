/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ESCBookBudgetDynamics

/-!
# FinancialViabilityCharacterisation (Stage 1576)

TEER roadmap 1517--1616, Stage 1576: `FinancialViabilityCharacterisation`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `ESCBookBudgetDynamics.solvency_preserved` (imported from `ESCBookBudgetDynamics`): it applies that theorem to
the same objects and derives the first-and-last conjuncts of the 5-fold conjunction. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `ViabilityMargins`, `weakestViabilityMargin`, `weakest_le_financial`, `weakest_le_physical`, `weakest_pos_of_both`, `finance_without_physical_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `ESCBookBudgetDynamics.solvency_preserved` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `ESCBookBudgetDynamics`: `ESCBookBudgetDynamics.solvency_preserved`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `ESCBookBudgetDynamics.solvency_preserved`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace FinancialViabilityCharacterisation

structure ViabilityMargins where
  availableFinance : ℝ
  requiredFinance : ℝ
  physicalCapacity : ℝ
  physicalNeed : ℝ

def weakestViabilityMargin (s : ViabilityMargins) : ℝ :=
  min (s.availableFinance - s.requiredFinance) (s.physicalCapacity - s.physicalNeed)

theorem weakest_le_financial (s : ViabilityMargins) :
    weakestViabilityMargin s ≤ s.availableFinance - s.requiredFinance :=
  min_le_left _ _

theorem weakest_le_physical (s : ViabilityMargins) :
    weakestViabilityMargin s ≤ s.physicalCapacity - s.physicalNeed :=
  min_le_right _ _

theorem weakest_pos_of_both (s : ViabilityMargins) :
    s.requiredFinance < s.availableFinance → s.physicalNeed < s.physicalCapacity → 0 < weakestViabilityMargin s :=
  by intro h1 h2; unfold weakestViabilityMargin; exact lt_min (by linarith) (by linarith)

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem finance_without_physical_NEGATIVE :
    weakestViabilityMargin ⟨10, 4, 3, 5⟩ = -2 ∧ ¬ 0 < weakestViabilityMargin ⟨10, 4, 3, 5⟩ :=
  by unfold weakestViabilityMargin; norm_num

/-- Headline bridge/interface corollary: applies `ESCBookBudgetDynamics.solvency_preserved` to the
same objects and derives the first-and-last conjuncts of the 5-fold conjunction. -/
theorem headline {J : Type*} (ψ : ℝ) (q : ESCBookBudgetDynamics.ClearingQuantities J) (s : ESCBookBudgetDynamics.DatedStocks J) (h1 : 0 ≤ s.reserve) (h2 : s.reserve ≤ s.cash) (h3 : q.reserveIn - q.reserveDraw ≤ ESCBookBudgetDynamics.netOf (ESCBookBudgetDynamics.budgetLinesOf ψ q)) (h4 : q.reserveDraw ≤ s.reserve + q.reserveIn) (h5 : -(s.cash - s.reserve) ≤ ESCBookBudgetDynamics.netOf (ESCBookBudgetDynamics.budgetLinesOf ψ q)) (h6 : 0 ≤ s.escrow) (h7 : q.escrowOut ≤ s.escrow + q.escrowIn) :
    0 ≤ (ESCBookBudgetDynamics.stepStocks ψ q s).reserve ∧ (ESCBookBudgetDynamics.stepStocks ψ q { cash := s.cash, reserve := s.reserve, receivables := s.receivables, escrow := 0, serviceable := s.serviceable, hist := s.hist, dispute := s.dispute }).cash = (ESCBookBudgetDynamics.stepStocks ψ q s).cash :=
  by
  have h := (@ESCBookBudgetDynamics.solvency_preserved J ψ q s h1 h2 h3 h4 h5 h6 h7)
  exact ⟨h.1, h.2.2.2.2⟩

theorem witness_concrete : weakestViabilityMargin ⟨10, 4, 9, 5⟩ = 4 ∧ 0 < weakestViabilityMargin ⟨10, 4, 9, 5⟩ :=
  by unfold weakestViabilityMargin; norm_num

end FinancialViabilityCharacterisation

#print axioms FinancialViabilityCharacterisation.ViabilityMargins
#print axioms FinancialViabilityCharacterisation.weakestViabilityMargin
#print axioms FinancialViabilityCharacterisation.weakest_le_financial
#print axioms FinancialViabilityCharacterisation.weakest_le_physical
#print axioms FinancialViabilityCharacterisation.weakest_pos_of_both
#print axioms FinancialViabilityCharacterisation.finance_without_physical_NEGATIVE
#print axioms FinancialViabilityCharacterisation.headline
#print axioms FinancialViabilityCharacterisation.witness_concrete
