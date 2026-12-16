/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ESCBookBudgetDynamics

/-!
# FinancialViabilityCharacterisation (Stage 1576)

TEER roadmap 1517--1616, Stage 1576: `FinancialViabilityCharacterisation`. Integrated stage. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `ESCBookBudgetDynamics.solvency_preserved` (imported from `ESCBookBudgetDynamics`): it extracts next-date reserve non-negativity and escrow-independence of cash from solvency preservation. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: cash `10`, reserve `2`, escrow `1`, next reserve `3`.

**NEGATIVE.** `reserve_draw_bound_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: reserve draw `10` against reserve plus reserve-in `4` gives next reserve `-6`.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `reserve_draw_bound_dropped_NEGATIVE` above. Composition: the `headline` proof applies `ESCBookBudgetDynamics.solvency_preserved`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `witnessStocks`, `witnessQuantities`, `headline`, `reserve_draw_bound_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `ViabilityMargins`, `weakestViabilityMargin`, `weakest_le_financial`, `weakest_le_physical`, `weakest_pos_of_both`; replaced `finance_without_physical_NEGATIVE` with `reserve_draw_bound_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `ESCBookBudgetDynamics.solvency_preserved` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `ESCBookBudgetDynamics`: `ESCBookBudgetDynamics.solvency_preserved`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** a full financial-viability characterisation joining physical and institutional margins.

**Not claimed.** No new proof of `ESCBookBudgetDynamics.solvency_preserved`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace FinancialViabilityCharacterisation

/-- Headline bridge/interface corollary: applies
`ESCBookBudgetDynamics.solvency_preserved` to the same objects. -/
theorem headline {J : Type*} (ψ : ℝ) (q : ESCBookBudgetDynamics.ClearingQuantities J) (s : ESCBookBudgetDynamics.DatedStocks J) (h1 : 0 ≤ s.reserve) (h2 : s.reserve ≤ s.cash) (h3 : q.reserveIn - q.reserveDraw ≤ ESCBookBudgetDynamics.netOf (ESCBookBudgetDynamics.budgetLinesOf ψ q)) (h4 : q.reserveDraw ≤ s.reserve + q.reserveIn) (h5 : -(s.cash - s.reserve) ≤ ESCBookBudgetDynamics.netOf (ESCBookBudgetDynamics.budgetLinesOf ψ q)) (h6 : 0 ≤ s.escrow) (h7 : q.escrowOut ≤ s.escrow + q.escrowIn) :
    0 ≤ (ESCBookBudgetDynamics.stepStocks ψ q s).reserve ∧ (ESCBookBudgetDynamics.stepStocks ψ q { cash := s.cash, reserve := s.reserve, receivables := s.receivables, escrow := 0, serviceable := s.serviceable, hist := s.hist, dispute := s.dispute }).cash = (ESCBookBudgetDynamics.stepStocks ψ q s).cash :=
  by
  have h := (@ESCBookBudgetDynamics.solvency_preserved J ψ q s h1 h2 h3 h4 h5 h6 h7)
  exact ⟨h.1, h.2.2.2.2⟩
def witnessStocks : ESCBookBudgetDynamics.DatedStocks (Fin 1) :=
  ⟨10, 2, 0, 1, fun _ => 1, [], DisputeFinality.init⟩

def witnessQuantities : ESCBookBudgetDynamics.ClearingQuantities (Fin 1) :=
  ⟨2, 3, 0, 0, 0, 0, 1, 4, 0, 0, 2, 1, 1, 1, 1, fun _ => 1, [],
    DisputeFinality.init⟩

/-- NEGATIVE (hypothesis drop): raising the reserve draw to `10`
breaks the draw bound against reserve `2` plus reserve-in `2`,
and next-date reserve is `-6`, so solvency preservation fails.
Other witness quantities are unchanged. -/
theorem reserve_draw_bound_dropped_NEGATIVE :
    (¬ ({ witnessQuantities with reserveDraw := 10 }).reserveDraw
        ≤ witnessStocks.reserve
          + ({ witnessQuantities with reserveDraw := 10 }).reserveIn) ∧
      ¬ (0 : ℝ) ≤ (ESCBookBudgetDynamics.stepStocks 1
          { witnessQuantities with reserveDraw := 10 }
          witnessStocks).reserve := by
  constructor <;>
    norm_num [witnessStocks, witnessQuantities,
      ESCBookBudgetDynamics.stepStocks]

/-- Non-vacuity witness: cash `10`, reserve `2`, escrow `1`;
receipts `7`, finance-in `4`, capex `1`, reserve-in `2`, reserve
draw `1`, escrow-in and escrow-out `1`. Every headline hypothesis
holds and next-date reserve is `3`. -/
theorem witness_concrete :
    0 ≤ (ESCBookBudgetDynamics.stepStocks 1 witnessQuantities
        witnessStocks).reserve ∧
      (ESCBookBudgetDynamics.stepStocks 1 witnessQuantities
          { cash := witnessStocks.cash, reserve := witnessStocks.reserve,
            receivables := witnessStocks.receivables, escrow := 0,
            serviceable := witnessStocks.serviceable,
            hist := witnessStocks.hist,
            dispute := witnessStocks.dispute }).cash
        = (ESCBookBudgetDynamics.stepStocks 1 witnessQuantities
            witnessStocks).cash ∧
      (ESCBookBudgetDynamics.stepStocks 1 witnessQuantities
        witnessStocks).reserve = 3 := by
  have h := headline (J := Fin 1) 1 witnessQuantities witnessStocks
    (by norm_num [witnessStocks])
    (by norm_num [witnessStocks])
    (by norm_num [witnessQuantities,
      ESCBookBudgetDynamics.netOf, ESCBookBudgetDynamics.budgetLinesOf])
    (by norm_num [witnessStocks, witnessQuantities])
    (by norm_num [witnessStocks, witnessQuantities,
      ESCBookBudgetDynamics.netOf, ESCBookBudgetDynamics.budgetLinesOf])
    (by norm_num [witnessStocks])
    (by norm_num [witnessStocks, witnessQuantities])
  exact ⟨h.1, h.2, by
    norm_num [witnessStocks, witnessQuantities,
      ESCBookBudgetDynamics.stepStocks]⟩

end FinancialViabilityCharacterisation

#print axioms FinancialViabilityCharacterisation.witnessStocks
#print axioms FinancialViabilityCharacterisation.witnessQuantities
#print axioms FinancialViabilityCharacterisation.headline
#print axioms FinancialViabilityCharacterisation.reserve_draw_bound_dropped_NEGATIVE
#print axioms FinancialViabilityCharacterisation.witness_concrete
