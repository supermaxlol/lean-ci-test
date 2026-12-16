/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EscPrimitives

/-!
# Financial stock ontology (Stage 1524)

TEER roadmap 1517--1616, Stage 1524: `FinancialStockOntology`. Integrated stage, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `StockLedger` and `totalStocks` / `stockSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hpos_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `EscPrimitives.price_not_probability`)
* `witness_concrete` (concrete headline instance)

**Supplied:** financial stock totals by type.
**Derived:** aggregate stocks, slack over settlement due, NEGATIVE.


**Built on.** `EscPrimitives.price_not_probability`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim stocks are backed by physical output. Witness numbers are stated numbers, not measurements.
-/

namespace FinancialStockOntology

noncomputable section

structure StockLedger where
  /-- monetary assets. -/
  monetaryAssets : ℝ
  /-- liabilities. -/
  liabilities : ℝ
  /-- reserves. -/
  reserves : ℝ
  /-- payment instruments outstanding. -/
  paymentInstruments : ℝ
  /-- ownership claims. -/
  ownershipClaims : ℝ
  /-- settlement due. -/
  settlementDue : ℝ

/-- Aggregate of the first five supplied quantities. -/
def totalStocks (a : StockLedger) : ℝ :=
  a.monetaryAssets + a.liabilities + a.reserves + a.paymentInstruments + a.ownershipClaims

/-- Aggregate minus the final due quantity. -/
def stockSlack (a : StockLedger) : ℝ :=
  totalStocks a - a.settlementDue

theorem total_eq (a : StockLedger) :
    totalStocks a = a.monetaryAssets + a.liabilities + a.reserves + a.paymentInstruments + a.ownershipClaims := rfl

theorem slack_pos_iff (a : StockLedger) :
    0 < stockSlack a ↔ a.settlementDue < totalStocks a := by
  unfold stockSlack
  constructor <;> intro h <;> linarith

theorem slack_nonneg_of_due_le_total (a : StockLedger)
    (h : a.settlementDue ≤ totalStocks a) : 0 ≤ stockSlack a := by
  unfold stockSlack; linarith

/-- NEGATIVE: same ledger shape with `hpos` dropped. The total is
`-10`, and no strictly positive price vector has first component
`-10`. -/
theorem hpos_drop_NEGATIVE :
    ¬ 0 < totalStocks ⟨-10, 0, 0, 0, 0, 0⟩ ∧
      ¬ ∃ q : Fin 2 → ℝ, (∀ s, 0 < q s) ∧
        q 0 = totalStocks ⟨-10, 0, 0, 0, 0, 0⟩ := by
  refine ⟨by norm_num [totalStocks], ?_⟩
  rintro ⟨q, hq, hq0⟩
  have h0 := hq 0
  simp only [totalStocks] at hq0
  norm_num at hq0
  linarith

theorem headline (a : StockLedger) (hpos : 0 < totalStocks a) :
    ∃ q : Fin 2 → ℝ, (∀ s, 0 < q s) ∧ q 0 = totalStocks a :=
  EscPrimitives.price_not_probability (totalStocks a) hpos

theorem witness_concrete :
    0 < totalStocks ⟨10, 10, 10, 10, 10, 40⟩ ∧
      ∃ q : Fin 2 → ℝ, (∀ s, 0 < q s) ∧
        q 0 = totalStocks ⟨10, 10, 10, 10, 10, 40⟩ := by
  have hpos : 0 < totalStocks ⟨10, 10, 10, 10, 10, 40⟩ := by
    norm_num [totalStocks]
  exact ⟨hpos, headline _ hpos⟩

end

end FinancialStockOntology

#print axioms FinancialStockOntology.StockLedger
#print axioms FinancialStockOntology.totalStocks
#print axioms FinancialStockOntology.stockSlack
#print axioms FinancialStockOntology.total_eq
#print axioms FinancialStockOntology.slack_pos_iff
#print axioms FinancialStockOntology.slack_nonneg_of_due_le_total
#print axioms FinancialStockOntology.hpos_drop_NEGATIVE
#print axioms FinancialStockOntology.headline
#print axioms FinancialStockOntology.witness_concrete
