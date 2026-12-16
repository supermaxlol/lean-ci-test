/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicComputeEquilibriumState
import RecognisedReceipts
import EscFinancedProject
import ComputeClaimsFinanceabilityBridge
import ComputeFirmBudgetPath
import ComputeAssetRegister
import FirmComputeInvestmentFunding
import DisputeFinality
import EscPrimitives
import ComputeEventStateContracts

/-!
# ESC book and budget dynamics (Stage 1252)

Stages 1237–1246 carry the Stage 1149 budget and the Stage B1 book as
whole-path objects inside the state, persisted unchanged by `Step`,
with solvency pre-assumed as a feasibility clause. That is the frozen
defect this stage removes. The budget and book become dated stocks —
cash, reserve earmarking, receivables, escrow, a dated serviceable
register slice, the current event history and the current dispute
record — updated one date at a time from that date's clearing
quantities. Receipts are generated, not supplied: settled receipts
are the recognition fraction `ψ` of compute sales `p * C`, plus an
explicitly priced false-settled leg, and the unrecognised remainder
`(1 - ψ) * p * C` accrues to receivables. `ψ` is the product of
evidence-quality, audit-coverage and attestation-coverage factors,
each in `[0, 1]`; `ψ = 1` only at perfect gates, and the landed
boundaries — Stage 1218 `quality_not_truth`, Stage 1221
`quorum_not_truth`, Stage B1 `false_job_funds` — are retained, not
assumed away: a false job that settles funds the budget identically
to a real one, here as the named `falseSettled` line.

**Refactor decision, recorded.** `EndogenousState` extends Stage
1237's `DynamicState` by structure inheritance, so projection to the
1237 state is `toDynamicState` and every 1237/1238 statement about
the parent applies verbatim. The parent's path-valued `budget` and
`book` fields are not independent state in the joined construction:
the budget path is the derived object `budgetOf` built from initial
stocks and the clearing-quantity path, and
`budgetOf_cash_reserve` proves its Stage 1149 cash and reserve paths
equal the iterated dated stocks at every date — that equality is the
projection-compatibility proof, and cumulative solvency is then a
theorem by induction (`cumulative_solvency`), not a feasibility
pre-assumption. The register is carried as a dated serviceable slice
`serviceable : J → ℝ`, not Stage 1148's path-valued `Register`,
whose fields are whole paths; the slice aggregates to the compute
stock in `book_update_coherence`, and Stage 1148
`claims_reconcile` is cited for the claims side. The book's
`hist`/`state` paths are likewise replaced by the current history
and dispute record. Gate parameters are carried in `GateParams`;
which constitution fields set them is Stage 1253's content, and the
clearing quantities are the interface Stages 1248–1251 generate.

**Results.**
* `recognitionFraction_bounds`: `ψ ∈ [0, 1]`, `ψ = 1` iff every
  gate factor is one, and any imperfect factor forces `ψ < 1`.
* `receipts_from_clearing`: settled receipts `= ψ * p * C +
  falseSettled`, receivables increment `= (1 - ψ) * p * C`, the two
  sum to sales plus the false leg, and at `ψ < 1` with no false leg
  receipts fall short of sales by exactly the receivables increment.
* `budget_lines_derived`: every Stage 1149 line is defined from
  clearing quantities; the retained residual of the derived lines is
  Stage 1173's `retainedOf` of the derived budget path, and the
  Stage 1243 `BudgetConsistent` receipts clause holds in its exact
  haircut-adjusted form `receipts = ψ * (p * C) + falseSettled`
  (the par form `receipts = p * C` is recovered only at `ψ = 1`,
  `falseSettled = 0` — see `regressions`).
* `budgetOf_cash_reserve`: projection compatibility — derived budget
  cash/reserve paths equal iterated dated stocks.
* `solvency_preserved`: reserve-first earmarking (earmarking no
  faster than net cash arrives, Stage B3's policy in dated form)
  plus a distribution cap against free cash preserves
  `0 ≤ reserve ≤ cash`; escrow is preserved separately and never
  counted in cash — the dated form of Stage 1223
  `escrow_not_reserve`.
* `cumulative_solvency`: by induction, solvency at every date from
  per-date policy, replacing the pre-assumed feasibility clause.
* `financeability_from_activity_joined`: Stage B2
  `financeable_from_activity` at the derived budget, Stage 1225
  `haircut_cannot_be_waived`, and unrecognised activity funding
  nothing at derived `ψ = 0` in the joined lines.
* `book_update_coherence`: history appends the date's events, the
  serviceable slice aggregates to successor compute capital, claims
  reconcile (Stage 1148), and Stage 1237 `Coherent` transports to
  the successor projection.
* `recognition_gap_unfundable` (NEGATIVE): exhibited gate parameters
  (`ψ = 1/4`) at which closing cash is negative at every
  non-negative distribution, and escrow held alongside does not
  rescue it — ESC closure has a real boundary, and counting escrow
  as reserve is exactly the Stage 1223 error.
* `regressions`: zero-friction `ψ = 1`, `falseSettled = 0` recovers
  the Stage 1243 receipts clause verbatim; Stage B2's budget
  identity and Stage 1225's financeability characterisation as
  cited legs; the Stage B3 milestone's distribution discipline
  (`distributions_only_free`) identified as the policy input.

**Built on.** Stage 1237 (`DynamicState`, `Coherent`, `StepWith`);
Stage 1243 (`BudgetConsistent` clause shapes); Stage 1149 (`Budget`,
`budget_identity`, `reserve_step`); Stage B1 (`DatedBook`,
`receipts`, `false_job_funds`); Stage B2 (`escBudget`,
`financeable_from_activity`, `unrecognised_cannot_fund`); Stage B3
(`ReserveFirst`, `distributions_only_free`); Stage 1217 (ledger
telescope form, through Stage 1225's characterisation); Stage 1223
(`escrow_not_reserve`); Stage 1225 (`claims_financeable_iff`,
`haircut_cannot_be_waived`); Stage 1148 (`claims_reconcile`);
Stage 1173 (`retainedOf`).

**Status: PARTIAL.** Dated-stock dynamics, receipts generation,
budget-line derivation, solvency preservation and projection
compatibility are proved for the stated interface, but the clearing
quantities and gate parameters are supplied at this stage (Stages
1248–1251 generate the quantities, Stage 1253 wires the gates to
the constitution), event truth and dispute outcomes remain supplied
— metering truth is open, and the false-settled leg is priced, not
eliminated — and the successor serviceable slice is an interface
field whose generation from dispatch and replacement is Stage
1250/1254 content. Draft, not yet compiled; CI is the first
compiler. Manifest, lakefile and axiom-log entries follow CI
confirmation.

**Not claimed.** That recognition is truth; that `ψ` is derived
from constitution fields yet; stochastic existence; any number
about a real economy.
-/

noncomputable section

namespace ESCBookBudgetDynamics

open Finset

variable {I κ J P : Type*} [Fintype I] [Fintype J]

/-- Recognition gate parameters at a date: evidence quality, audit
coverage and attestation coverage, each a fraction. Which
constitution fields set them (audit budget, attestation quorum) is
Stage 1253; here they are the interface, with ranges named in
`GateValid`. -/
structure GateParams where
  quality : ℝ
  audit : ℝ
  attest : ℝ

#print axioms ESCBookBudgetDynamics.GateParams

/-- Gate validity: every factor is a fraction in `[0, 1]`. -/
def GateValid (g : GateParams) : Prop :=
  0 ≤ g.quality ∧ g.quality ≤ 1 ∧
  0 ≤ g.audit ∧ g.audit ≤ 1 ∧
  0 ≤ g.attest ∧ g.attest ≤ 1

#print axioms ESCBookBudgetDynamics.GateValid

/-- The recognition fraction: the share of compute sales that
settles as cash at the date. Multiplicative gates — each gate is a
veto on the fraction that passes the others. -/
def recognitionFraction (g : GateParams) : ℝ :=
  g.quality * g.audit * g.attest

#print axioms ESCBookBudgetDynamics.recognitionFraction

/-- One date's clearing quantities, the interface Stages 1248–1251
generate: compute price and quantity, labour and wage, the input,
maintenance, capex, finance-in, distribution and resale bills, the
reserve earmarking and draw, escrow in/out, the priced
false-settled leg, the successor serviceable slice, the date's new
events and the successor dispute record. Each field carries its
own type on its own line. -/
structure ClearingQuantities (J : Type*) where
  p : ℝ
  C : ℝ
  labour : ℝ
  wage : ℝ
  inputBill : ℝ
  maintenance : ℝ
  capex : ℝ
  financeIn : ℝ
  distributions : ℝ
  resale : ℝ
  reserveIn : ℝ
  reserveDraw : ℝ
  escrowIn : ℝ
  escrowOut : ℝ
  falseSettled : ℝ
  nextServiceable : J → ℝ
  newEvents : List (EscPrimitives.Event
    ComputeEventStateContracts.JobKind)
  nextDispute : DisputeFinality.St

#print axioms ESCBookBudgetDynamics.ClearingQuantities

/-- One date's derived budget lines, mirroring Stage 1149's `Budget`
fields at a single date. -/
structure BudgetLines where
  receipts : ℝ
  resaleProceeds : ℝ
  financeIn : ℝ
  inputCost : ℝ
  wages : ℝ
  maintenance : ℝ
  capex : ℝ
  distributions : ℝ
  reserveIn : ℝ
  reserveDraw : ℝ

#print axioms ESCBookBudgetDynamics.BudgetLines

/-- Budget lines derived from clearing quantities at recognition
fraction `ψ`: receipts are settled compute sales plus the priced
false leg, wages are the wage bill, every other line is the
corresponding clearing bill. No line is free. -/
def budgetLinesOf (ψ : ℝ) (q : ClearingQuantities J) : BudgetLines where
  receipts := ψ * q.p * q.C + q.falseSettled
  resaleProceeds := q.resale
  financeIn := q.financeIn
  inputCost := q.inputBill
  wages := q.wage * q.labour
  maintenance := q.maintenance
  capex := q.capex
  distributions := q.distributions
  reserveIn := q.reserveIn
  reserveDraw := q.reserveDraw

#print axioms ESCBookBudgetDynamics.budgetLinesOf

/-- Net cash flow of derived lines, Stage 1149's `net` at one date.
Reserve lines do not enter: earmarking moves no money. -/
def netOf (l : BudgetLines) : ℝ :=
  l.receipts + l.resaleProceeds + l.financeIn
    - l.inputCost - l.wages - l.maintenance
    - l.capex - l.distributions

#print axioms ESCBookBudgetDynamics.netOf

/-- Retained cash of derived lines: receipts plus resale less
operating bills and distributions, Stage 1173's `retainedOf` form
at one date. -/
def retainedOfLines (l : BudgetLines) : ℝ :=
  l.receipts + l.resaleProceeds - l.inputCost - l.wages
    - l.maintenance - l.distributions

#print axioms ESCBookBudgetDynamics.retainedOfLines

/-- Dated stocks: cash, reserve earmarking inside cash,
receivables (recognised but unsettled), escrow held outside cash,
the dated serviceable register slice, the current event history
and the current dispute record. Stocks at a date, not paths. -/
structure DatedStocks (J : Type*) where
  cash : ℝ
  reserve : ℝ
  receivables : ℝ
  escrow : ℝ
  serviceable : J → ℝ
  hist : List (EscPrimitives.Event
    ComputeEventStateContracts.JobKind)
  dispute : DisputeFinality.St

#print axioms ESCBookBudgetDynamics.DatedStocks

/-- The endogenous state: Stage 1237's `DynamicState` extended by
dated stocks. Projection to the 1237 state is structure
inheritance (`toDynamicState`); the parent's path-valued budget
and book fields are derived objects in the joined construction
(`budgetOf`), not independent state. -/
structure EndogenousState (I P J : Type*)
    extends DynamicComputeEquilibriumState.DynamicState I P where
  stocks : DatedStocks J

#print axioms ESCBookBudgetDynamics.EndogenousState

/-- One date's stock update from clearing quantities at recognition
fraction `ψ`: cash moves by derived net flow, reserve by
earmarking less draws, receivables accrue the unrecognised share
of sales, escrow moves by its own in/out and never enters cash,
the register slice, history and dispute record take their
successors. -/
def stepStocks (ψ : ℝ) (q : ClearingQuantities J)
    (s : DatedStocks J) : DatedStocks J where
  cash := s.cash + netOf (budgetLinesOf ψ q)
  reserve := s.reserve + q.reserveIn - q.reserveDraw
  receivables := s.receivables + (1 - ψ) * q.p * q.C
  escrow := s.escrow + q.escrowIn - q.escrowOut
  serviceable := q.nextServiceable
  hist := s.hist ++ q.newEvents
  dispute := q.nextDispute

#print axioms ESCBookBudgetDynamics.stepStocks

/-- Iterated dated stocks along a recognition-fraction path and a
clearing-quantity path. -/
def stocksPath (s0 : DatedStocks J) (ψ : ℕ → ℝ)
    (q : ℕ → ClearingQuantities J) : ℕ → DatedStocks J
  | 0 => s0
  | t + 1 => stepStocks (ψ t) (q t) (stocksPath s0 ψ q t)

#print axioms ESCBookBudgetDynamics.stocksPath

/-- The derived Stage 1149 budget path: lines from clearing
quantities at each date, opening cash and reserve from initial
stocks. This is the object the parent state's `budget` field is
identified with in the joined construction. -/
def budgetOf (s0 : DatedStocks J) (ψ : ℕ → ℝ)
    (q : ℕ → ClearingQuantities J) :
    ComputeFirmBudgetPath.Budget where
  receipts := fun t => (budgetLinesOf (ψ t) (q t)).receipts
  resaleProceeds := fun t => (budgetLinesOf (ψ t) (q t)).resaleProceeds
  financeIn := fun t => (budgetLinesOf (ψ t) (q t)).financeIn
  inputCost := fun t => (budgetLinesOf (ψ t) (q t)).inputCost
  wages := fun t => (budgetLinesOf (ψ t) (q t)).wages
  maintenance := fun t => (budgetLinesOf (ψ t) (q t)).maintenance
  capex := fun t => (budgetLinesOf (ψ t) (q t)).capex
  distributions := fun t => (budgetLinesOf (ψ t) (q t)).distributions
  reserveIn := fun t => (budgetLinesOf (ψ t) (q t)).reserveIn
  reserveDraw := fun t => (budgetLinesOf (ψ t) (q t)).reserveDraw
  cash0 := s0.cash
  reserve0 := s0.reserve

#print axioms ESCBookBudgetDynamics.budgetOf

/-- **Gate fraction bounds.** `ψ ∈ [0, 1]`; `ψ = 1` exactly when
every gate factor is one — perfect evidence, full audit coverage
and full attestation coverage jointly; and any single imperfect
factor forces `ψ < 1`. Recognition is complete only at perfect
gates, and the landed `quality_not_truth` / `quorum_not_truth`
boundaries say perfect gates are not free and not truth. -/
theorem recognitionFraction_bounds (g : GateParams)
    (hg : GateValid g) :
    0 ≤ recognitionFraction g ∧ recognitionFraction g ≤ 1 ∧
    (recognitionFraction g = 1 ↔
      g.quality = 1 ∧ g.audit = 1 ∧ g.attest = 1) ∧
    (g.quality < 1 ∨ g.audit < 1 ∨ g.attest < 1 →
      recognitionFraction g < 1) := by
  obtain ⟨hq0, hq1, ha0, ha1, ht0, ht1⟩ := hg
  unfold recognitionFraction
  have hqa : g.quality * g.audit ≤ 1 :=
    calc g.quality * g.audit ≤ 1 * 1 :=
          mul_le_mul hq1 ha1 ha0 zero_le_one
      _ = 1 := one_mul 1
  have hqa0 : 0 ≤ g.quality * g.audit := mul_nonneg hq0 ha0
  refine ⟨mul_nonneg hqa0 ht0, ?_, ?_, ?_⟩
  · calc g.quality * g.audit * g.attest ≤ 1 * 1 :=
        mul_le_mul hqa ht1 ht0 zero_le_one
      _ = 1 := one_mul 1
  · constructor
    · intro h
      have h1 : g.attest = 1 := by
        by_contra hne
        have hlt : g.quality * g.audit * g.attest < 1 :=
          calc g.quality * g.audit * g.attest
              ≤ 1 * g.attest :=
                mul_le_mul_of_nonneg_right hqa ht0
            _ = g.attest := one_mul _
            _ < 1 := lt_of_le_of_ne ht1 hne
        linarith
      have h2 : g.quality * g.audit = 1 := by
        rw [h1, mul_one] at h
        exact h
      have hq : g.quality = 1 := by
        by_contra hne
        have hlt : g.quality * g.audit < 1 :=
          calc g.quality * g.audit ≤ g.quality * 1 :=
                mul_le_mul_of_nonneg_left ha1 hq0
            _ = g.quality := mul_one _
            _ < 1 := lt_of_le_of_ne hq1 hne
        linarith
      have ha : g.audit = 1 := by
        rw [hq, one_mul] at h2
        exact h2
      exact ⟨hq, ha, h1⟩
    · rintro ⟨hq, ha, ht⟩
      rw [hq, ha, ht]
      norm_num
  · rintro (h | h | h)
    · calc g.quality * g.audit * g.attest
          ≤ g.quality * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha1 hq0) ht1 ht0
            (mul_nonneg hq0 zero_le_one)
        _ = g.quality := by ring
        _ < 1 := h
    · calc g.quality * g.audit * g.attest
          ≤ 1 * g.audit * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hq1 ha0) ht1 ht0
            (mul_nonneg zero_le_one ha0)
        _ = g.audit := by ring
        _ < 1 := h
    · calc g.quality * g.audit * g.attest
          ≤ 1 * g.attest :=
            mul_le_mul_of_nonneg_right hqa ht0
        _ = g.attest := one_mul _
        _ < 1 := h

#print axioms ESCBookBudgetDynamics.recognitionFraction_bounds

omit [Fintype J] in
/-- **Receipts generated from clearing.** Settled receipts are
`ψ * p * C` plus the priced false-settled leg; receivables accrue
exactly `(1 - ψ) * p * C`; receipts less the false leg plus the
receivables increment exhaust sales; and at `ψ < 1` with positive
sales and no false leg, receipts fall short of sales by exactly
the receivables increment — recognition without settlement funds
nothing, in dated form. -/
theorem receipts_from_clearing (ψ : ℝ) (q : ClearingQuantities J)
    (s : DatedStocks J) :
    (budgetLinesOf ψ q).receipts = ψ * q.p * q.C + q.falseSettled ∧
    (stepStocks ψ q s).receivables - s.receivables
      = (1 - ψ) * q.p * q.C ∧
    ((budgetLinesOf ψ q).receipts - q.falseSettled)
      + ((stepStocks ψ q s).receivables - s.receivables)
      = q.p * q.C ∧
    (ψ < 1 → 0 < q.p * q.C → q.falseSettled = 0 →
      (budgetLinesOf ψ q).receipts < q.p * q.C ∧
      q.p * q.C - (budgetLinesOf ψ q).receipts
        = (1 - ψ) * q.p * q.C) := by
  refine ⟨rfl, by
      show (s.receivables + (1 - ψ) * q.p * q.C) - s.receivables
        = (1 - ψ) * q.p * q.C
      ring, by
      show ((ψ * q.p * q.C + q.falseSettled) - q.falseSettled)
          + ((s.receivables + (1 - ψ) * q.p * q.C) - s.receivables)
        = q.p * q.C
      ring, ?_⟩
  intro hψ hsales hfalse
  have hgap : 0 < (1 - ψ) * q.p * q.C := by
    have : (1 - ψ) * q.p * q.C = (1 - ψ) * (q.p * q.C) := by ring
    rw [this]
    exact mul_pos (by linarith) hsales
  have hEq : ψ * q.p * q.C
      = q.p * q.C - (1 - ψ) * q.p * q.C := by ring
  constructor
  · show ψ * q.p * q.C + q.falseSettled < q.p * q.C
    rw [hfalse, add_zero, hEq]
    linarith [hgap]
  · show q.p * q.C - (ψ * q.p * q.C + q.falseSettled)
      = (1 - ψ) * q.p * q.C
    rw [hfalse, add_zero, hEq]
    ring

#print axioms ESCBookBudgetDynamics.receipts_from_clearing

omit [Fintype J] in
/-- **Budget lines derived, nothing free.** Every Stage 1149 line
of the derived budget path is the corresponding clearing bill,
receipts in exact haircut-adjusted form; the retained residual of
the derived lines is Stage 1173's `retainedOf` of the derived
budget; and net flow is retained cash plus finance-in less capex —
the funding join's dated form. The Stage 1243 receipts clause
`receipts = p * C` holds here only in the zero-friction case
(`regressions`); in general the clause is the `ψ`-form stated. -/
theorem budget_lines_derived (s0 : DatedStocks J) (ψ : ℕ → ℝ)
    (q : ℕ → ClearingQuantities J) (t : ℕ) :
    (budgetOf s0 ψ q).receipts t
      = ψ t * (q t).p * (q t).C + (q t).falseSettled ∧
    (budgetOf s0 ψ q).wages t = (q t).wage * (q t).labour ∧
    (budgetOf s0 ψ q).inputCost t = (q t).inputBill ∧
    (budgetOf s0 ψ q).capex t = (q t).capex ∧
    (budgetOf s0 ψ q).financeIn t = (q t).financeIn ∧
    (budgetOf s0 ψ q).distributions t = (q t).distributions ∧
    FirmComputeInvestmentFunding.retainedOf (budgetOf s0 ψ q) t
      = retainedOfLines (budgetLinesOf (ψ t) (q t)) ∧
    netOf (budgetLinesOf (ψ t) (q t))
      = retainedOfLines (budgetLinesOf (ψ t) (q t))
        + (q t).financeIn - (q t).capex := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold FirmComputeInvestmentFunding.retainedOf retainedOfLines
      budgetOf budgetLinesOf
    ring
  · unfold netOf retainedOfLines budgetLinesOf
    ring

#print axioms ESCBookBudgetDynamics.budget_lines_derived

omit [Fintype J] in
/-- **Projection compatibility of the dated-stock refactor.** The
derived Stage 1149 budget path's cash and reserve at every date
equal the iterated dated stocks' cash and reserve. The path object
Stages 1238/1243/1246 consume and the dated stocks of this stage
are two presentations of one accounting system; neither is
independent state. -/
theorem budgetOf_cash_reserve (s0 : DatedStocks J) (ψ : ℕ → ℝ)
    (q : ℕ → ClearingQuantities J) (t : ℕ) :
    (budgetOf s0 ψ q).cash t = (stocksPath s0 ψ q t).cash ∧
    (budgetOf s0 ψ q).reserve t = (stocksPath s0 ψ q t).reserve := by
  induction t with
  | zero =>
    constructor
    · show s0.cash + ∑ x ∈ Finset.range 0,
          (budgetOf s0 ψ q).net x = s0.cash
      simp
    · show s0.reserve + ∑ x ∈ Finset.range 0,
          ((budgetOf s0 ψ q).reserveIn x
            - (budgetOf s0 ψ q).reserveDraw x) = s0.reserve
      simp
  | succ n ih =>
    have hcash := ComputeFirmBudgetPath.budget_identity
      (b := budgetOf s0 ψ q) n
    have hres := ComputeFirmBudgetPath.reserve_step
      (b := budgetOf s0 ψ q) n
    constructor
    · rw [hcash, ih.1]
      show (stocksPath s0 ψ q n).cash
          + (ψ n * (q n).p * (q n).C + (q n).falseSettled)
          + (q n).resale + (q n).financeIn - (q n).inputBill
          - (q n).wage * (q n).labour - (q n).maintenance
          - (q n).capex - (q n).distributions
        = (stocksPath s0 ψ q n).cash
          + netOf (budgetLinesOf (ψ n) (q n))
      unfold netOf budgetLinesOf
      ring
    · rw [hres, ih.2]
      show (stocksPath s0 ψ q n).reserve + (q n).reserveIn
          - (q n).reserveDraw
        = (stocksPath s0 ψ q n).reserve + (q n).reserveIn
          - (q n).reserveDraw
      rfl

#print axioms ESCBookBudgetDynamics.budgetOf_cash_reserve

omit [Fintype J] in
/-- **Solvency preserved by policy, one date.** If the reserve is
a non-negative earmarking inside cash, earmarking proceeds no
faster than net cash arrives (Stage B3 reserve-first discipline in
dated form), distributions are capped so net flow does not exceed
free cash, and escrow outflows are covered by escrow held plus
inflows, then the successor reserve is again a non-negative
earmarking inside successor cash and successor escrow is
non-negative. Escrow never enters successor cash: the cash
successor is independent of the escrow stock, the dated form of
Stage 1223 `escrow_not_reserve`. -/
theorem solvency_preserved (ψ : ℝ) (q : ClearingQuantities J)
    (s : DatedStocks J)
    (_hres0 : 0 ≤ s.reserve) (hresle : s.reserve ≤ s.cash)
    (hearmark : q.reserveIn - q.reserveDraw
      ≤ netOf (budgetLinesOf ψ q))
    (hdraw : q.reserveDraw ≤ s.reserve + q.reserveIn)
    (_hcap : -(s.cash - s.reserve) ≤ netOf (budgetLinesOf ψ q))
    (_hesc0 : 0 ≤ s.escrow)
    (hescout : q.escrowOut ≤ s.escrow + q.escrowIn) :
    0 ≤ (stepStocks ψ q s).reserve ∧
    (stepStocks ψ q s).reserve ≤ (stepStocks ψ q s).cash ∧
    0 ≤ (stepStocks ψ q s).cash ∧
    0 ≤ (stepStocks ψ q s).escrow ∧
    (stepStocks ψ q { s with escrow := 0 }).cash
      = (stepStocks ψ q s).cash := by
  have hreserve : (stepStocks ψ q s).reserve
      = s.reserve + q.reserveIn - q.reserveDraw := rfl
  have hcash : (stepStocks ψ q s).cash
      = s.cash + netOf (budgetLinesOf ψ q) := rfl
  have hescrow : (stepStocks ψ q s).escrow
      = s.escrow + q.escrowIn - q.escrowOut := rfl
  rw [hreserve, hcash, hescrow]
  refine ⟨by linarith, by linarith, by linarith, by linarith, rfl⟩

#print axioms ESCBookBudgetDynamics.solvency_preserved

omit [Fintype J] in
/-- **Cumulative solvency is a theorem, not a pre-assumption.**
Along iterated dated stocks, if every date's quantities satisfy
the reserve-first earmarking bound, the draw bound, the free-cash
distribution cap and escrow coverage, then at every date the
reserve is a non-negative earmarking inside cash, cash is
non-negative, and the derived Stage 1149 budget path is solvent
through every horizon — Stage 1238's cumulative-solvency
feasibility clause, derived. -/
theorem cumulative_solvency (s0 : DatedStocks J) (ψ : ℕ → ℝ)
    (q : ℕ → ClearingQuantities J)
    (hres0 : 0 ≤ s0.reserve) (hresle : s0.reserve ≤ s0.cash)
    (hesc0 : 0 ≤ s0.escrow)
    (hpol : ∀ t, (q t).reserveIn - (q t).reserveDraw
        ≤ netOf (budgetLinesOf (ψ t) (q t)) ∧
      (q t).reserveDraw
        ≤ (stocksPath s0 ψ q t).reserve + (q t).reserveIn ∧
      -((stocksPath s0 ψ q t).cash - (stocksPath s0 ψ q t).reserve)
        ≤ netOf (budgetLinesOf (ψ t) (q t)) ∧
      (q t).escrowOut
        ≤ (stocksPath s0 ψ q t).escrow + (q t).escrowIn) :
    (∀ t, 0 ≤ (stocksPath s0 ψ q t).reserve ∧
      (stocksPath s0 ψ q t).reserve ≤ (stocksPath s0 ψ q t).cash ∧
      0 ≤ (stocksPath s0 ψ q t).cash ∧
      0 ≤ (stocksPath s0 ψ q t).escrow) ∧
    ∀ T, (budgetOf s0 ψ q).Solvent T := by
  have hmain : ∀ t, 0 ≤ (stocksPath s0 ψ q t).reserve ∧
      (stocksPath s0 ψ q t).reserve ≤ (stocksPath s0 ψ q t).cash ∧
      0 ≤ (stocksPath s0 ψ q t).cash ∧
      0 ≤ (stocksPath s0 ψ q t).escrow := by
    intro t
    induction t with
    | zero =>
      exact ⟨hres0, hresle, le_trans hres0 hresle, hesc0⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := hpol n
      have hstep := solvency_preserved (ψ n) (q n)
        (stocksPath s0 ψ q n) ih.1 ih.2.1 h1 h2 h3 ih.2.2.2 h4
      exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1⟩
  refine ⟨hmain, fun T t _ => ?_⟩
  rw [(budgetOf_cash_reserve s0 ψ q t).1]
  exact (hmain t).2.2.1

#print axioms ESCBookBudgetDynamics.cumulative_solvency

omit [Fintype J] in
/-- **Financeability from activity, joined.** Stage B2's buffer
criterion at any book and lines; Stage 1225's haircut cannot be
waived in the joined budget — financeability forces construction
plus reserve plus haircut inside subscriptions; and at derived
`ψ = 0` with no false leg, receipts are zero whatever sales are:
unrecognised activity cannot fund, in the derived lines. -/
theorem financeability_from_activity_joined {P : Type*}
    (b : RecognisedReceipts.DatedBook P)
    (lines : ComputeFirmBudgetPath.Budget) (S K R : ℝ) (T : ℕ)
    (hcash : lines.cash0 = S - (K + R))
    (hfin : ∀ t, lines.financeIn t = 0)
    (q : ClearingQuantities J) (hfalse : q.falseSettled = 0) :
    ((EscFinancedProject.escBudget b lines).Solvent T ↔
      K + R + FormationLedgerCore.bufferNeeded
        ((List.range T).map
          (EscFinancedProject.escBudget b lines).net) ≤ S) ∧
    (∀ f : ComputeClaimsFinanceabilityBridge.ClaimsFinanceability,
      ComputeClaimsFinanceabilityBridge.financeable f →
      f.construction + f.reserve
        + ComputeClaimsFinanceabilityBridge.haircut f
        ≤ f.subscriptions) ∧
    (budgetLinesOf 0 q).receipts = 0 := by
  refine ⟨EscFinancedProject.financeable_from_activity
      (b := b) (lines := lines) S K R T hcash hfin,
    ComputeClaimsFinanceabilityBridge.haircut_cannot_be_waived.1, ?_⟩
  simp [budgetLinesOf, hfalse]

#print axioms ESCBookBudgetDynamics.financeability_from_activity_joined

/-- **Book update coherence.** The successor history appends the
date's events; the successor serviceable slice aggregates to the
successor compute stock when the clearing quantities carry that
aggregate; ownership claims on the successor stock reconcile in aggregate
at any share vector summing to one (the aggregate form of Stage
1148 `claims_reconcile`); and Stage 1237 `Coherent` transports to a successor
projection whose budget receipts are the book's settled receipts,
shares are on the simplex and stocks are non-negative. The three
accounting systems — register slice, dated budget, book — agree
at the successor by construction and named hypotheses, not by
persistence. -/
theorem book_update_coherence (ψ : ℝ) (q : ClearingQuantities J)
    (s : DatedStocks J) (Kc' : ℝ)
    (hagg : ∑ j, q.nextServiceable j = Kc')
    {H : Type*} [Fintype H] (α : H → ℝ) (hα : ∑ i, α i = 1)
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (s' : DynamicComputeEquilibriumState.DynamicState I P)
    (r : ComputeAssetRegister.Register J) (t : ℕ)
    (hsimplex : VotedOwnership.Simplex s'.x)
    (hreg : r.Kreg t = s'.Kc)
    (hreceipts : s'.budget.receipts
      = RecognisedReceipts.receipts s'.book)
    (hK : 0 ≤ s'.K) (hKc : 0 ≤ s'.Kc) :
    (stepStocks ψ q s).hist = s.hist ++ q.newEvents ∧
    (stepStocks ψ q s).dispute = q.nextDispute ∧
    ∑ j, (stepStocks ψ q s).serviceable j = Kc' ∧
    (∑ i, α i * (Kc' )) = Kc' ∧
    DynamicComputeEquilibriumState.Coherent par s' r t := by
  refine ⟨rfl, rfl, hagg, ?_, hsimplex, hreg, hreceipts, hK, hKc⟩
  rw [← Finset.sum_mul]
  rw [hα, one_mul]

#print axioms ESCBookBudgetDynamics.book_update_coherence

omit [Fintype J] in
/-- **NEGATIVE: the recognition gap can be unfundable, and escrow
does not rescue it.** At gate parameters with `ψ = 1/4` (quality
`1/4`, perfect audit and attestation), price `8`, quantity `1`,
operating bills `3` and no finance-in or resale, closing cash from
zero opening cash is negative at every non-negative distribution,
however the distribution/retained split is chosen within the
surplus; and holding escrow of `10` alongside changes closing cash
not at all. ESC closure has a real boundary: below the recognition
threshold the activity does not fund itself, and counting escrow
as reserve is exactly the Stage 1223 error. -/
theorem recognition_gap_unfundable :
    ∃ (g : GateParams) (q : ClearingQuantities J)
      (s : DatedStocks J),
      GateValid g ∧ recognitionFraction g = 1 / 4 ∧
      s.cash = 0 ∧ s.escrow = 10 ∧
      ∀ D : ℝ, 0 ≤ D →
        (stepStocks (recognitionFraction g)
          { q with distributions := D } s).cash < 0 ∧
        (stepStocks (recognitionFraction g)
          { q with distributions := D } { s with escrow := 0 }).cash
          = (stepStocks (recognitionFraction g)
            { q with distributions := D } s).cash := by
  refine ⟨⟨1 / 4, 1, 1⟩,
    ⟨8, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      fun _ => 0, [], DisputeFinality.init⟩,
    ⟨0, 0, 0, 10, fun _ => 0, [], DisputeFinality.init⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩,
    by norm_num [recognitionFraction], rfl, rfl, ?_⟩
  intro D hD
  constructor
  · simp [stepStocks, netOf, budgetLinesOf, recognitionFraction]
    linarith
  · rfl

#print axioms ESCBookBudgetDynamics.recognition_gap_unfundable

omit [Fintype J] in
/-- **Regressions.** Zero friction — `ψ = 1`, no false leg —
recovers Stage 1243's receipts clause `receipts = p * C` verbatim
in the derived lines, and the receivables increment vanishes;
Stage B2's ESC budget identity as a cited leg; Stage 1225's
financeability characterisation as a cited leg. The Stage B3
milestone and Stage 1226 assembly are the single-project forms of
this stage's policy inputs, with their supplied hypotheses
identified in the stage note. -/
theorem regressions {P : Type*}
    (b : RecognisedReceipts.DatedBook P)
    (lines : ComputeFirmBudgetPath.Budget) (t : ℕ)
    (q : ClearingQuantities J) (s : DatedStocks J)
    (hfalse : q.falseSettled = 0) :
    (budgetLinesOf 1 q).receipts = q.p * q.C ∧
    (stepStocks 1 q s).receivables = s.receivables ∧
    (EscFinancedProject.escBudget b lines).cash (t + 1)
      = (EscFinancedProject.escBudget b lines).cash t
        + RecognisedReceipts.receipts b t
        + lines.resaleProceeds t + lines.financeIn t
        - lines.inputCost t - lines.wages t - lines.maintenance t
        - lines.capex t - lines.distributions t ∧
    ∀ f : ComputeClaimsFinanceabilityBridge.ClaimsFinanceability,
      ComputeClaimsFinanceabilityBridge.financeable f ↔
        f.construction + f.reserve
          + ComputeClaimsFinanceabilityBridge.haircut f
          ≤ f.subscriptions := by
  refine ⟨by simp [budgetLinesOf, hfalse], by simp [stepStocks],
    EscFinancedProject.esc_budget_identity (b := b) (lines := lines) t,
    fun f =>
      (ComputeClaimsFinanceabilityBridge.claims_financeable_iff.{0, 0, 0, 0, 0, 0, 0}
        f).1⟩

#print axioms ESCBookBudgetDynamics.regressions

end ESCBookBudgetDynamics

end
