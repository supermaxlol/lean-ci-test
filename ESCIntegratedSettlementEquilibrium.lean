/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ESCDerivedComputeFinanceEquilibrium
import ESCBookBudgetDynamics

/-!
# Stage 1346: ESCIntegratedSettlementEquilibrium

Milestone 6 institutional release point. The landed ESC work proves
the legs of one settlement transition in separate packages: Stage
1217 `ComputeEventRevenueLedger` (contracts over a shared history
and dispute record; owed, settled, receipts, receivables), Stage
1226 `ESCDerivedComputeFinanceEquilibrium` (equilibrium bundle and
funding identity), Stage 1252 `ESCBookBudgetDynamics` (gates,
clearing quantities, derived budget lines, dated stocks and their
successor). Stage 1290's packages are likewise separate assemblies.
The closure gap is recognition to contracts to finance to ownership
to settlement in one transition. This module builds that transition
as a single package and proves the joined accounting at it. It does
not derive the interfaces between the legs: those equalities are
named hypotheses of `SettlementHypotheses`, supplied, and the
remainders below say which ones a complete derivation still owes.

| Leg | Landed home | Cited as |
|---|---|---|
| Ledger, owed/settled, receipts, receivables | 1217 | `RevenueLedger`, `owedAt`, `settledAt`, `ledgerReceipts`, `ledgerReceivables` |
| Settled ≤ final ≤ owed; decomposition; telescope | 1217 | `settled_le_owed_ledger`, `ledger_decomposition`, `ledger_telescope` |
| NEGATIVEs: ledger not cash; duplicate owed twice | 1217 | `ledger_not_cash`, `duplicate_event_double_counts` |
| Equilibrium bundle and funding identity | 1226 | `EscFinanceEquilibrium`, `IsEscEquilibrium`, `equilibrium_accounting` |
| Institutional cost and cost share | 1226 | `institutionalCost`, `institutional_cost_share` |
| Gates and recognition fraction bounds | 1252 | `GateParams`, `GateValid`, `recognitionFraction_bounds` |
| Quantities, lines, stocks, successor | 1252 | `ClearingQuantities`, `budgetLinesOf`, `DatedStocks`, `stepStocks` |
| Receipts split; solvency; gap NEGATIVE | 1252 | `receipts_from_clearing`, `solvency_preserved`, `recognition_gap_unfundable` |

New here: the single `SettlementPackage` (ledger, gates, quantities,
stocks, equilibrium bundle, ownership shares, successor stock), the
derived successor, receipts three ways, the funding identity and
distribution residual in clearing terms, ownership exhaustion, the
par boundary and imperfect-gate shortfall on ledger receipts,
successor coherence, the headline, and an explicit witness.

**Results.** At one package, date and supplied hypothesis record:
the fraction lies in `[0, 1]`, equals `1` exactly at perfect gates;
equilibrium receipts, ledger receipts and the gate share of sales
are one number (`package_receipts_three_ways`); operating bills
plus capex plus distributions plus institutional cost exhaust
ledger receipts plus finance-in (`package_funding_identity`);
settled ≤ final ≤ owed with non-negative receivables, party-fibre
decomposition and the owed-increment split; successor stocks are
solvent and escrow never enters successor cash; shares exhaust the
distribution and successor stock; successor history appends the
date's events to the ledger history. Par ledger receipts hold
exactly at perfect gates (`package_par_boundary`); imperfect gates
give a strict shortfall equal to the receivables accrual
(`negative_imperfect_gates`). NEGATIVEs: `negative_ledger_not_cash`,
`negative_duplicate_event`, `negative_recognition_gap`,
`negative_escrow_not_cash`, `negative_shares_not_all_above_one`,
and the boundary bundle `no_complete_esc_economy_claim`. `witness`:
price `5`, penalty `2`, half-quality gates, sales `10`, owed `7`,
settled `0` rising to `5`, ledger and equilibrium receipts `5`,
proceeds and finance-in `4`, operating bills `2`, capex `2`,
distribution `1`, institutional cost `4`, half shares, successor
cash `14`; every headline hypothesis holds.

**Built on.** Stage 1217 `ComputeEventRevenueLedger`, Stage 1226
`ESCDerivedComputeFinanceEquilibrium`, Stage 1252
`ESCBookBudgetDynamics`, through them Stages 1060, 1142 and B1.
Stages 1342 to 1345 are integrated stages, not composed here; Stage
1290's packages remain separate and are not imported.

**Status: PARTIAL.** Composition and joined accounting are proved.
Supplied, not derived: ledger (contracts, history and dispute
paths, reachability, well-formedness); gates and validity;
clearing quantities (false-settled leg zero in the named regime,
positive sales); dated stocks and ledger coherence; equilibrium
bundle and `IsEscEquilibrium`; shares on the simplex; successor
serviceable aggregate; solvency policy bounds; and the interface
equalities joining the legs (quality, equilibrium and ledger
receipts against derived budget receipts, proceeds against
finance-in, distribution, operating cost and replacement against
clearing bills). Named remainders: deriving those interfaces (in
particular ledger receipts from gate receipts, left open by 1342),
contract formation from recognised states (1344), dispute
resolution into the paid set inside the transition (1345),
deriving gates and shares from constitution and household choices,
identifying stocks receivables accrual with the ledger receivables
gap (carried as distinct stocks here), the canonical-state port
(not yet a projection of the Stage 1317 canonical state),
iteration to a path, and existence from primitives.

**Not claimed.** No complete ESC economy is claimed: recognised
events occurred, metering is honest, gates are set by any
constitution, shares are anyone's optimum, the interfaces hold in
any actual economy, separate packages (1290, 1342 to 1345) are one
integrated economy, or this package is the canonical state.
-/

namespace ESCIntegratedSettlementEquilibrium

open EscPrimitives ComputeEventStateContracts ComputeEventRevenueLedger
open ESCBookBudgetDynamics ESCDerivedComputeFinanceEquilibrium

variable {P : Type*}
variable {J : Type*}
variable {H : Type*}
variable [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H]

/-- One integrated settlement package: contract ledger, recognition
gates, one date's clearing quantities, dated stocks, Stage 1226
equilibrium bundle, ownership shares, successor serviceable stock.
Successor stocks and budget lines are derived, not fields. -/
structure SettlementPackage (P : Type*) (J : Type*) (H : Type*) where
  ledger : RevenueLedger P JobKind
  gates : GateParams
  quantities : ClearingQuantities J
  stocks : DatedStocks J
  equilibrium : EscFinanceEquilibrium
  shares : H → ℝ
  successorStock : ℝ

#print axioms ESCIntegratedSettlementEquilibrium.SettlementPackage

/-- Recognition fraction of a package's gates (Stage 1252). -/
def psiOf (pkg : SettlementPackage P J H) : ℝ :=
  recognitionFraction pkg.gates

#print axioms ESCIntegratedSettlementEquilibrium.psiOf

/-- Sales line of a package's quantities, price times quantity. -/
def salesOf (pkg : SettlementPackage P J H) : ℝ :=
  pkg.quantities.p * pkg.quantities.C

#print axioms ESCIntegratedSettlementEquilibrium.salesOf

/-- Derived budget lines at the package fraction; no line is free. -/
def linesOf (pkg : SettlementPackage P J H) : BudgetLines :=
  budgetLinesOf (psiOf pkg) pkg.quantities

#print axioms ESCIntegratedSettlementEquilibrium.linesOf

/-- Successor dated stocks of one integrated transition (Stage
1252 `stepStocks`): cash by net flow, receivables accrue the
unrecognised share, escrow outside cash, history appends. -/
def successorOf (pkg : SettlementPackage P J H) : DatedStocks J :=
  stepStocks (psiOf pkg) pkg.quantities pkg.stocks

#print axioms ESCIntegratedSettlementEquilibrium.successorOf

/-- One holder's share of the equilibrium distribution. -/
def distributionOf (pkg : SettlementPackage P J H) (i : H) : ℝ :=
  pkg.shares i * pkg.equilibrium.distribution

#print axioms ESCIntegratedSettlementEquilibrium.distributionOf

/-- One holder's claim on the successor serviceable stock. -/
def claimOf (pkg : SettlementPackage P J H) (i : H) : ℝ :=
  pkg.shares i * pkg.successorStock

#print axioms ESCIntegratedSettlementEquilibrium.claimOf

/-- Hypotheses joining the five legs at one date. Every field is
supplied, none derived; interfaces are the named remainders. The
named regime has no false-settled leg and positive sales. -/
structure SettlementHypotheses (pkg : SettlementPackage P J H)
    (t : ℕ) (adm : ℕ → Prop) (upholds : ℕ → Prop)
    (closed : ℕ → Prop) where
  gate_valid : GateValid pkg.gates
  reach : DisputeFinality.Reach adm upholds closed (pkg.ledger.state t)
  history_wf : EventHistory.WF (pkg.ledger.hist t)
  hist_coherent : pkg.stocks.hist = pkg.ledger.hist t
  dispute_coherent : pkg.stocks.dispute = pkg.ledger.state t
  equilibrium_is : IsEscEquilibrium pkg.equilibrium
  quality_interface : pkg.equilibrium.quality = pkg.gates.quality
  receipts_interface : pkg.equilibrium.receipts = (linesOf pkg).receipts
  ledger_receipts_interface :
    ledgerReceipts pkg.ledger t = (linesOf pkg).receipts
  finance_interface : pkg.equilibrium.proceeds = pkg.quantities.financeIn
  distribution_interface :
    pkg.equilibrium.distribution = pkg.quantities.distributions
  operating_interface : pkg.equilibrium.operatingCost
    = pkg.quantities.inputBill
      + pkg.quantities.wage * pkg.quantities.labour
      + pkg.quantities.maintenance
  replacement_interface : pkg.equilibrium.replacement = pkg.quantities.capex
  shares_nonneg : ∀ i : H, 0 ≤ pkg.shares i
  shares_sum : ∑ i : H, pkg.shares i = 1
  serviceable_aggregate :
    ∑ j : J, pkg.quantities.nextServiceable j = pkg.successorStock
  sales_pos : 0 < salesOf pkg
  false_settled_zero : pkg.quantities.falseSettled = 0
  reserve_nonneg : 0 ≤ pkg.stocks.reserve
  reserve_le_cash : pkg.stocks.reserve ≤ pkg.stocks.cash
  earmark_le_net : pkg.quantities.reserveIn - pkg.quantities.reserveDraw
    ≤ netOf (linesOf pkg)
  draw_le : pkg.quantities.reserveDraw
    ≤ pkg.stocks.reserve + pkg.quantities.reserveIn
  free_cash_cap : -(pkg.stocks.cash - pkg.stocks.reserve)
    ≤ netOf (linesOf pkg)
  escrow_nonneg : 0 ≤ pkg.stocks.escrow
  escrow_out_le : pkg.quantities.escrowOut
    ≤ pkg.stocks.escrow + pkg.quantities.escrowIn

#print axioms ESCIntegratedSettlementEquilibrium.SettlementHypotheses

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **Cited: gate fraction bounds** (Stage 1252
`recognitionFraction_bounds`): in `[0, 1]`, one exactly at perfect
gates, below one if any factor is imperfect. -/
theorem package_psi_bounds (pkg : SettlementPackage P J H)
    (hg : GateValid pkg.gates) :
    0 ≤ psiOf pkg ∧ psiOf pkg ≤ 1 ∧
    (psiOf pkg = 1 ↔ pkg.gates.quality = 1 ∧ pkg.gates.audit = 1
      ∧ pkg.gates.attest = 1) ∧
    (pkg.gates.quality < 1 ∨ pkg.gates.audit < 1
      ∨ pkg.gates.attest < 1 → psiOf pkg < 1) :=
  recognitionFraction_bounds pkg.gates hg

#print axioms ESCIntegratedSettlementEquilibrium.package_psi_bounds

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **Cited: receipts from clearing** (Stage 1252
`receipts_from_clearing`): recognised share plus false leg,
receivables accrual, exhaustion of sales, shortfall form. -/
theorem package_receipts_split (pkg : SettlementPackage P J H) :
    (linesOf pkg).receipts
        = psiOf pkg * pkg.quantities.p * pkg.quantities.C
          + pkg.quantities.falseSettled ∧
    (successorOf pkg).receivables - pkg.stocks.receivables
      = (1 - psiOf pkg) * pkg.quantities.p * pkg.quantities.C ∧
    ((linesOf pkg).receipts - pkg.quantities.falseSettled)
      + ((successorOf pkg).receivables - pkg.stocks.receivables)
      = pkg.quantities.p * pkg.quantities.C ∧
    (psiOf pkg < 1 → 0 < pkg.quantities.p * pkg.quantities.C
      → pkg.quantities.falseSettled = 0 →
      (linesOf pkg).receipts < pkg.quantities.p * pkg.quantities.C ∧
      pkg.quantities.p * pkg.quantities.C - (linesOf pkg).receipts
        = (1 - psiOf pkg) * pkg.quantities.p * pkg.quantities.C) :=
  receipts_from_clearing (J := J) (psiOf pkg) pkg.quantities pkg.stocks

#print axioms ESCIntegratedSettlementEquilibrium.package_receipts_split

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **Derived budget lines:** every line is its clearing bill and
net flow is retained cash plus finance-in less capex. -/
theorem package_lines (pkg : SettlementPackage P J H) :
    (linesOf pkg).receipts
        = psiOf pkg * pkg.quantities.p * pkg.quantities.C
          + pkg.quantities.falseSettled ∧
    (linesOf pkg).financeIn = pkg.quantities.financeIn ∧
    (linesOf pkg).inputCost = pkg.quantities.inputBill ∧
    (linesOf pkg).wages = pkg.quantities.wage * pkg.quantities.labour ∧
    (linesOf pkg).capex = pkg.quantities.capex ∧
    (linesOf pkg).distributions = pkg.quantities.distributions ∧
    netOf (linesOf pkg) = retainedOfLines (linesOf pkg)
      + pkg.quantities.financeIn - pkg.quantities.capex := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold netOf retainedOfLines linesOf budgetLinesOf
  ring

#print axioms ESCIntegratedSettlementEquilibrium.package_lines

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **Cited: settled ≤ final ≤ owed** at a reachable record, with
non-negative ledger receivables (Stage 1217). -/
theorem package_ledger_order (pkg : SettlementPackage P J H) (t : ℕ)
    {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (ht : DisputeFinality.Reach adm upholds closed (pkg.ledger.state t)) :
    settledAt pkg.ledger t
        ≤ EventEconomy.payable pkg.ledger.contracts
            (pkg.ledger.hist t) (pkg.ledger.state t).fin ∧
    EventEconomy.payable pkg.ledger.contracts
        (pkg.ledger.hist t) (pkg.ledger.state t).fin
      ≤ owedAt pkg.ledger t ∧
    ledgerReceivables pkg.ledger t
      = ((owedAt pkg.ledger t - settledAt pkg.ledger t : ℕ) : ℝ) ∧
    0 ≤ ledgerReceivables pkg.ledger t :=
  settled_le_owed_ledger (P := P) (K := JobKind) (adm := adm)
    (upholds := upholds) (closed := closed) pkg.ledger t ht

#print axioms ESCIntegratedSettlementEquilibrium.package_ledger_order

omit [Fintype J] [Fintype H] [Nonempty H] in
/-- **Cited: ledger decomposition** by contract and by party; the
ledger creates no net claim (Stage 1217). -/
theorem package_ledger_decomposition (pkg : SettlementPackage P J H)
    (t : ℕ) :
    owedAt pkg.ledger t
        = (pkg.ledger.contracts.map
            fun c : Contract P JobKind =>
              RightsObligations.total
                (triggered c (pkg.ledger.hist t)
                  (pkg.ledger.state t).recog)).sum ∧
    settledAt pkg.ledger t
        = (pkg.ledger.contracts.map
            fun c : Contract P JobKind =>
              RightsObligations.total
                (triggered c (pkg.ledger.hist t)
                  (pkg.ledger.state t).paid)).sum ∧
    (∑ p : P, RightsObligations.right
        (RightsObligations.book pkg.ledger.contracts
          (pkg.ledger.hist t) (pkg.ledger.state t).recog) p)
      = owedAt pkg.ledger t ∧
    (∑ p : P, RightsObligations.duty
        (RightsObligations.book pkg.ledger.contracts
          (pkg.ledger.hist t) (pkg.ledger.state t).recog) p)
      = owedAt pkg.ledger t :=
  ledger_decomposition (P := P) (K := JobKind) pkg.ledger t

#print axioms ESCIntegratedSettlementEquilibrium.package_ledger_decomposition

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **Cited: receipts telescope, owed increments split** into
receipts plus receivables change (Stage 1217). -/
theorem package_ledger_telescope (pkg : SettlementPackage P J H)
    (T : ℕ) :
    (∑ t ∈ Finset.range T, ledgerReceipts pkg.ledger t)
        = (settledAt pkg.ledger T : ℝ) - settledAt pkg.ledger 0 ∧
    ∀ t : ℕ, (owedAt pkg.ledger (t + 1) : ℝ) - owedAt pkg.ledger t
      = ledgerReceipts pkg.ledger t
        + (ledgerReceivables pkg.ledger (t + 1)
          - ledgerReceivables pkg.ledger t) :=
  ledger_telescope (P := P) (K := JobKind) pkg.ledger T

#print axioms ESCIntegratedSettlementEquilibrium.package_ledger_telescope

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **Cited: equilibrium accounting** (Stage 1226): uses exhaust
receipts plus proceeds; distribution is the residual. -/
theorem package_equilibrium_accounting (pkg : SettlementPackage P J H)
    (he : IsEscEquilibrium pkg.equilibrium) :
    pkg.equilibrium.operatingCost + pkg.equilibrium.replacement
        + pkg.equilibrium.distribution
        + institutionalCost pkg.equilibrium
      = pkg.equilibrium.receipts + pkg.equilibrium.proceeds ∧
    pkg.equilibrium.distribution
      = pkg.equilibrium.receipts + pkg.equilibrium.proceeds
        - pkg.equilibrium.operatingCost - pkg.equilibrium.replacement
        - institutionalCost pkg.equilibrium ∧
    pkg.equilibrium.replacement ≤ pkg.equilibrium.receipts ∧
    pkg.equilibrium.proceeds ≤ pkg.equilibrium.subscriptions ∧
    pkg.equilibrium.buffer = pkg.equilibrium.delayBuffer
      + pkg.equilibrium.attestationBuffer := by
  have h := equilibrium_accounting.{0, 0, 0, 0} pkg.equilibrium he
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

#print axioms ESCIntegratedSettlementEquilibrium.package_equilibrium_accounting

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **Cited: institutional cost decomposition** (Stage 1226); cost
share vanishes at zero friction. -/
theorem package_institutional_cost (pkg : SettlementPackage P J H)
    (he : IsEscEquilibrium pkg.equilibrium) :
    institutionalCost pkg.equilibrium
        = pkg.equilibrium.evidenceCost + pkg.equilibrium.auditBudget
          + pkg.equilibrium.delayBuffer
          + pkg.equilibrium.attestationBuffer ∧
    costShare pkg.equilibrium
      = institutionalCost pkg.equilibrium / pkg.equilibrium.receipts ∧
    (institutionalCost pkg.equilibrium = 0
      → costShare pkg.equilibrium = 0) := by
  have h := institutional_cost_share.{0, 0} pkg.equilibrium he
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.1⟩

#print axioms ESCIntegratedSettlementEquilibrium.package_institutional_cost

omit [DecidableEq P] [Fintype P] [Nonempty H] in
/-- **Derived: receipts three ways.** Equilibrium receipts, ledger
receipts and gate share of sales are one number under the supplied
interfaces; the interfaces themselves are not derived. -/
theorem package_receipts_three_ways (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed) :
    pkg.equilibrium.receipts = ledgerReceipts pkg.ledger t ∧
    ledgerReceipts pkg.ledger t = psiOf pkg * salesOf pkg ∧
    pkg.equilibrium.receipts = psiOf pkg * salesOf pkg := by
  have hsplit := (package_receipts_split pkg).1
  rw [h.false_settled_zero, add_zero] at hsplit
  have hledger : ledgerReceipts pkg.ledger t = psiOf pkg * salesOf pkg := by
    rw [h.ledger_receipts_interface, hsplit]
    unfold salesOf
    ring
  refine ⟨?_, hledger, ?_⟩
  · rw [h.receipts_interface, ← h.ledger_receipts_interface]
  · rw [h.receipts_interface, hsplit]
    unfold salesOf
    ring

#print axioms ESCIntegratedSettlementEquilibrium.package_receipts_three_ways

omit [DecidableEq P] [Fintype P] [Nonempty H] in
/-- **Derived: funding identity in clearing terms.** Operating
bills, capex, distributions and institutional cost exhaust ledger
receipts plus finance-in at this transition. -/
theorem package_funding_identity (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed) :
    (pkg.quantities.inputBill
        + pkg.quantities.wage * pkg.quantities.labour
        + pkg.quantities.maintenance)
      + pkg.quantities.capex + pkg.quantities.distributions
      + institutionalCost pkg.equilibrium
    = ledgerReceipts pkg.ledger t + pkg.quantities.financeIn := by
  have hident := (package_equilibrium_accounting pkg h.equilibrium_is).1
  have hreceipts := (package_receipts_three_ways pkg t h).1
  rw [h.operating_interface, h.replacement_interface,
    h.distribution_interface] at hident
  rw [hreceipts, h.finance_interface] at hident
  exact hident

#print axioms ESCIntegratedSettlementEquilibrium.package_funding_identity

omit [DecidableEq P] [Fintype P] [Nonempty H] in
/-- **Derived: distribution is the settlement residual** in
clearing terms, not a free choice at this transition. -/
theorem package_distribution_residual (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed) :
    pkg.quantities.distributions
      = ledgerReceipts pkg.ledger t + pkg.quantities.financeIn
        - (pkg.quantities.inputBill
            + pkg.quantities.wage * pkg.quantities.labour
            + pkg.quantities.maintenance)
        - pkg.quantities.capex - institutionalCost pkg.equilibrium := by
  have hident := package_funding_identity pkg t h
  linarith

#print axioms ESCIntegratedSettlementEquilibrium.package_distribution_residual

omit [DecidableEq P] [Fintype P] [Nonempty H] in
/-- **Derived: successor cash in clearing terms.** Only settled
receipts, resale and finance-in fund it; escrow and receivables
do not enter. -/
theorem package_successor_cash (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed) :
    (successorOf pkg).cash
      = pkg.stocks.cash + ledgerReceipts pkg.ledger t
        + pkg.quantities.resale + pkg.quantities.financeIn
        - pkg.quantities.inputBill
        - pkg.quantities.wage * pkg.quantities.labour
        - pkg.quantities.maintenance - pkg.quantities.capex
        - pkg.quantities.distributions := by
  show pkg.stocks.cash + netOf (linesOf pkg) = _
  simp only [netOf]
  rw [← h.ledger_receipts_interface]
  simp only [linesOf, budgetLinesOf]
  ring

#print axioms ESCIntegratedSettlementEquilibrium.package_successor_cash

omit [DecidableEq P] [Fintype P] [Nonempty H] in
/-- **Cited: one-date solvency preservation** (Stage 1252
`solvency_preserved`); escrow never enters successor cash. -/
theorem package_solvency (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed) :
    0 ≤ (successorOf pkg).reserve ∧
    (successorOf pkg).reserve ≤ (successorOf pkg).cash ∧
    0 ≤ (successorOf pkg).cash ∧ 0 ≤ (successorOf pkg).escrow ∧
    (stepStocks (psiOf pkg) pkg.quantities
        { pkg.stocks with escrow := 0 }).cash
      = (successorOf pkg).cash :=
  solvency_preserved (J := J) (psiOf pkg) pkg.quantities pkg.stocks
    h.reserve_nonneg h.reserve_le_cash h.earmark_le_net h.draw_le
    h.free_cash_cap h.escrow_nonneg h.escrow_out_le

#print axioms ESCIntegratedSettlementEquilibrium.package_solvency

omit [DecidableEq P] [Fintype P] [Nonempty H] in
/-- **Derived: ownership exhausts** the distribution and successor
stock; holder distributions are non-negative. -/
theorem package_ownership_exhaustion (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed) :
    (∑ i : H, distributionOf pkg i) = pkg.equilibrium.distribution ∧
    (∑ i : H, claimOf pkg i) = pkg.successorStock ∧
    ∀ i : H, 0 ≤ distributionOf pkg i := by
  have hdist0 : 0 ≤ pkg.equilibrium.distribution :=
    h.equilibrium_is.2.2.2.2.2.2
  refine ⟨?_, ?_, fun i : H => mul_nonneg (h.shares_nonneg i) hdist0⟩
  · unfold distributionOf
    rw [← Finset.sum_mul, h.shares_sum, one_mul]
  · unfold claimOf
    rw [← Finset.sum_mul, h.shares_sum, one_mul]

#print axioms ESCIntegratedSettlementEquilibrium.package_ownership_exhaustion

omit [DecidableEq P] [Fintype P] [Nonempty H] in
/-- **Derived: successor coherence** against ledger history,
dispute record and serviceable aggregate; receivables accrual
stated. Stocks accrual and ledger gap are not identified. -/
theorem package_successor_coherence (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed) :
    (successorOf pkg).hist
        = pkg.ledger.hist t ++ pkg.quantities.newEvents ∧
    (successorOf pkg).dispute = pkg.quantities.nextDispute ∧
    (∑ j : J, (successorOf pkg).serviceable j) = pkg.successorStock ∧
    (successorOf pkg).receivables
      = pkg.stocks.receivables + (1 - psiOf pkg) * salesOf pkg := by
  refine ⟨?_, rfl, h.serviceable_aggregate, ?_⟩
  · show pkg.stocks.hist ++ pkg.quantities.newEvents = _
    rw [h.hist_coherent]
  · show pkg.stocks.receivables
        + (1 - psiOf pkg) * pkg.quantities.p * pkg.quantities.C
      = pkg.stocks.receivables + (1 - psiOf pkg) * salesOf pkg
    unfold salesOf
    ring

#print axioms ESCIntegratedSettlementEquilibrium.package_successor_coherence

omit [DecidableEq P] [Fintype P] [Nonempty H] in
/-- **Derived boundary: par ledger receipts exactly at perfect
gates** in the named regime. -/
theorem package_par_boundary (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed) :
    ledgerReceipts pkg.ledger t = salesOf pkg ↔
      pkg.gates.quality = 1 ∧ pkg.gates.audit = 1
        ∧ pkg.gates.attest = 1 := by
  have hpsi := package_psi_bounds pkg h.gate_valid
  have hreceipts := (package_receipts_three_ways pkg t h).2.1
  constructor
  · intro hpar
    have hpsi1 : psiOf pkg = 1 := by
      by_contra hne
      have hlt : psiOf pkg < 1 := lt_of_le_of_ne hpsi.2.1 hne
      have hshort := (package_receipts_split pkg).2.2.2 hlt
        h.sales_pos h.false_settled_zero
      have heq : (linesOf pkg).receipts = salesOf pkg := by
        rw [← h.ledger_receipts_interface]
        exact hpar
      rw [heq] at hshort
      unfold salesOf at hshort
      exact lt_irrefl _ hshort.1
    exact hpsi.2.2.1.mp hpsi1
  · intro hperfect
    have hpsi1 : psiOf pkg = 1 := hpsi.2.2.1.mpr hperfect
    rw [hreceipts, hpsi1, one_mul]

#print axioms ESCIntegratedSettlementEquilibrium.package_par_boundary

omit [DecidableEq P] [Fintype P] [Nonempty H] in
/-- **NEGATIVE (derived): imperfect gates cannot settle at par;**
shortfall is exactly the receivables accrual. -/
theorem negative_imperfect_gates (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed)
    (himperfect : pkg.gates.quality < 1 ∨ pkg.gates.audit < 1
      ∨ pkg.gates.attest < 1) :
    ledgerReceipts pkg.ledger t < salesOf pkg ∧
    salesOf pkg - ledgerReceipts pkg.ledger t
      = (successorOf pkg).receivables - pkg.stocks.receivables ∧
    ledgerReceipts pkg.ledger t ≠ salesOf pkg := by
  have hpsi1 : psiOf pkg < 1 :=
    (package_psi_bounds pkg h.gate_valid).2.2.2 himperfect
  have hshort := (package_receipts_split pkg).2.2.2 hpsi1
    h.sales_pos h.false_settled_zero
  have haccrual := (package_receipts_split pkg).2.1
  refine ⟨?_, ?_, ?_⟩
  · rw [h.ledger_receipts_interface]
    exact hshort.1
  · unfold salesOf
    rw [h.ledger_receipts_interface, hshort.2, haccrual]
  · rw [h.ledger_receipts_interface]
    exact ne_of_lt hshort.1

#print axioms ESCIntegratedSettlementEquilibrium.negative_imperfect_gates

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **NEGATIVE: a full ledger is not cash** (Stage 1217
`ledger_not_cash`). The paid set, not recognition, funds it. -/
theorem negative_ledger_not_cash (pkg : SettlementPackage P J H)
    {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (hpaid : ∀ s : ℕ, (pkg.ledger.state s).paid = ∅) (t : ℕ) :
    settledAt pkg.ledger t = 0 ∧ ledgerReceipts pkg.ledger t = 0 ∧
    (0 < owedAt pkg.ledger t → 0 < ledgerReceivables pkg.ledger t) ∧
    ((∀ s : ℕ, DisputeFinality.Reach adm upholds closed
        (pkg.ledger.state s))
      → (∀ s : ℕ, (pkg.ledger.state s).recog = ∅)
      → ledgerReceipts pkg.ledger t = 0) :=
  ledger_not_cash (P := P) (K := JobKind) (adm := adm)
    (upholds := upholds) (closed := closed) pkg.ledger hpaid t

#print axioms ESCIntegratedSettlementEquilibrium.negative_ledger_not_cash

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **NEGATIVE: a duplicated event is owed twice** (Stage 1217);
`history_wf` is a real hypothesis. -/
theorem negative_duplicate_event (_pkg : SettlementPackage P J H)
    (c : Contract P JobKind) (e : Event JobKind)
    (hkind : e.kind = c.trigger) :
    RightsObligations.total (triggered c [e, e] {e.id})
        = 2 * c.amount ∧
    RightsObligations.total (triggered c [e] {e.id}) = c.amount ∧
    EventEconomy.payable [c] [e, e] {e.id} = 2 * c.amount ∧
    ¬ EventHistory.WF [e, e] :=
  duplicate_event_double_counts (P := P) (K := JobKind) c e hkind

#print axioms ESCIntegratedSettlementEquilibrium.negative_duplicate_event

omit [Fintype J] in
/-- **NEGATIVE: recognition gap can be unfundable,** escrow no
rescue (Stage 1252 `recognition_gap_unfundable`). -/
theorem negative_recognition_gap :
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
              { q with distributions := D } s).cash :=
  recognition_gap_unfundable (J := J)

#print axioms ESCIntegratedSettlementEquilibrium.negative_recognition_gap

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **NEGATIVE: escrow is not cash;** successor cash ignores it. -/
theorem negative_escrow_not_cash (pkg : SettlementPackage P J H)
    (x : ℝ) :
    (stepStocks (psiOf pkg) pkg.quantities
        { pkg.stocks with escrow := x }).cash
      = (successorOf pkg).cash :=
  rfl

#print axioms ESCIntegratedSettlementEquilibrium.negative_escrow_not_cash

omit [DecidableEq P] [Fintype P] in
/-- **NEGATIVE: ownership cannot put every holder above one.** -/
theorem negative_shares_not_all_above_one (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed) :
    ¬ ∀ i : H, 1 < pkg.shares i := by
  intro hall
  obtain ⟨i⟩ := ‹Nonempty H›
  have hle : pkg.shares i ≤ ∑ j : H, pkg.shares j :=
    Finset.single_le_sum (fun j : H => fun _hj : j ∈ Finset.univ =>
      h.shares_nonneg j) (Finset.mem_univ i)
  rw [h.shares_sum] at hle
  exact absurd hle (not_le.mpr (hall i))

#print axioms ESCIntegratedSettlementEquilibrium.negative_shares_not_all_above_one

omit [Nonempty H] in
/-- **Headline: ESC integrated settlement equilibrium** at one
package, date and supplied hypothesis record; recognition,
contracts, finance, ownership and settlement close together. -/
theorem esc_integrated_settlement_equilibrium
    (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (h : SettlementHypotheses pkg t adm upholds closed) :
    0 ≤ psiOf pkg ∧ psiOf pkg ≤ 1 ∧
    pkg.equilibrium.receipts = ledgerReceipts pkg.ledger t ∧
    ledgerReceipts pkg.ledger t = psiOf pkg * salesOf pkg ∧
    (pkg.quantities.inputBill
        + pkg.quantities.wage * pkg.quantities.labour
        + pkg.quantities.maintenance)
      + pkg.quantities.capex + pkg.quantities.distributions
      + institutionalCost pkg.equilibrium
      = ledgerReceipts pkg.ledger t + pkg.quantities.financeIn ∧
    pkg.quantities.distributions
      = ledgerReceipts pkg.ledger t + pkg.quantities.financeIn
        - (pkg.quantities.inputBill
            + pkg.quantities.wage * pkg.quantities.labour
            + pkg.quantities.maintenance)
        - pkg.quantities.capex - institutionalCost pkg.equilibrium ∧
    settledAt pkg.ledger t
        ≤ EventEconomy.payable pkg.ledger.contracts
            (pkg.ledger.hist t) (pkg.ledger.state t).fin ∧
    EventEconomy.payable pkg.ledger.contracts
        (pkg.ledger.hist t) (pkg.ledger.state t).fin
      ≤ owedAt pkg.ledger t ∧
    0 ≤ ledgerReceivables pkg.ledger t ∧
    (∑ p : P, RightsObligations.right
        (RightsObligations.book pkg.ledger.contracts
          (pkg.ledger.hist t) (pkg.ledger.state t).recog) p)
      = owedAt pkg.ledger t ∧
    (owedAt pkg.ledger (t + 1) : ℝ) - owedAt pkg.ledger t
      = ledgerReceipts pkg.ledger t
        + (ledgerReceivables pkg.ledger (t + 1)
          - ledgerReceivables pkg.ledger t) ∧
    (successorOf pkg).cash
      = pkg.stocks.cash + ledgerReceipts pkg.ledger t
        + pkg.quantities.resale + pkg.quantities.financeIn
        - pkg.quantities.inputBill
        - pkg.quantities.wage * pkg.quantities.labour
        - pkg.quantities.maintenance - pkg.quantities.capex
        - pkg.quantities.distributions ∧
    0 ≤ (successorOf pkg).reserve ∧
    (successorOf pkg).reserve ≤ (successorOf pkg).cash ∧
    0 ≤ (successorOf pkg).cash ∧ 0 ≤ (successorOf pkg).escrow ∧
    (∑ i : H, distributionOf pkg i) = pkg.equilibrium.distribution ∧
    (∑ i : H, claimOf pkg i) = pkg.successorStock ∧
    (successorOf pkg).hist
      = pkg.ledger.hist t ++ pkg.quantities.newEvents ∧
    (∑ j : J, (successorOf pkg).serviceable j) = pkg.successorStock ∧
    (ledgerReceipts pkg.ledger t = salesOf pkg ↔
      pkg.gates.quality = 1 ∧ pkg.gates.audit = 1
        ∧ pkg.gates.attest = 1) := by
  have hpsi := package_psi_bounds pkg h.gate_valid
  have hreceipts := package_receipts_three_ways pkg t h
  have horder := package_ledger_order pkg t h.reach
  have hdecomp := package_ledger_decomposition pkg t
  have hsolv := package_solvency pkg t h
  have hown := package_ownership_exhaustion pkg t h
  have hsucc := package_successor_coherence pkg t h
  exact ⟨hpsi.1, hpsi.2.1, hreceipts.1, hreceipts.2.1,
    package_funding_identity pkg t h,
    package_distribution_residual pkg t h,
    horder.1, horder.2.1, horder.2.2.2, hdecomp.2.2.1,
    (package_ledger_telescope pkg (t + 1)).2 t,
    package_successor_cash pkg t h,
    hsolv.1, hsolv.2.1, hsolv.2.2.1, hsolv.2.2.2.1,
    hown.1, hown.2.1, hsucc.1, hsucc.2.2.1,
    package_par_boundary pkg t h⟩

#print axioms ESCIntegratedSettlementEquilibrium.esc_integrated_settlement_equilibrium

omit [DecidableEq P] [Fintype P] [Fintype J] [Fintype H] [Nonempty H] in
/-- **Boundary bundle: no complete ESC economy claim.** Unpaid
settles nothing, duplicates double and break well-formedness, the
gap can be unfundable, escrow never enters successor cash. -/
theorem no_complete_esc_economy_claim (pkg : SettlementPackage P J H)
    (t : ℕ) {adm : ℕ → Prop} {upholds : ℕ → Prop} {closed : ℕ → Prop}
    (hpaid : ∀ s : ℕ, (pkg.ledger.state s).paid = ∅)
    (c : Contract P JobKind) (e : Event JobKind)
    (hkind : e.kind = c.trigger) :
    ledgerReceipts pkg.ledger t = 0 ∧
    RightsObligations.total (triggered c [e, e] {e.id})
      = 2 * c.amount ∧
    ¬ EventHistory.WF [e, e] ∧
    (∃ (g : GateParams) (q : ClearingQuantities J)
      (s : DatedStocks J),
      GateValid g ∧ recognitionFraction g = 1 / 4 ∧
      s.cash = 0 ∧ s.escrow = 10 ∧
      ∀ D : ℝ, 0 ≤ D →
        (stepStocks (recognitionFraction g)
          { q with distributions := D } s).cash < 0) ∧
    ∀ x : ℝ,
      (stepStocks (psiOf pkg) pkg.quantities
          { pkg.stocks with escrow := x }).cash
        = (successorOf pkg).cash := by
  have hnotcash := negative_ledger_not_cash pkg (adm := adm)
    (upholds := upholds) (closed := closed) hpaid t
  have hdup := negative_duplicate_event pkg c e hkind
  obtain ⟨g, q, s, hg, hpsi, hcash, hescrow, hgap⟩ :=
    negative_recognition_gap (J := J)
  refine ⟨hnotcash.2.1, hdup.1, hdup.2.2.2,
    ⟨g, q, s, hg, hpsi, hcash, hescrow,
      fun D : ℝ => fun hD : 0 ≤ D => (hgap D hD).1⟩,
    fun x : ℝ => negative_escrow_not_cash pkg x⟩

#print axioms ESCIntegratedSettlementEquilibrium.no_complete_esc_economy_claim

/-- Witness history: finished job `0`, outage `1`, both date `0`. -/
def witnessHist : List (Event JobKind) :=
  [⟨0, 0, JobKind.done⟩, ⟨1, 0, JobKind.outage⟩]

#print axioms ESCIntegratedSettlementEquilibrium.witnessHist

/-- Witness record at the date: both recognised, job final, unpaid. -/
def witnessState0 : DisputeFinality.St where
  recog := {0, 1}
  fin := {0}
  rev := ∅
  paid := ∅

#print axioms ESCIntegratedSettlementEquilibrium.witnessState0

/-- Witness record next date: job paid, receipts are price `5`. -/
def witnessState1 : DisputeFinality.St where
  recog := {0, 1}
  fin := {0}
  rev := ∅
  paid := {0}

#print axioms ESCIntegratedSettlementEquilibrium.witnessState1

/-- Witness package: price `5`, penalty `2`, half-quality gates,
sales `10`, receipts `5`, proceeds `4`, half shares, stock `4`. -/
noncomputable def witnessPackage : SettlementPackage (Fin 2) (Fin 1) (Fin 2) where
  ledger :=
    { contracts := [useContract 0 1 5, serviceContract 1 0 2]
      hist := fun _s : ℕ => witnessHist
      state := fun s : ℕ =>
        if s = 0 then witnessState0 else witnessState1 }
  gates := { quality := 1 / 2, audit := 1, attest := 1 }
  quantities :=
    { p := 5, C := 2, labour := 1, wage := 1, inputBill := 1,
      maintenance := 0, capex := 2, financeIn := 4,
      distributions := 1, resale := 0, reserveIn := 1,
      reserveDraw := 0, escrowIn := 1, escrowOut := 0,
      falseSettled := 0, nextServiceable := fun _j : Fin 1 => 4,
      newEvents := [], nextDispute := witnessState1 }
  stocks :=
    { cash := 10, reserve := 2, receivables := 7, escrow := 1,
      serviceable := fun _j : Fin 1 => 4, hist := witnessHist,
      dispute := witnessState0 }
  equilibrium :=
    { quality := 1 / 2, auditBudget := 1, subscriptions := 6,
      proceeds := 4, buffer := 2, receipts := 5, operatingCost := 2,
      replacement := 2, distribution := 1, evidenceCost := 1,
      delayBuffer := 1, attestationBuffer := 1 }
  shares := fun _i : Fin 2 => 1 / 2
  successorStock := 4

#print axioms ESCIntegratedSettlementEquilibrium.witnessPackage

/-- Witness record reachable: recognise `0`, `1`, finalise `0`. -/
theorem witness_reach :
    DisputeFinality.Reach (fun _i : ℕ => True)
      (fun _i : ℕ => False) (fun _i : ℕ => True) witnessState0 := by
  have h1 : DisputeFinality.Reach (fun _i : ℕ => True)
      (fun _i : ℕ => False) (fun _i : ℕ => True)
      (⟨{0}, ∅, ∅, ∅⟩ : DisputeFinality.St) :=
    DisputeFinality.Reach.step DisputeFinality.Reach.init
      (DisputeFinality.Step.recognise DisputeFinality.init 0 trivial
        (by simp [DisputeFinality.init])
        (by simp [DisputeFinality.init]))
  have h2 : DisputeFinality.Reach (fun _i : ℕ => True)
      (fun _i : ℕ => False) (fun _i : ℕ => True)
      (⟨insert 1 {0}, ∅, ∅, ∅⟩ : DisputeFinality.St) :=
    DisputeFinality.Reach.step h1
      (DisputeFinality.Step.recognise ⟨{0}, ∅, ∅, ∅⟩ 1 trivial
        (by simp) (by simp))
  have h3 : DisputeFinality.Reach (fun _i : ℕ => True)
      (fun _i : ℕ => False) (fun _i : ℕ => True)
      (⟨insert 1 {0}, {0}, ∅, ∅⟩ : DisputeFinality.St) :=
    DisputeFinality.Reach.step h2
      (DisputeFinality.Step.finalise ⟨insert 1 {0}, ∅, ∅, ∅⟩ 0
        (by simp) trivial)
  have hrec : insert 1 ({0} : Finset ℕ) = {0, 1} := by
    ext x
    simp [or_comm]
  show DisputeFinality.Reach (fun _i : ℕ => True)
    (fun _i : ℕ => False) (fun _i : ℕ => True)
    (⟨{0, 1}, {0}, ∅, ∅⟩ : DisputeFinality.St)
  rw [← hrec]
  exact h3

#print axioms ESCIntegratedSettlementEquilibrium.witness_reach

/-- Witness owed: price `5` plus penalty `2`. -/
theorem witness_owed : owedAt witnessPackage.ledger 0 = 7 := by
  have h := (ledger_decomposition (P := Fin 2) (K := JobKind)
    witnessPackage.ledger 0).1
  rw [h]
  simp [witnessPackage, witnessHist, witnessState0, buyer_owes,
    operator_owes]

#print axioms ESCIntegratedSettlementEquilibrium.witness_owed

/-- Witness settled at the date: nothing paid yet. -/
theorem witness_settled0 : settledAt witnessPackage.ledger 0 = 0 := by
  have h := (ledger_decomposition (P := Fin 2) (K := JobKind)
    witnessPackage.ledger 0).2.1
  rw [h]
  simp [witnessPackage, witnessHist, witnessState0, buyer_owes,
    operator_owes]

#print axioms ESCIntegratedSettlementEquilibrium.witness_settled0

/-- Witness settled next date: job price `5` paid. -/
theorem witness_settled1 : settledAt witnessPackage.ledger 1 = 5 := by
  have h := (ledger_decomposition (P := Fin 2) (K := JobKind)
    witnessPackage.ledger 1).2.1
  rw [h]
  simp [witnessPackage, witnessHist, witnessState1, buyer_owes,
    operator_owes]

#print axioms ESCIntegratedSettlementEquilibrium.witness_settled1

/-- **Non-vacuity witness.** Every headline hypothesis holds at
date `0` with the non-degenerate numbers of the stage header. -/
theorem witness :
    SettlementHypotheses witnessPackage 0 (fun _i : ℕ => True)
        (fun _i : ℕ => False) (fun _i : ℕ => True) ∧
    owedAt witnessPackage.ledger 0 = 7 ∧
    settledAt witnessPackage.ledger 0 = 0 ∧
    settledAt witnessPackage.ledger 1 = 5 ∧
    ledgerReceipts witnessPackage.ledger 0 = 5 ∧
    ledgerReceivables witnessPackage.ledger 0 = 7 ∧
    psiOf witnessPackage = 1 / 2 ∧ salesOf witnessPackage = 10 ∧
    (successorOf witnessPackage).cash = 14 ∧
    (successorOf witnessPackage).receivables = 12 ∧
    (∑ i : Fin 2, distributionOf witnessPackage i) = 1 ∧
    (∑ i : Fin 2, claimOf witnessPackage i) = 4 ∧
    ledgerReceipts witnessPackage.ledger 0 < salesOf witnessPackage := by
  have hpsi : psiOf witnessPackage = 1 / 2 := by
    norm_num [psiOf, recognitionFraction, witnessPackage]
  have hsales : salesOf witnessPackage = 10 := by
    norm_num [salesOf, witnessPackage]
  have hreceipts : ledgerReceipts witnessPackage.ledger 0 = 5 := by
    unfold ledgerReceipts
    norm_num [witness_settled0, witness_settled1]
  have hlines : (linesOf witnessPackage).receipts = 5 := by
    have h := (package_receipts_split witnessPackage).1
    rw [h, hpsi]
    norm_num [witnessPackage]
  have hnet : netOf (linesOf witnessPackage) = 4 := by
    norm_num [netOf, linesOf, budgetLinesOf, psiOf,
      recognitionFraction, witnessPackage]
  have hhyp : SettlementHypotheses witnessPackage 0
      (fun _i : ℕ => True) (fun _i : ℕ => False)
      (fun _i : ℕ => True) := {
    gate_valid := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [witnessPackage]
    reach := witness_reach
    history_wf := by
      show EventHistory.WF witnessHist
      refine ⟨?_, ?_⟩
      · decide
      · show List.Pairwise (fun a : Event JobKind =>
            fun b : Event JobKind => a.time ≤ b.time) witnessHist
        refine List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ List.Pairwise.nil)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rw [ha]
        · intro a ha
          simp at ha
    hist_coherent := rfl
    dispute_coherent := rfl
    equilibrium_is := by
      refine ⟨⟨by norm_num [witnessPackage],
        by norm_num [witnessPackage]⟩,
        by norm_num [witnessPackage], by norm_num [witnessPackage],
        by norm_num [witnessPackage],
        by norm_num [institutionalCost, witnessPackage],
        by norm_num [witnessPackage], by norm_num [witnessPackage]⟩
    quality_interface := rfl
    receipts_interface := by
      show (5 : ℝ) = (linesOf witnessPackage).receipts
      rw [hlines]
    ledger_receipts_interface := by rw [hreceipts, hlines]
    finance_interface := rfl
    distribution_interface := rfl
    operating_interface := by norm_num [witnessPackage]
    replacement_interface := rfl
    shares_nonneg := fun _i : Fin 2 => by norm_num [witnessPackage]
    shares_sum := by
      rw [Fin.sum_univ_two]
      norm_num [witnessPackage]
    serviceable_aggregate := by simp [witnessPackage]
    sales_pos := by rw [hsales]; norm_num
    false_settled_zero := rfl
    reserve_nonneg := by norm_num [witnessPackage]
    reserve_le_cash := by norm_num [witnessPackage]
    earmark_le_net := by
      rw [hnet]
      norm_num [witnessPackage]
    draw_le := by norm_num [witnessPackage]
    free_cash_cap := by
      rw [hnet]
      norm_num [witnessPackage]
    escrow_nonneg := by norm_num [witnessPackage]
    escrow_out_le := by norm_num [witnessPackage] }
  refine ⟨hhyp, witness_owed, witness_settled0, witness_settled1,
    hreceipts, ?_, hpsi, hsales, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ledgerReceivables, witness_owed, witness_settled0]
    norm_num
  · show (10 : ℝ) + netOf (linesOf witnessPackage) = 14
    rw [hnet]
    norm_num
  · norm_num [successorOf, stepStocks, psiOf, recognitionFraction,
      witnessPackage]
  · have h := (package_ownership_exhaustion witnessPackage 0 hhyp).1
    rw [h]
    norm_num [witnessPackage]
  · have h := (package_ownership_exhaustion witnessPackage 0 hhyp).2.1
    rw [h]
    norm_num [witnessPackage]
  · rw [hreceipts, hsales]
    norm_num

#print axioms ESCIntegratedSettlementEquilibrium.witness

/-- **Headline witness.** Applying
`esc_integrated_settlement_equilibrium` at the concrete package
gives equilibrium receipts equal to ledger receipts. Ledger
receipts are `5`. Owed is `7`. The recognition fraction is
`1 / 2`. -/
theorem esc_integrated_settlement_equilibrium_witness :
    witnessPackage.equilibrium.receipts
        = ledgerReceipts witnessPackage.ledger 0 ∧
      ledgerReceipts witnessPackage.ledger 0 = 5 ∧
      owedAt witnessPackage.ledger 0 = 7 ∧
      psiOf witnessPackage = 1 / 2 :=
  ⟨(esc_integrated_settlement_equilibrium witnessPackage 0
      witness.1).2.2.1,
    witness.2.2.2.2.1, witness.2.1,
    witness.2.2.2.2.2.2.1⟩

#print axioms
  ESCIntegratedSettlementEquilibrium.esc_integrated_settlement_equilibrium_witness

end ESCIntegratedSettlementEquilibrium
