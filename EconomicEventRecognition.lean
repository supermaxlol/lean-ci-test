/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeEventRevenueLedger
import ESCBookBudgetDynamics

/-!
# Stage 1342: EconomicEventRecognition

Closure target 1342 is a **covered** target: economic event
recognition is already established by the landed ESC work, and this
stage cites and composes it rather than rebuilding it. The only new
content is the composition — one package carrying the dated book,
the recognition gates, one date's clearing quantities and the dated
stocks, with the multi-contract ledger *derived* from the book so
the contract, ledger and recognition-fraction legs are statements
about one object — plus glue identifying ledger totals with the
two-contract book totals. No recognition theorem is reproved here.

## Coverage audit

| Recognition content | Landed home | Cited here as |
|---|---|---|
| ESC events, contracts, triggered obligations | 1060 `EscPrimitives`, 1142 `ComputeEventStateContracts` | `useContract`, `serviceContract`, `buyer_owes`, `operator_owes` |
| Nothing owed unrecognised; more recognition, more owed; full recognition pays all | 1142 | `nothing_unrecognised`, `more_recognised_more_owed`, `all_metered` |
| Honest quorum: recognised job was done | 1062, 1142 | `recognised_job_done`, `package_recognised_job_done` |
| NEGATIVE: certified is not done | 1142 | `certified_not_done`, `negative_certified_not_done` |
| Paid ≤ final ≤ recognised on the book | 1100, 1142 | `reach_consistent`, `package_reach_consistent` |
| Dated book: owed, settled, receipts, receivables; telescope; owed-increment split | B1 `RecognisedReceipts` | `DatedBook`, `receipts_telescope`, `owed_increment_eq` (landed form) |
| NEGATIVEs: unrecognised unpaid; unsettled not cash; false job funds | B1 | `unrecognised_unpaid`, `recognised_unsettled_not_cash`, `false_job_funds` |
| Multi-contract dated revenue ledger and its stocks | 1217 `ComputeEventRevenueLedger` | `RevenueLedger`, `owedAt`, `settledAt`, `ledgerReceipts`, `ledgerReceivables` |
| Decomposition by contract/party; telescope; settled ≤ final ≤ owed | 1217 | `ledger_decomposition`, `ledger_telescope`, `settled_le_owed_ledger` |
| Ledger joins budget; B1 recovered as operator net fibre | 1217 | `ledger_budget_join`, `package_net_receipts` |
| History discipline; recognition monotone, reversal leaves settled | 1217 | `history_discipline`, `recognition_monotone_ledger` |
| NEGATIVEs: full ledger not cash; duplicated event owed twice | 1217 | `ledger_not_cash`, `duplicate_event_double_counts` |
| Recognition fraction from gate parameters, bounds, perfect-gate boundary | 1252 `ESCBookBudgetDynamics` | `GateParams`, `GateValid`, `recognitionFraction_bounds` |
| Receipts/receivables from clearing; budget lines derived; dated stocks | 1252 | `receipts_from_clearing`, `budget_lines_derived`, `DatedStocks`, `stepStocks` |
| NEGATIVE: recognition gap can be unfundable, escrow no rescue | 1252 | `recognition_gap_unfundable`, `negative_recognition_gap` |

Genuinely missing, and added here: (i) identification of the 1217
ledger totals at the two-contract ledger derived from a B1 book
with the book's owed/settled legs (`package_owed_eq`,
`package_settled_eq`, `package_receivables_eq`,
`package_owed_count`); (ii) successor history/dispute of the dated
stocks read against the book at the same date
(`package_successor_coherence`); (iii) the joined headline
`economic_event_recognition`; (iv) an explicit witness. The rest
is citation, restated at the package so later stages cite one
object.

**Results.** `ledgerOf` derives the 1217 ledger from a package's
book, so ledger-book coherence holds by construction.
`package_owed_eq`/`package_settled_eq`/`package_owed_count`/
`package_receivables_eq` (glue) identify ledger owed, settled and
receivables with the two book legs, in count form at the recognised
set. `package_net_receipts` and `package_budget_cash` (cited):
operator net ledger receipts are B1 receipts, `package_psi_bounds`,
`package_receipts_from_clearing`, `package_budget_lines` (cited):
the recognition fraction lies in `[0, 1]`, equals `1` only at
perfect gates; settled receipts are the recognised share of sales
plus the false-settled leg and the unrecognised share accrues to
receivables. `package_par_boundary` (derived): par receipts with
no false leg exactly at perfect gates. Headline
`economic_event_recognition`: at one package, one date and one
hypothesis record, the owed/settled identifications, the
settled-final-recognised ordering with non-negative receivables,
net-receipts identification, gate bounds, receipts split,
successor coherence, telescope split and party-fibre decomposition
hold together. NEGATIVEs: `negative_certified_not_done`,
`negative_false_job_funds`, `negative_unrecognised_unpaid`,
`negative_recognised_unsettled_not_cash`,
`negative_ledger_not_cash`, `negative_duplicate_event`,
`negative_recognition_gap`, and derived
`negative_imperfect_gates_shortfall` (imperfect gates, positive
sales, no false leg: receipts strictly below sales, shortfall
exactly the receivables increment). `witness`: buyer and operator
distinct, price `5`, penalty `2`, one recognised finished job
(final, paid) and one recognised outage, gates at one-half quality
with perfect audit/attestation; every headline hypothesis holds,
owed `7`, settled `5`, receivables `2`, fraction `1 / 2`,
recognised receipts `8` on sales of `16`.

**Built on.** Stage 1142 `ComputeEventStateContracts`, Stage B1
`RecognisedReceipts`, Stage 1217 `ComputeEventRevenueLedger`,
Stage 1252 `ESCBookBudgetDynamics`, and through them Stages 1060,
1062, 1068, 1069 and 1100.

**Status: PARTIAL.** Recognition content is covered and cited; the
composition is proved here. Supplied, not derived: metering history
and dispute-record path (admission, dispute, settlement outcomes),
price and penalty, gate parameters and validity, clearing
quantities including the priced false-settled leg, dated stocks,
stock-book coherence at the chosen date, dispute-record
reachability, history identifier well-formedness, buyer/operator
distinctness, and buyer solvency (settlement is read from the paid
set). Named remainders: the canonical-state port — this package is
not yet a projection of the Stage 1317 canonical state — and the
identification of gate-fraction receipts with same-date ledger
receipts, a supplied interface for integrated settlement (1346),
not a consequence of recognition alone.

**Not claimed.** That recognised events occurred (certified is not
true), recognised receipts equal true receipts or sales, gates are
set by any constitution, metering is honest, or the package is the
canonical state. Evidence quality, attester audit and contract
formation from recognised states are Stages 1343 and 1344.
-/

namespace EconomicEventRecognition

open EscPrimitives ComputeEventStateContracts RecognisedReceipts
  ComputeEventRevenueLedger ESCBookBudgetDynamics

variable {P : Type*} {A : Type*} {J : Type*}
variable [DecidableEq P] [Fintype P] [Fintype J]

/-- One recognition package: dated book, gate parameters, one
date's clearing quantities, dated stocks. The ledger is derived
from the book by `ledgerOf`, not a field. -/
structure RecognitionPackage (P J : Type*) where
  book : DatedBook P
  gates : GateParams
  quantities : ClearingQuantities J
  stocks : DatedStocks J

#print axioms EconomicEventRecognition.RecognitionPackage

/-- Hypotheses joining the legs at one date; every field is
supplied, none derived here. -/
structure RecognitionHypotheses (pkg : RecognitionPackage P J)
    (t : ℕ) (adm : ℕ → Prop) (upholds : ℕ → Prop) (closed : ℕ → Prop) where
  gate_valid : GateValid pkg.gates
  reach : DisputeFinality.Reach adm upholds closed (pkg.book.state t)
  distinct : pkg.book.buyer ≠ pkg.book.op
  history_wf : EventHistory.WF (pkg.book.hist t)
  hist_coherent : pkg.stocks.hist = pkg.book.hist t
  dispute_coherent : pkg.stocks.dispute = pkg.book.state t

#print axioms EconomicEventRecognition.RecognitionHypotheses

/-- The Stage 1217 ledger of a package: the use contract and the
service contract over the book's history and dispute records.
Ledger-book coherence holds by construction. -/
def ledgerOf (pkg : RecognitionPackage P J) :
    RevenueLedger P JobKind where
  contracts := [useContract pkg.book.buyer pkg.book.op pkg.book.price,
    serviceContract pkg.book.op pkg.book.buyer pkg.book.penalty]
  hist := pkg.book.hist
  state := pkg.book.state

#print axioms EconomicEventRecognition.ledgerOf

/-- The recognition fraction of a package's gates, Stage 1252's
product of evidence quality, audit coverage and attestation
coverage. -/
def psiOf (pkg : RecognitionPackage P J) : ℝ :=
  recognitionFraction pkg.gates

#print axioms EconomicEventRecognition.psiOf

/-- The sales line of a package's clearing quantities, price times
quantity, against which recognised receipts are measured. -/
def salesOf (pkg : RecognitionPackage P J) : ℝ :=
  pkg.quantities.p * pkg.quantities.C

#print axioms EconomicEventRecognition.salesOf

/-- The zero budget lines, used only to invoke Stage 1217's budget
join at a concrete budget; no economic content is claimed for it. -/
def zeroBudget : ComputeFirmBudgetPath.Budget where
  receipts := fun _t : ℕ => 0
  resaleProceeds := fun _t : ℕ => 0
  financeIn := fun _t : ℕ => 0
  inputCost := fun _t : ℕ => 0
  wages := fun _t : ℕ => 0
  maintenance := fun _t : ℕ => 0
  capex := fun _t : ℕ => 0
  distributions := fun _t : ℕ => 0
  reserveIn := fun _t : ℕ => 0
  reserveDraw := fun _t : ℕ => 0
  cash0 := 0
  reserve0 := 0

#print axioms EconomicEventRecognition.zeroBudget

omit [Fintype J] in
/-- **Glue: ledger owed is the two book legs.** At the derived
ledger, Stage 1217's decomposition over the two contracts is
exactly buyer-owed plus operator-owed at the recognised set. -/
theorem package_owed_eq (pkg : RecognitionPackage P J) (t : ℕ) :
    owedAt (ledgerOf pkg) t = owedDone pkg.book t + owedOutage pkg.book t := by
  have h := (ledger_decomposition (P := P) (K := JobKind)
    (ledgerOf pkg) t).1
  simpa [ledgerOf, owedDone, owedOutage] using h

#print axioms EconomicEventRecognition.package_owed_eq

omit [Fintype J] in
/-- **Glue: ledger settled is the two settled book legs**, at the
paid set in place of the recognised set. -/
theorem package_settled_eq (pkg : RecognitionPackage P J) (t : ℕ) :
    settledAt (ledgerOf pkg) t
      = settledDone pkg.book t + settledOutage pkg.book t := by
  have h := (ledger_decomposition (P := P) (K := JobKind)
    (ledgerOf pkg) t).2.1
  simpa [ledgerOf, settledDone, settledOutage] using h

#print axioms EconomicEventRecognition.package_settled_eq

omit [Fintype J] in
/-- **Glue: ledger owed in count form.** Recognised finished jobs
at the price plus recognised outages at the penalty (Stage 1142
`buyer_owes` and `operator_owes` through `package_owed_eq`). -/
theorem package_owed_count (pkg : RecognitionPackage P J) (t : ℕ) :
    owedAt (ledgerOf pkg) t
      = pkg.book.price * (pkg.book.hist t).countP
          (fun e : Event JobKind =>
            decide (e.id ∈ (pkg.book.state t).recog ∧ e.kind = .done))
        + pkg.book.penalty * (pkg.book.hist t).countP
          (fun e : Event JobKind =>
            decide (e.id ∈ (pkg.book.state t).recog ∧ e.kind = .outage)) := by
  rw [package_owed_eq]
  unfold owedDone owedOutage
  rw [buyer_owes (P := P), operator_owes (P := P)]

#print axioms EconomicEventRecognition.package_owed_count

omit [Fintype J] in
/-- **Glue: ledger receivables are the two legs' gap.** Recognised
minus settled, leg by leg, cast once to the reals. -/
theorem package_receivables_eq (pkg : RecognitionPackage P J) (t : ℕ) :
    ledgerReceivables (ledgerOf pkg) t
      = ((owedDone pkg.book t + owedOutage pkg.book t : ℕ) : ℝ)
        - ((settledDone pkg.book t + settledOutage pkg.book t : ℕ) : ℝ) := by
  simp only [ledgerReceivables, package_owed_eq, package_settled_eq]

#print axioms EconomicEventRecognition.package_receivables_eq

omit [Fintype J] in
/-- **Cited: the ledger decomposes by party.** Payee fibres and
payer fibres of the recognised book both exhaust ledger owed; the
ledger creates no net claim (Stage 1217 `ledger_decomposition`). -/
theorem package_decomposition (pkg : RecognitionPackage P J) (t : ℕ) :
    (∑ p : P, RightsObligations.right
        (RightsObligations.book (ledgerOf pkg).contracts
          ((ledgerOf pkg).hist t) ((ledgerOf pkg).state t).recog) p)
      = owedAt (ledgerOf pkg) t
    ∧ (∑ p : P, RightsObligations.duty
        (RightsObligations.book (ledgerOf pkg).contracts
          ((ledgerOf pkg).hist t) ((ledgerOf pkg).state t).recog) p)
      = owedAt (ledgerOf pkg) t := by
  have h := ledger_decomposition (P := P) (K := JobKind)
    (ledgerOf pkg) t
  exact ⟨h.2.2.1, h.2.2.2⟩

#print axioms EconomicEventRecognition.package_decomposition

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Cited: ledger receipts telescope and owed increments split**
into receipts plus the receivables change, with no other term
(Stage 1217 `ledger_telescope`). -/
theorem package_telescope (pkg : RecognitionPackage P J) (T : ℕ) :
    (∑ t ∈ Finset.range T, ledgerReceipts (ledgerOf pkg) t)
        = (settledAt (ledgerOf pkg) T : ℝ) - settledAt (ledgerOf pkg) 0
      ∧ ∀ t : ℕ, (owedAt (ledgerOf pkg) (t + 1) : ℝ)
            - owedAt (ledgerOf pkg) t
          = ledgerReceipts (ledgerOf pkg) t
            + (ledgerReceivables (ledgerOf pkg) (t + 1)
              - ledgerReceivables (ledgerOf pkg) t) :=
  ledger_telescope (P := P) (K := JobKind) (ledgerOf pkg) T

#print axioms EconomicEventRecognition.package_telescope

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Cited: settled never exceeds final, final never exceeds
recognised**, at a reachable dispute record, and receivables are
the non-negative recognised-unsettled gap (Stage 1217
`settled_le_owed_ledger`). -/
theorem package_settled_le_owed (pkg : RecognitionPackage P J)
    {adm upholds closed : ℕ → Prop} (t : ℕ)
    (ht : DisputeFinality.Reach adm upholds closed (pkg.book.state t)) :
    settledAt (ledgerOf pkg) t
        ≤ EventEconomy.payable (ledgerOf pkg).contracts
            ((ledgerOf pkg).hist t) ((ledgerOf pkg).state t).fin
      ∧ EventEconomy.payable (ledgerOf pkg).contracts
            ((ledgerOf pkg).hist t) ((ledgerOf pkg).state t).fin
          ≤ owedAt (ledgerOf pkg) t
      ∧ ledgerReceivables (ledgerOf pkg) t
          = ((owedAt (ledgerOf pkg) t
            - settledAt (ledgerOf pkg) t : ℕ) : ℝ)
      ∧ 0 ≤ ledgerReceivables (ledgerOf pkg) t :=
  settled_le_owed_ledger (P := P) (K := JobKind) (adm := adm)
    (upholds := upholds) (closed := closed) (ledgerOf pkg) t ht

#print axioms EconomicEventRecognition.package_settled_le_owed

omit [Fintype P] [Fintype J] in
/-- **Cited: the operator's net ledger receipts are Stage B1
receipts** at distinct buyer and operator (Stage 1217
`ledger_budget_join`, second leg). -/
theorem package_net_receipts (pkg : RecognitionPackage P J) (t : ℕ)
    (hne : pkg.book.buyer ≠ pkg.book.op) :
    netReceipts (ledgerOf pkg) pkg.book.op t = receipts pkg.book t := by
  have h := (ledger_budget_join (P := P) (K := JobKind)
    (ledgerOf pkg) zeroBudget t pkg.book hne).2.1
  exact h

#print axioms EconomicEventRecognition.package_net_receipts

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Cited: nothing is owed for what is not recognised**, on both
contracts of the package (Stage 1142 `nothing_unrecognised`). -/
theorem package_nothing_unrecognised (pkg : RecognitionPackage P J)
    (h : List (Event JobKind)) :
    triggered (useContract pkg.book.buyer pkg.book.op pkg.book.price)
        h ∅ = []
      ∧ triggered
          (serviceContract pkg.book.op pkg.book.buyer
            pkg.book.penalty) h ∅ = [] :=
  ⟨nothing_unrecognised (P := P) _ h, nothing_unrecognised (P := P) _ h⟩

#print axioms EconomicEventRecognition.package_nothing_unrecognised

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Cited: more recognition never lowers what is owed**, on both
contracts of the package (Stage 1142 `more_recognised_more_owed`). -/
theorem package_more_recognised (pkg : RecognitionPackage P J)
    (h : List (Event JobKind)) {R R' : Finset ℕ} (hR : R ⊆ R') :
    RightsObligations.total
        (triggered
          (useContract pkg.book.buyer pkg.book.op pkg.book.price) h R)
      ≤ RightsObligations.total
          (triggered
            (useContract pkg.book.buyer pkg.book.op pkg.book.price)
            h R')
    ∧ RightsObligations.total
        (triggered
          (serviceContract pkg.book.op pkg.book.buyer
            pkg.book.penalty) h R)
      ≤ RightsObligations.total
          (triggered
            (serviceContract pkg.book.op pkg.book.buyer
              pkg.book.penalty) h R') :=
  ⟨more_recognised_more_owed (P := P) _ h hR,
    more_recognised_more_owed (P := P) _ h hR⟩

#print axioms EconomicEventRecognition.package_more_recognised

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Cited: full recognition pays for every finished job**
(Stage 1142 `all_metered` at the package book). -/
theorem package_all_metered (pkg : RecognitionPackage P J) (t : ℕ)
    (hall : ∀ e ∈ pkg.book.hist t, e.kind = .done →
      e.id ∈ (pkg.book.state t).recog) :
    owedDone pkg.book t
      = pkg.book.price * (pkg.book.hist t).countP
          (fun e : Event JobKind => decide (e.kind = .done)) :=
  all_metered (P := P) pkg.book.buyer pkg.book.op pkg.book.price
    (pkg.book.hist t) (pkg.book.state t).recog hall

#print axioms EconomicEventRecognition.package_all_metered

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Cited: settled never exceeds recognised**, leg by leg, at a
reachable dispute record (Stage B1 `settled_le_recognised`). -/
theorem package_settled_le_recognised (pkg : RecognitionPackage P J)
    {adm upholds closed : ℕ → Prop} (t : ℕ)
    (ht : DisputeFinality.Reach adm upholds closed
      (pkg.book.state t)) :
    settledDone pkg.book t ≤ owedDone pkg.book t
      ∧ settledOutage pkg.book t ≤ owedOutage pkg.book t :=
  settled_le_recognised (P := P) (adm := adm) (upholds := upholds)
    (closed := closed) pkg.book t ht

#print axioms EconomicEventRecognition.package_settled_le_recognised

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Cited: paid, final and recognised are ordered** on the
package's two contracts (Stage 1142 `reach_consistent`). -/
theorem package_reach_consistent (pkg : RecognitionPackage P J)
    {adm upholds closed : ℕ → Prop} (t : ℕ)
    (ht : DisputeFinality.Reach adm upholds closed
      (pkg.book.state t)) :
    EventEconomy.payable (ledgerOf pkg).contracts (pkg.book.hist t)
        (pkg.book.state t).paid
      ≤ EventEconomy.payable (ledgerOf pkg).contracts
          (pkg.book.hist t) (pkg.book.state t).fin
    ∧ EventEconomy.payable (ledgerOf pkg).contracts
          (pkg.book.hist t) (pkg.book.state t).fin
        ≤ EventEconomy.payable (ledgerOf pkg).contracts
            (pkg.book.hist t) (pkg.book.state t).recog :=
  reach_consistent (P := P) (adm := adm) (upholds := upholds)
    (closed := closed) ht (ledgerOf pkg).contracts (pkg.book.hist t)

#print axioms EconomicEventRecognition.package_reach_consistent

/-- **Cited: under the honesty bound a recognised job was
done** (Stage 1142); the bound itself is supplied. -/
theorem package_recognised_job_done {auth : Finset A}
    {k w t : ℕ} {r : A → Bool} {e : Event JobKind}
    {done : Prop} [Decidable done] (honest : A → Prop)
    [DecidablePred honest]
    (htruth : ∀ a ∈ auth, honest a → r a = decide done)
    (hfew : (auth.filter (fun a : A => ¬ honest a)).card < k)
    (h : EvidenceAdmission.Admits auth k w r t e) : done :=
  recognised_job_done (A := A) (auth := auth) (k := k)
    (w := w) (t := t) (r := r) (e := e) (done := done) honest htruth
    hfew h

#print axioms EconomicEventRecognition.package_recognised_job_done

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Cited: gate fraction bounds.** The package recognition
fraction lies in `[0, 1]`, equals `1` exactly at perfect gates, and
any imperfect factor forces it below `1` (Stage 1252
`recognitionFraction_bounds`). -/
theorem package_psi_bounds (pkg : RecognitionPackage P J)
    (hg : GateValid pkg.gates) :
    0 ≤ psiOf pkg ∧ psiOf pkg ≤ 1
      ∧ (psiOf pkg = 1 ↔ pkg.gates.quality = 1
          ∧ pkg.gates.audit = 1 ∧ pkg.gates.attest = 1)
      ∧ (pkg.gates.quality < 1 ∨ pkg.gates.audit < 1
          ∨ pkg.gates.attest < 1 → psiOf pkg < 1) :=
  recognitionFraction_bounds (g := pkg.gates) hg

#print axioms EconomicEventRecognition.package_psi_bounds

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Cited: receipts generated from clearing** (Stage 1252
`receipts_from_clearing` at the package): recognised share plus
false leg, unrecognised share to receivables, split exhausts
sales, shortfall exact below full recognition. -/
theorem package_receipts_from_clearing (pkg : RecognitionPackage P J) :
    (budgetLinesOf (psiOf pkg) pkg.quantities).receipts
        = psiOf pkg * pkg.quantities.p * pkg.quantities.C
          + pkg.quantities.falseSettled
      ∧ (stepStocks (psiOf pkg) pkg.quantities pkg.stocks).receivables
          - pkg.stocks.receivables
        = (1 - psiOf pkg) * pkg.quantities.p * pkg.quantities.C
      ∧ ((budgetLinesOf (psiOf pkg) pkg.quantities).receipts
            - pkg.quantities.falseSettled)
          + ((stepStocks (psiOf pkg) pkg.quantities
              pkg.stocks).receivables - pkg.stocks.receivables)
        = pkg.quantities.p * pkg.quantities.C
      ∧ (psiOf pkg < 1 → 0 < pkg.quantities.p * pkg.quantities.C
          → pkg.quantities.falseSettled = 0 →
          (budgetLinesOf (psiOf pkg) pkg.quantities).receipts
            < pkg.quantities.p * pkg.quantities.C
          ∧ pkg.quantities.p * pkg.quantities.C
              - (budgetLinesOf (psiOf pkg) pkg.quantities).receipts
            = (1 - psiOf pkg) * pkg.quantities.p
              * pkg.quantities.C) :=
  receipts_from_clearing (J := J) (psiOf pkg) pkg.quantities
    pkg.stocks

#print axioms EconomicEventRecognition.package_receipts_from_clearing

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Cited: budget lines derived, nothing free**, at the
package's constant paths (Stage 1252 `budget_lines_derived`). -/
theorem package_budget_lines (pkg : RecognitionPackage P J) (t : ℕ) :
    (budgetOf pkg.stocks (fun _s : ℕ => psiOf pkg)
        (fun _s : ℕ => pkg.quantities)).receipts t
      = psiOf pkg * pkg.quantities.p * pkg.quantities.C
        + pkg.quantities.falseSettled
    ∧ (budgetOf pkg.stocks (fun _s : ℕ => psiOf pkg)
        (fun _s : ℕ => pkg.quantities)).wages t
      = pkg.quantities.wage * pkg.quantities.labour
    ∧ (budgetOf pkg.stocks (fun _s : ℕ => psiOf pkg)
        (fun _s : ℕ => pkg.quantities)).inputCost t
      = pkg.quantities.inputBill
    ∧ (budgetOf pkg.stocks (fun _s : ℕ => psiOf pkg)
        (fun _s : ℕ => pkg.quantities)).capex t
      = pkg.quantities.capex
    ∧ (budgetOf pkg.stocks (fun _s : ℕ => psiOf pkg)
        (fun _s : ℕ => pkg.quantities)).financeIn t
      = pkg.quantities.financeIn
    ∧ (budgetOf pkg.stocks (fun _s : ℕ => psiOf pkg)
        (fun _s : ℕ => pkg.quantities)).distributions t
      = pkg.quantities.distributions :=
  let h := budget_lines_derived (J := J) pkg.stocks
    (fun _s : ℕ => psiOf pkg) (fun _s : ℕ => pkg.quantities) t
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

#print axioms EconomicEventRecognition.package_budget_lines

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Glue: successor coherence.** Under the supplied coherence of
stocks with the book at date `t`, the successor stocks carry the
book history extended by the date's new events and the clearing
quantities' successor dispute record. -/
theorem package_successor_coherence (pkg : RecognitionPackage P J)
    {adm upholds closed : ℕ → Prop} (t : ℕ)
    (h : RecognitionHypotheses pkg t adm upholds closed) :
    (stepStocks (psiOf pkg) pkg.quantities pkg.stocks).hist
        = pkg.book.hist t ++ pkg.quantities.newEvents
      ∧ (stepStocks (psiOf pkg) pkg.quantities pkg.stocks).dispute
        = pkg.quantities.nextDispute := by
  refine ⟨?_, rfl⟩
  show pkg.stocks.hist ++ pkg.quantities.newEvents
    = pkg.book.hist t ++ pkg.quantities.newEvents
  rw [h.hist_coherent]

#print axioms EconomicEventRecognition.package_successor_coherence

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **Derived boundary: par receipts only at perfect gates**
(no false leg, nonzero sales); zero recognition pays only the
false leg. -/
theorem package_par_boundary (pkg : RecognitionPackage P J)
    (hg : GateValid pkg.gates)
    (hfalse : pkg.quantities.falseSettled = 0)
    (hsales : salesOf pkg ≠ 0) :
    ((budgetLinesOf (psiOf pkg) pkg.quantities).receipts
        = salesOf pkg
      ↔ pkg.gates.quality = 1 ∧ pkg.gates.audit = 1
        ∧ pkg.gates.attest = 1)
    ∧ (psiOf pkg = 0 →
        (budgetLinesOf (psiOf pkg) pkg.quantities).receipts = 0) := by
  have hrec := (package_receipts_from_clearing pkg).1
  constructor
  · constructor
    · intro hpar
      have hpsi : psiOf pkg = 1 := by
        rw [hrec, hfalse, add_zero] at hpar
        have hfactor : psiOf pkg * salesOf pkg = salesOf pkg := by
          unfold salesOf at hpar ⊢
          have hrw : psiOf pkg * (pkg.quantities.p * pkg.quantities.C)
              = psiOf pkg * pkg.quantities.p * pkg.quantities.C := by
            ring
          rw [hrw]
          exact hpar
        exact mul_right_cancel₀ hsales (by
          rw [one_mul]
          exact hfactor)
      exact (package_psi_bounds pkg hg).2.2.1.1 hpsi
    · intro hperfect
      have hpsi : psiOf pkg = 1 :=
        (package_psi_bounds pkg hg).2.2.1.2 hperfect
      rw [hrec, hfalse, add_zero, hpsi]
      unfold salesOf
      ring
  · intro hpsi
    rw [hrec, hfalse, add_zero, hpsi]
    ring

#print axioms EconomicEventRecognition.package_par_boundary

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **NEGATIVE: certified is not done.** An on-time authorised
quorum gets a job recognised, and the buyer then owes the price
for it, whatever happened (Stage 1142 `certified_not_done`).
Recognition is an institutional act, not a truth predicate. -/
theorem negative_certified_not_done {auth : Finset A}
    {k w t : ℕ} {r : A → Bool} (pkg : RecognitionPackage P J)
    (e : Event JobKind) (hdone : e.kind = .done)
    (hk : k ≤ EvidenceAdmission.authYes auth r)
    (h1 : e.time ≤ t) (h2 : t ≤ e.time + w) :
    EvidenceAdmission.Admits auth k w r t e
      ∧ RightsObligations.total
          (triggered
            (useContract pkg.book.buyer pkg.book.op pkg.book.price)
            [e] {e.id}) = pkg.book.price :=
  certified_not_done (P := P) (A := A) (auth := auth) (k := k)
    (w := w) (t := t) (r := r) pkg.book.buyer pkg.book.op
    pkg.book.price e hdone hk h1 h2

#print axioms EconomicEventRecognition.negative_certified_not_done

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **NEGATIVE: a certified false job funds the project.** Once
paid, it contributes exactly the price to receipts, identically to
a real job (Stage B1 `false_job_funds`). Financeability from
receipts is about settlement, not truth. -/
theorem negative_false_job_funds {auth : Finset A}
    {k w t : ℕ} {r : A → Bool} (pkg : RecognitionPackage P J)
    (e : Event JobKind) (hdone : e.kind = .done)
    (hk : k ≤ EvidenceAdmission.authYes auth r)
    (h1 : e.time ≤ t) (h2 : t ≤ e.time + w)
    (hhist0 : pkg.book.hist 0 = [e]) (hhist1 : pkg.book.hist 1 = [e])
    (hpaid0 : (pkg.book.state 0).paid = ∅)
    (hpaid1 : (pkg.book.state 1).paid = {e.id})
    (hout : settledOutage pkg.book 1 = settledOutage pkg.book 0) :
    EvidenceAdmission.Admits auth k w r t e
      ∧ receipts pkg.book 0 = pkg.book.price :=
  false_job_funds (P := P) (A := A) (auth := auth) (k := k) (w := w)
    (t := t) (r := r) pkg.book e hdone hk h1 h2 hhist0 hhist1 hpaid0
    hpaid1 hout

#print axioms EconomicEventRecognition.negative_false_job_funds

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **NEGATIVE: unrecognised work is unpaid work.** If nothing is
ever recognised, receipts are exactly `0` at every date, however
much work was recorded (Stage B1 `unrecognised_unpaid`). -/
theorem negative_unrecognised_unpaid (pkg : RecognitionPackage P J)
    {adm upholds closed : ℕ → Prop}
    (hreach : ∀ t : ℕ, DisputeFinality.Reach adm upholds closed
      (pkg.book.state t))
    (hrecog : ∀ t : ℕ, (pkg.book.state t).recog = ∅) (t : ℕ) :
    receipts pkg.book t = 0 :=
  unrecognised_unpaid (P := P) (adm := adm) (upholds := upholds)
    (closed := closed) pkg.book hreach hrecog t

#print axioms EconomicEventRecognition.negative_unrecognised_unpaid

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **NEGATIVE: recognised but unsettled is not cash.** A date on
which settled amounts do not move has receipts exactly `0`,
however much recognition grew (Stage B1
`recognised_unsettled_not_cash`). -/
theorem negative_recognised_unsettled_not_cash
    (pkg : RecognitionPackage P J) (t : ℕ)
    (hdone : settledDone pkg.book (t + 1) = settledDone pkg.book t)
    (hout : settledOutage pkg.book (t + 1)
      = settledOutage pkg.book t) :
    receipts pkg.book t = 0 :=
  recognised_unsettled_not_cash (P := P) pkg.book t hdone hout

#print axioms EconomicEventRecognition.negative_recognised_unsettled_not_cash

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **NEGATIVE: a full ledger is not cash** (Stage 1217
`ledger_not_cash` at the derived ledger). -/
theorem negative_ledger_not_cash (pkg : RecognitionPackage P J)
    {adm upholds closed : ℕ → Prop}
    (hpaid : ∀ t : ℕ, (pkg.book.state t).paid = ∅) (t : ℕ) :
    settledAt (ledgerOf pkg) t = 0
      ∧ ledgerReceipts (ledgerOf pkg) t = 0
      ∧ (0 < owedAt (ledgerOf pkg) t →
          0 < ledgerReceivables (ledgerOf pkg) t)
      ∧ ((∀ s : ℕ, DisputeFinality.Reach adm upholds closed
            (pkg.book.state s))
          → (∀ s : ℕ, (pkg.book.state s).recog = ∅)
          → ledgerReceipts (ledgerOf pkg) t = 0) :=
  ledger_not_cash (P := P) (K := JobKind) (adm := adm)
    (upholds := upholds) (closed := closed) (ledgerOf pkg) hpaid t

#print axioms EconomicEventRecognition.negative_ledger_not_cash

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **NEGATIVE: a duplicated event is owed twice** without
identifier uniqueness, and the duplicated history is not
well-formed (Stage 1217); `history_wf` is a real hypothesis. -/
theorem negative_duplicate_event (pkg : RecognitionPackage P J)
    (e : Event JobKind) (hkind : e.kind = .done) :
    RightsObligations.total
        (triggered
          (useContract pkg.book.buyer pkg.book.op pkg.book.price)
          [e, e] {e.id}) = 2 * pkg.book.price
      ∧ RightsObligations.total
          (triggered
            (useContract pkg.book.buyer pkg.book.op pkg.book.price)
            [e] {e.id}) = pkg.book.price
      ∧ EventEconomy.payable
          [useContract pkg.book.buyer pkg.book.op pkg.book.price]
          [e, e] {e.id} = 2 * pkg.book.price
      ∧ ¬ EventHistory.WF [e, e] := by
  have h := duplicate_event_double_counts (P := P) (K := JobKind)
    (useContract pkg.book.buyer pkg.book.op pkg.book.price) e hkind
  simpa [useContract] using h

#print axioms EconomicEventRecognition.negative_duplicate_event

omit [Fintype J] in
/-- **NEGATIVE: the recognition gap can be unfundable, and
escrow does not rescue it** (Stage 1252 boundary instance). -/
theorem negative_recognition_gap :
    ∃ (g : GateParams) (q : ClearingQuantities J)
      (s : DatedStocks J),
      GateValid g ∧ recognitionFraction g = 1 / 4
        ∧ s.cash = 0 ∧ s.escrow = 10
        ∧ ∀ D : ℝ, 0 ≤ D →
          (stepStocks (recognitionFraction g)
            { q with distributions := D } s).cash < 0
          ∧ (stepStocks (recognitionFraction g)
              { q with distributions := D }
              { s with escrow := 0 }).cash
            = (stepStocks (recognitionFraction g)
                { q with distributions := D } s).cash :=
  recognition_gap_unfundable (J := J)

#print axioms EconomicEventRecognition.negative_recognition_gap

omit [DecidableEq P] [Fintype P] [Fintype J] in
/-- **NEGATIVE (derived): imperfect gates cannot yield par
receipts**; shortfall is exactly the receivables increment. -/
theorem negative_imperfect_gates_shortfall
    (pkg : RecognitionPackage P J) (hg : GateValid pkg.gates)
    (himperfect : pkg.gates.quality < 1 ∨ pkg.gates.audit < 1
      ∨ pkg.gates.attest < 1)
    (hsales : 0 < salesOf pkg)
    (hfalse : pkg.quantities.falseSettled = 0) :
    (budgetLinesOf (psiOf pkg) pkg.quantities).receipts < salesOf pkg
      ∧ salesOf pkg
          - (budgetLinesOf (psiOf pkg) pkg.quantities).receipts
        = (stepStocks (psiOf pkg) pkg.quantities
            pkg.stocks).receivables - pkg.stocks.receivables := by
  have hpsi : psiOf pkg < 1 :=
    (package_psi_bounds pkg hg).2.2.2 himperfect
  have h := package_receipts_from_clearing pkg
  have hshort := h.2.2.2 hpsi hsales hfalse
  refine ⟨hshort.1, ?_⟩
  show pkg.quantities.p * pkg.quantities.C
      - (budgetLinesOf (psiOf pkg) pkg.quantities).receipts = _
  rw [hshort.2, h.2.1]

#print axioms EconomicEventRecognition.negative_imperfect_gates_shortfall

omit [Fintype J] in
/-- **Headline: economic event recognition at one package.**
At one package, date and supplied hypothesis record, the contract,
ledger, book and gate legs hold together; every leg is cited or
glued above, hypotheses exactly the supplied interfaces named in
the stage header. -/
theorem economic_event_recognition (pkg : RecognitionPackage P J)
    {adm upholds closed : ℕ → Prop} (t : ℕ)
    (h : RecognitionHypotheses pkg t adm upholds closed) :
    owedAt (ledgerOf pkg) t
        = owedDone pkg.book t + owedOutage pkg.book t
      ∧ settledAt (ledgerOf pkg) t
        = settledDone pkg.book t + settledOutage pkg.book t
      ∧ owedAt (ledgerOf pkg) t
        = pkg.book.price * (pkg.book.hist t).countP
            (fun e : Event JobKind =>
              decide (e.id ∈ (pkg.book.state t).recog
                ∧ e.kind = .done))
          + pkg.book.penalty * (pkg.book.hist t).countP
            (fun e : Event JobKind =>
              decide (e.id ∈ (pkg.book.state t).recog
                ∧ e.kind = .outage))
      ∧ settledAt (ledgerOf pkg) t
          ≤ EventEconomy.payable (ledgerOf pkg).contracts
              ((ledgerOf pkg).hist t) ((ledgerOf pkg).state t).fin
      ∧ EventEconomy.payable (ledgerOf pkg).contracts
            ((ledgerOf pkg).hist t) ((ledgerOf pkg).state t).fin
          ≤ owedAt (ledgerOf pkg) t
      ∧ 0 ≤ ledgerReceivables (ledgerOf pkg) t
      ∧ netReceipts (ledgerOf pkg) pkg.book.op t
          = receipts pkg.book t
      ∧ 0 ≤ psiOf pkg ∧ psiOf pkg ≤ 1
      ∧ (psiOf pkg = 1 ↔ pkg.gates.quality = 1
          ∧ pkg.gates.audit = 1 ∧ pkg.gates.attest = 1)
      ∧ (budgetLinesOf (psiOf pkg) pkg.quantities).receipts
          = psiOf pkg * pkg.quantities.p * pkg.quantities.C
            + pkg.quantities.falseSettled
      ∧ ((budgetLinesOf (psiOf pkg) pkg.quantities).receipts
            - pkg.quantities.falseSettled)
          + ((stepStocks (psiOf pkg) pkg.quantities
              pkg.stocks).receivables - pkg.stocks.receivables)
        = pkg.quantities.p * pkg.quantities.C
      ∧ (stepStocks (psiOf pkg) pkg.quantities pkg.stocks).hist
          = pkg.book.hist t ++ pkg.quantities.newEvents
      ∧ (owedAt (ledgerOf pkg) (t + 1) : ℝ)
            - owedAt (ledgerOf pkg) t
          = ledgerReceipts (ledgerOf pkg) t
            + (ledgerReceivables (ledgerOf pkg) (t + 1)
              - ledgerReceivables (ledgerOf pkg) t)
      ∧ (∑ p : P, RightsObligations.right
            (RightsObligations.book (ledgerOf pkg).contracts
              ((ledgerOf pkg).hist t)
              ((ledgerOf pkg).state t).recog) p)
          = owedAt (ledgerOf pkg) t := by
  have hle := package_settled_le_owed pkg t h.reach
  have hpsi := package_psi_bounds pkg h.gate_valid
  have hrec := package_receipts_from_clearing pkg
  refine ⟨package_owed_eq pkg t, package_settled_eq pkg t,
    package_owed_count pkg t, hle.1, hle.2.1, hle.2.2.2,
    package_net_receipts pkg t h.distinct, hpsi.1, hpsi.2.1,
    hpsi.2.2.1, hrec.1, hrec.2.2.1,
    (package_successor_coherence pkg t h).1,
    (package_telescope pkg (t + 1)).2 t,
    (package_decomposition pkg t).1⟩

#print axioms EconomicEventRecognition.economic_event_recognition

/-- The witness dispute record: job `0` and outage `1` recognised,
job `0` final and paid, nothing reversed. -/
def witnessState : DisputeFinality.St where
  recog := {0, 1}
  fin := {0}
  rev := ∅
  paid := {0}

#print axioms EconomicEventRecognition.witnessState

/-- The witness history: one finished job and one outage, both at
date `0`, with distinct identifiers. -/
def witnessHist : List (Event JobKind) :=
  [⟨0, 0, JobKind.done⟩, ⟨1, 0, JobKind.outage⟩]

#print axioms EconomicEventRecognition.witnessHist

/-- The witness package: buyer `0`, operator `1`, price `5`,
penalty `2`, constant history/record, one-half quality gates,
clearing price `8`, quantity `2`, no false leg, coherent stocks. -/
noncomputable def witnessPackage : RecognitionPackage (Fin 2) (Fin 1) where
  book :=
    { buyer := 0
      op := 1
      price := 5
      penalty := 2
      hist := fun _t : ℕ => witnessHist
      state := fun _t : ℕ => witnessState }
  gates :=
    { quality := 1 / 2
      audit := 1
      attest := 1 }
  quantities :=
    { p := 8
      C := 2
      labour := 1
      wage := 3
      inputBill := 2
      maintenance := 1
      capex := 1
      financeIn := 0
      distributions := 0
      resale := 0
      reserveIn := 0
      reserveDraw := 0
      escrowIn := 0
      escrowOut := 0
      falseSettled := 0
      nextServiceable := fun _j : Fin 1 => 4
      newEvents := []
      nextDispute := witnessState }
  stocks :=
    { cash := 10
      reserve := 2
      receivables := 2
      escrow := 1
      serviceable := fun _j : Fin 1 => 4
      hist := witnessHist
      dispute := witnessState }

#print axioms EconomicEventRecognition.witnessPackage

/-- The witness dispute record is reachable: recognise `0`,
recognise `1`, finalise `0`, pay `0`, under universal admission
and closure. -/
theorem witness_reach :
    DisputeFinality.Reach (fun _i : ℕ => True)
      (fun _i : ℕ => False) (fun _i : ℕ => True) witnessState := by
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
  have h4 : DisputeFinality.Reach (fun _i : ℕ => True)
      (fun _i : ℕ => False) (fun _i : ℕ => True)
      (⟨insert 1 {0}, {0}, ∅, {0}⟩ : DisputeFinality.St) :=
    DisputeFinality.Reach.step h3
      (DisputeFinality.Step.pay ⟨insert 1 {0}, {0}, ∅, ∅⟩ 0
        (by simp) (by simp))
  have hrec : insert 1 ({0} : Finset ℕ) = {0, 1} := by
    ext x
    simp [or_comm]
  show DisputeFinality.Reach (fun _i : ℕ => True)
    (fun _i : ℕ => False) (fun _i : ℕ => True)
    (⟨{0, 1}, {0}, ∅, {0}⟩ : DisputeFinality.St)
  rw [← hrec]
  exact h4

#print axioms EconomicEventRecognition.witness_reach

/-- **Non-vacuity witness.** Every headline hypothesis holds at
date `0` with non-degenerate values: owed `7`, settled `5`,
receivables `2`, fraction `1 / 2`, receipts `8` on sales `16`. -/
theorem witness :
    RecognitionHypotheses witnessPackage 0 (fun _i : ℕ => True)
        (fun _i : ℕ => False) (fun _i : ℕ => True)
      ∧ owedAt (ledgerOf witnessPackage) 0 = 7
      ∧ settledAt (ledgerOf witnessPackage) 0 = 5
      ∧ ledgerReceivables (ledgerOf witnessPackage) 0 = 2
      ∧ psiOf witnessPackage = 1 / 2
      ∧ salesOf witnessPackage = 16
      ∧ (budgetLinesOf (psiOf witnessPackage)
          witnessPackage.quantities).receipts = 8
      ∧ (budgetLinesOf (psiOf witnessPackage)
          witnessPackage.quantities).receipts
        < salesOf witnessPackage := by
  have hhyp : RecognitionHypotheses witnessPackage 0
      (fun _i : ℕ => True) (fun _i : ℕ => False)
      (fun _i : ℕ => True) := {
    gate_valid := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        norm_num [witnessPackage]
    reach := witness_reach
    distinct := by decide
    history_wf := by
      show EventHistory.WF witnessHist
      refine ⟨?_, ?_⟩
      · decide
      · show List.Pairwise (fun a b : Event JobKind => a.time ≤ b.time)
          witnessHist
        refine List.Pairwise.cons ?_
          (List.Pairwise.cons ?_ List.Pairwise.nil)
        · intro a ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rw [ha]
        · intro a ha
          simp at ha
    hist_coherent := rfl
    dispute_coherent := rfl }
  have howed : owedAt (ledgerOf witnessPackage) 0 = 7 := by
    rw [package_owed_count]
    simp [witnessPackage, witnessHist, witnessState]
  have hsettled : settledAt (ledgerOf witnessPackage) 0 = 5 := by
    rw [package_settled_eq]
    have hdone : settledDone witnessPackage.book 0 = 5 := by
      rw [settledDone_eq (P := Fin 2)]
      simp [witnessPackage, witnessHist, witnessState]
    have hout : settledOutage witnessPackage.book 0 = 0 := by
      rw [settledOutage_eq (P := Fin 2)]
      simp [witnessPackage, witnessHist, witnessState]
    rw [hdone, hout]
  have hpsi : psiOf witnessPackage = 1 / 2 := by
    norm_num [psiOf, recognitionFraction, witnessPackage]
  have hsales : salesOf witnessPackage = 16 := by
    norm_num [salesOf, witnessPackage]
  have hreceipts : (budgetLinesOf (psiOf witnessPackage)
      witnessPackage.quantities).receipts = 8 := by
    have h := (package_receipts_from_clearing witnessPackage).1
    rw [h, hpsi]
    norm_num [witnessPackage]
  refine ⟨hhyp, howed, hsettled, ?_, hpsi, hsales, hreceipts, ?_⟩
  · simp only [ledgerReceivables, howed, hsettled]
    norm_num
  · rw [hreceipts, hsales]
    norm_num

#print axioms EconomicEventRecognition.witness

end EconomicEventRecognition
