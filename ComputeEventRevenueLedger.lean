/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RecognisedReceipts
import RightsObligations
import EventEconomy
import EventHistory
import ComputeFirmBudgetPath
import ComputeEventStateContracts
import DisputeFinality
import EscPrimitives

/-!
# Compute event revenue ledger (Stage 1217)

Stage B1 dated one book: one buyer, one operator, two contracts
(`useContract`, `serviceContract`), one metering history and one dispute
record per date. This stage generalises the book to a dated revenue ledger
over many contracts, buyers and operators sharing one event history and one
dispute state per date. Recognised revenue, settled revenue and receivables
decompose by contract and by party, telescope over dates, and reconcile with
the Stage 1149 dated budget without double counting. This is the accounting
spine Stages 1218–1226 price and gate; nothing in it is stochastic or
strategic.

The wave's cardinal accounting rule applies throughout: recognised, settled
and cash are three different stocks. `owedAt` reads the recognised set,
`settledAt` reads the paid set, and only the increment of `settledAt`
(`ledgerReceipts`) is cash. Signed outage and penalty legs enter as contracts
with payer and payee swapped, as in Stage B1; the net position of a named
party is a fibre of the book (`RightsObligations.right` less
`RightsObligations.duty`), not a new primitive.

**Results.**

* `ledger_decomposition`: owed and settled totals are the sum over contracts
  of the per-contract triggered totals, and the fibre forms by payee and by
  payer both exhaust the same total (`RightsObligations.total_fiber`,
  `RightsObligations.duty_eq_right`): aggregate recognised revenue equals
  aggregate recognised duty. The ledger creates no net claim.
* `ledger_telescope`: cumulative ledger receipts over a horizon are exactly
  the change in the settled stock, and at every date the owed increment
  splits into receipts plus the change in receivables, with no other term
  (the multi-contract form of Stage B1 `receipts_telescope` and
  `owed_increment_eq`).
* `settled_le_owed_ledger`: at a reachable dispute record, settled never
  exceeds final and final never exceeds recognised
  (`EventEconomy.institutional_consistent`); receivables are exactly the
  recognised-unsettled gap, a non-negative cast of a natural-number
  difference.
* `ledger_budget_join`: substituting `ledgerReceipts` for the receipts line
  of a Stage 1149 `Budget` gives the dated cash identity with ledger
  receipts in place of Stage B2's single-book receipts; and the two-contract
  `useContract`/`serviceContract` ledger of a Stage B1 `DatedBook` recovers
  B1 `receipts` and `receivables` exactly as the operator's net fibre.
* `history_discipline`: under `EventHistory.WF`, each settled obligation
  traces to a unique event (`RightsObligations.book_source`,
  `EventHistory.id_determines`), later-dated appended events are dated no
  earlier than existing ones (`EventHistory.wf_time_mono`), and appending
  events whose identifiers are unpaid leaves the settled stock unchanged:
  the ledger is append-only in its settled stock.
* `recognition_monotone_ledger`: enlarging the recognised set weakly raises
  owed revenue in aggregate and contract by contract
  (`EventEconomy.payable_mono`); shrinking it by reversal before payment
  weakly lowers owed and leaves settled unchanged. Recognition policy is a
  financing variable at ledger scale, as at book scale.
* `ledger_not_cash` (NEGATIVE): with an empty paid set at every date,
  receipts are exactly `0` at every date however positive recognised revenue
  and receivables are; and if nothing is ever recognised, reachability
  forces the paid set empty, so receipts are again `0`. A full ledger funds
  nothing until settlement moves.
* `duplicate_event_double_counts` (NEGATIVE): without the `WF`
  identifier-uniqueness hypothesis, the same event listed twice is owed
  twice, and `[e, e]` is not well-formed. Identifier discipline is a real
  hypothesis, not bookkeeping taste; whoever controls identifier assignment
  controls recognised revenue at the margin.

**Supplied:** the contract list, the dated histories, the dispute states,
and the prices and penalties inside the contracts. **Derived:** owed,
settled, receivables, dated receipts, the decomposition, the telescoping,
the ordering, the budget join and the monotonicity.

**Built on.** Stage B1 `RecognisedReceipts` (`DatedBook`, `receipts`,
`receivables`, `receipts_telescope`, `owed_increment_eq`,
`settled_le_recognised`, `unrecognised_unpaid`,
`recognised_unsettled_not_cash` — the regression target), Stage B2
`EscFinancedProject` (`escBudget`, `esc_budget_identity`), Stage 1149
`ComputeFirmBudgetPath` (`Budget`, `budget_identity`), Stage 1142
`ComputeEventStateContracts` (`JobKind`, `useContract`, `serviceContract`,
`buyer_owes`, `operator_owes`, `all_metered`, `reach_consistent`), Stage 1100
`EventEconomy` (`payable`, `payable_mono`, `institutional_consistent`),
`RightsObligations` (`book`, `total`, `total_fiber`, `duty_eq_right`,
`book_source`, `no_recognition_no_duty`), `EscPrimitives` (`Event`,
`Contract`, `triggered`, `triggered_source`, `triggered_length`),
`EventHistory` (`WF`, `id_determines`, `wf_time_mono`), Stage 1068
`DisputeFinality` (`St`, `Reach`, `reach_inv`).

**Status: PARTIAL.** The accounting is proved given supplied histories and
dispute states. Admission and dispute dynamics are Stages 1218–1219, buyer
solvency is still supplied (the payer is assumed to pay what settles), and
recognition is not truth: a recognised false job enters `owedAt` exactly as
a real one does (Stage B1 `false_job_funds`).

**Not claimed.** That histories are complete or truthful, that recognised
revenue is cash, or any number about a real economy.
-/

namespace ComputeEventRevenueLedger

open EscPrimitives

variable {P K : Type*} [DecidableEq K]

/-- A dated revenue ledger: many contracts sharing one event history and one
dispute record (`DisputeFinality.St`: recognised, final, reversed, paid) at
the opening of each date. Validity — histories accumulating, records evolving
by dispute steps from the empty record — enters as hypotheses (`Reach` at
each date, `EventHistory.WF` on histories), not fields. -/
structure RevenueLedger (P K : Type*) where
  contracts : List (Contract P K)
  hist : ℕ → List (Event K)
  state : ℕ → DisputeFinality.St

/-- What is owed on the whole ledger at the opening of date `t`: every
contract's triggered total at the recognised set. -/
def owedAt (L : RevenueLedger P K) (t : ℕ) : ℕ :=
  EventEconomy.payable L.contracts (L.hist t) (L.state t).recog

/-- What has settled on the whole ledger at the opening of date `t`: every
contract's triggered total at the paid set. -/
def settledAt (L : RevenueLedger P K) (t : ℕ) : ℕ :=
  EventEconomy.payable L.contracts (L.hist t) (L.state t).paid

/-- **Ledger receipts at date `t`**: cash arriving during `t`, the increment
in the settled stock, cast once from `ℕ` to `ℝ` so every later finance stage
sees only `ℝ`. Gross across contracts: penalty legs are separate contracts
with payer and payee swapped, and a named party's net receipts are the fibre
form `netReceipts` below. -/
def ledgerReceipts (L : RevenueLedger P K) (t : ℕ) : ℝ :=
  (settledAt L (t + 1) : ℝ) - settledAt L t

/-- **Ledger receivables at date `t`**: recognised-but-unsettled claims, owed
minus settled. A claim is not cash until paid; this is the exact gap. -/
def ledgerReceivables (L : RevenueLedger P K) (t : ℕ) : ℝ :=
  (owedAt L t : ℝ) - settledAt L t

/-- **Net receipts of a named party at date `t`**: the increment in what the
party is owed-and-paid (`RightsObligations.right` fibre of the settled book)
less the increment in what the party owes-and-has-paid
(`RightsObligations.duty` fibre). This is the Stage B1 receipts concept at
ledger scale; it can be negative and is not clamped. -/
def netReceipts [DecidableEq P] (L : RevenueLedger P K) (p : P) (t : ℕ) : ℝ :=
  (((RightsObligations.right
        (RightsObligations.book L.contracts (L.hist (t + 1)) (L.state (t + 1)).paid) p : ℤ)
      - RightsObligations.right
          (RightsObligations.book L.contracts (L.hist t) (L.state t).paid) p)
    - ((RightsObligations.duty
          (RightsObligations.book L.contracts (L.hist (t + 1)) (L.state (t + 1)).paid) p : ℤ)
        - RightsObligations.duty
            (RightsObligations.book L.contracts (L.hist t) (L.state t).paid) p) : ℝ)

/-- **The ledger decomposes by contract and by party.** Owed and settled
totals are the sum over contracts of the per-contract triggered totals, and
the payee fibres and the payer fibres of the recognised book both exhaust
the owed total: aggregate recognised revenue equals aggregate recognised
duty. The ledger creates no net claim; every unit owed to someone is owed
by someone. -/
theorem ledger_decomposition [DecidableEq P] [Fintype P] (L : RevenueLedger P K) (t : ℕ) :
    owedAt L t = (L.contracts.map
        fun c => RightsObligations.total (triggered c (L.hist t) (L.state t).recog)).sum
      ∧ settledAt L t = (L.contracts.map
          fun c => RightsObligations.total (triggered c (L.hist t) (L.state t).paid)).sum
      ∧ (∑ p, RightsObligations.right
            (RightsObligations.book L.contracts (L.hist t) (L.state t).recog) p)
          = owedAt L t
      ∧ (∑ p, RightsObligations.duty
            (RightsObligations.book L.contracts (L.hist t) (L.state t).recog) p)
          = owedAt L t := by
  have hsum : ∀ (cs : List (Contract P K)) (h : List (Event K)) (R : Finset ℕ),
      RightsObligations.total (RightsObligations.book cs h R)
        = (cs.map fun c => RightsObligations.total (triggered c h R)).sum := by
    intro cs h R
    induction cs with
    | nil => simp [RightsObligations.book, RightsObligations.total]
    | cons c cs ih =>
      simp only [RightsObligations.book, List.flatMap_cons, List.map_cons, List.sum_cons]
        at ih ⊢
      rw [EventEconomy.total_append, ih]
  refine ⟨hsum L.contracts (L.hist t) (L.state t).recog,
    hsum L.contracts (L.hist t) (L.state t).paid, ?_, ?_⟩
  · exact RightsObligations.total_fiber Obligation.payee
      (RightsObligations.book L.contracts (L.hist t) (L.state t).recog)
  · rw [RightsObligations.duty_eq_right]
    exact RightsObligations.total_fiber Obligation.payee
      (RightsObligations.book L.contracts (L.hist t) (L.state t).recog)

/-- **Ledger receipts telescope, and owed increments split exactly.**
Cumulative receipts over a horizon are the change in the settled stock;
dating creates and destroys nothing. At every date the owed increment is
receipts plus the change in receivables, with no other term: booking owed
increments as cash overstates receipts by exactly the receivables change
(the multi-contract form of Stage B1 `receipts_telescope` and
`owed_increment_eq`). -/
theorem ledger_telescope (L : RevenueLedger P K) (T : ℕ) :
    (∑ t ∈ Finset.range T, ledgerReceipts L t)
        = (settledAt L T : ℝ) - settledAt L 0
      ∧ ∀ t, (owedAt L (t + 1) : ℝ) - owedAt L t
          = ledgerReceipts L t + (ledgerReceivables L (t + 1) - ledgerReceivables L t) := by
  constructor
  · induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [ledgerReceipts]
      ring
  · intro t
    simp only [ledgerReceipts, ledgerReceivables]
    ring

/-- **Settled never exceeds final, and final never exceeds recognised**, at
a reachable dispute record (`EventEconomy.institutional_consistent`, the
ledger form of Stage B1 `settled_le_recognised` and Stage 1142
`reach_consistent`). Receivables are exactly the recognised-unsettled gap:
the cast of a natural-number difference, hence non-negative. -/
theorem settled_le_owed_ledger {adm upholds closed : ℕ → Prop} (L : RevenueLedger P K)
    (t : ℕ) (ht : DisputeFinality.Reach adm upholds closed (L.state t)) :
    settledAt L t
        ≤ EventEconomy.payable L.contracts (L.hist t) (L.state t).fin
      ∧ EventEconomy.payable L.contracts (L.hist t) (L.state t).fin ≤ owedAt L t
      ∧ ledgerReceivables L t = ((owedAt L t - settledAt L t : ℕ) : ℝ)
      ∧ 0 ≤ ledgerReceivables L t := by
  obtain ⟨h1, h2, -, -⟩ :=
    EventEconomy.institutional_consistent ht L.contracts (L.hist t)
  have hle : settledAt L t ≤ owedAt L t := h1.trans h2
  refine ⟨h1, h2, ?_, ?_⟩
  · simp only [ledgerReceivables]
    rw [Nat.cast_sub hle]
  · simp only [ledgerReceivables]
    exact sub_nonneg.2 (by exact_mod_cast hle)

/-- **The ledger joins the dated budget, and Stage B1 is recovered exactly.**
Substituting `ledgerReceipts` for the receipts line of a Stage 1149 `Budget`
gives the dated cash identity with ledger receipts in place of Stage B2's
single-book receipts (`ComputeFirmBudgetPath.budget_identity` at the
substituted budget, as `EscFinancedProject.esc_budget_identity` does for one
book): owed-but-unsettled amounts do not appear among the inflows. And the
two-contract ledger of a Stage B1 `DatedBook` — `useContract` and
`serviceContract` over the book's history and dispute states — recovers B1
`receipts` as the operator's net fibre and B1 `receivables` as the
operator's net recognised-unsettled fibre, provided buyer and operator are
distinct parties. -/
theorem ledger_budget_join [DecidableEq P] (L : RevenueLedger P K)
    (lines : ComputeFirmBudgetPath.Budget) (t : ℕ)
    (b : RecognisedReceipts.DatedBook P) (hne : b.buyer ≠ b.op) :
    ({ lines with receipts := ledgerReceipts L } : ComputeFirmBudgetPath.Budget).cash (t + 1)
        = ({ lines with receipts := ledgerReceipts L } :
            ComputeFirmBudgetPath.Budget).cash t
          + ledgerReceipts L t + lines.resaleProceeds t + lines.financeIn t
          - lines.inputCost t - lines.wages t - lines.maintenance t
          - lines.capex t - lines.distributions t
      ∧ netReceipts
            ⟨[ComputeEventStateContracts.useContract b.buyer b.op b.price,
              ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty],
              b.hist, b.state⟩ b.op t
          = RecognisedReceipts.receipts b t
      ∧ ((((RightsObligations.right
              (RightsObligations.book
                [ComputeEventStateContracts.useContract b.buyer b.op b.price,
                  ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty]
                (b.hist t) (b.state t).recog) b.op : ℤ)
            - RightsObligations.duty
                (RightsObligations.book
                  [ComputeEventStateContracts.useContract b.buyer b.op b.price,
                    ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty]
                  (b.hist t) (b.state t).recog) b.op)
          - ((RightsObligations.right
                (RightsObligations.book
                  [ComputeEventStateContracts.useContract b.buyer b.op b.price,
                    ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty]
                  (b.hist t) (b.state t).paid) b.op : ℤ)
              - RightsObligations.duty
                  (RightsObligations.book
                    [ComputeEventStateContracts.useContract b.buyer b.op b.price,
                      ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty]
                    (b.hist t) (b.state t).paid) b.op) : ℝ))
          = RecognisedReceipts.receivables b t := by
  refine ⟨ComputeFirmBudgetPath.budget_identity
    (b := { lines with receipts := ledgerReceipts L }) t, ?_, ?_⟩
  · -- The two-contract book splits into the use leg and the service leg, and
    -- the operator's fibres pick out exactly the Stage B1 settled amounts.
    have hbook : ∀ (h : List (Event ComputeEventStateContracts.JobKind)) (R : Finset ℕ),
        RightsObligations.book
            [ComputeEventStateContracts.useContract b.buyer b.op b.price,
              ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty] h R
          = triggered (ComputeEventStateContracts.useContract b.buyer b.op b.price) h R
            ++ triggered (ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty)
                h R := by
      intro h R
      simp [RightsObligations.book]
    have hright : ∀ (h : List (Event ComputeEventStateContracts.JobKind)) (R : Finset ℕ),
        RightsObligations.right
            (RightsObligations.book
              [ComputeEventStateContracts.useContract b.buyer b.op b.price,
                ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty] h R) b.op
          = RightsObligations.total
              (triggered (ComputeEventStateContracts.useContract b.buyer b.op b.price) h R) := by
      intro h R
      rw [hbook, RightsObligations.right, List.filter_append, EventEconomy.total_append]
      have huse : (triggered (ComputeEventStateContracts.useContract b.buyer b.op b.price)
            h R).filter (fun o => o.payee = b.op)
          = triggered (ComputeEventStateContracts.useContract b.buyer b.op b.price) h R := by
        apply List.filter_eq_self.2
        intro o ho
        obtain ⟨e, -, -, -, rfl⟩ := triggered_source ho
        simp [ComputeEventStateContracts.useContract]
      have hserv : (triggered
            (ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty)
            h R).filter (fun o => o.payee = b.op) = [] := by
        apply List.filter_eq_nil_iff.2
        intro o ho
        obtain ⟨e, -, -, -, rfl⟩ := triggered_source ho
        simp [ComputeEventStateContracts.serviceContract, hne]
      rw [huse, hserv]
      simp [RightsObligations.total]
    have hduty : ∀ (h : List (Event ComputeEventStateContracts.JobKind)) (R : Finset ℕ),
        RightsObligations.duty
            (RightsObligations.book
              [ComputeEventStateContracts.useContract b.buyer b.op b.price,
                ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty] h R) b.op
          = RightsObligations.total
              (triggered (ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty)
                h R) := by
      intro h R
      rw [hbook, RightsObligations.duty, List.filter_append, EventEconomy.total_append]
      have huse : (triggered (ComputeEventStateContracts.useContract b.buyer b.op b.price)
            h R).filter (fun o => o.payer = b.op) = [] := by
        apply List.filter_eq_nil_iff.2
        intro o ho
        obtain ⟨e, -, -, -, rfl⟩ := triggered_source ho
        simp [ComputeEventStateContracts.useContract, hne]
      have hserv : (triggered
            (ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty)
            h R).filter (fun o => o.payer = b.op)
          = triggered (ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty)
              h R := by
        apply List.filter_eq_self.2
        intro o ho
        obtain ⟨e, -, -, -, rfl⟩ := triggered_source ho
        simp [ComputeEventStateContracts.serviceContract]
      rw [huse, hserv]
      simp [RightsObligations.total]
    simp only [netReceipts, RecognisedReceipts.receipts, RecognisedReceipts.settledDone,
      RecognisedReceipts.settledOutage, hright, hduty]
  · have hbook : ∀ (h : List (Event ComputeEventStateContracts.JobKind)) (R : Finset ℕ),
        RightsObligations.book
            [ComputeEventStateContracts.useContract b.buyer b.op b.price,
              ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty] h R
          = triggered (ComputeEventStateContracts.useContract b.buyer b.op b.price) h R
            ++ triggered (ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty)
                h R := by
      intro h R
      simp [RightsObligations.book]
    have hright : ∀ (h : List (Event ComputeEventStateContracts.JobKind)) (R : Finset ℕ),
        RightsObligations.right
            (RightsObligations.book
              [ComputeEventStateContracts.useContract b.buyer b.op b.price,
                ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty] h R) b.op
          = RightsObligations.total
              (triggered (ComputeEventStateContracts.useContract b.buyer b.op b.price) h R) := by
      intro h R
      rw [hbook, RightsObligations.right, List.filter_append, EventEconomy.total_append]
      have huse : (triggered (ComputeEventStateContracts.useContract b.buyer b.op b.price)
            h R).filter (fun o => o.payee = b.op)
          = triggered (ComputeEventStateContracts.useContract b.buyer b.op b.price) h R := by
        apply List.filter_eq_self.2
        intro o ho
        obtain ⟨e, -, -, -, rfl⟩ := triggered_source ho
        simp [ComputeEventStateContracts.useContract]
      have hserv : (triggered
            (ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty)
            h R).filter (fun o => o.payee = b.op) = [] := by
        apply List.filter_eq_nil_iff.2
        intro o ho
        obtain ⟨e, -, -, -, rfl⟩ := triggered_source ho
        simp [ComputeEventStateContracts.serviceContract, hne]
      rw [huse, hserv]
      simp [RightsObligations.total]
    have hduty : ∀ (h : List (Event ComputeEventStateContracts.JobKind)) (R : Finset ℕ),
        RightsObligations.duty
            (RightsObligations.book
              [ComputeEventStateContracts.useContract b.buyer b.op b.price,
                ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty] h R) b.op
          = RightsObligations.total
              (triggered (ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty)
                h R) := by
      intro h R
      rw [hbook, RightsObligations.duty, List.filter_append, EventEconomy.total_append]
      have huse : (triggered (ComputeEventStateContracts.useContract b.buyer b.op b.price)
            h R).filter (fun o => o.payer = b.op) = [] := by
        apply List.filter_eq_nil_iff.2
        intro o ho
        obtain ⟨e, -, -, -, rfl⟩ := triggered_source ho
        simp [ComputeEventStateContracts.useContract, hne]
      have hserv : (triggered
            (ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty)
            h R).filter (fun o => o.payer = b.op)
          = triggered (ComputeEventStateContracts.serviceContract b.op b.buyer b.penalty)
              h R := by
        apply List.filter_eq_self.2
        intro o ho
        obtain ⟨e, -, -, -, rfl⟩ := triggered_source ho
        simp [ComputeEventStateContracts.serviceContract]
      rw [huse, hserv]
      simp [RightsObligations.total]
    simp only [RecognisedReceipts.receivables, RecognisedReceipts.owedDone,
      RecognisedReceipts.owedOutage, RecognisedReceipts.settledDone,
      RecognisedReceipts.settledOutage, hright, hduty]
    push_cast
    ring

/-- **History discipline: unique tracing, dated appends, settled stock
append-only.** Under `EventHistory.WF` on the date-`t` history, each settled
obligation traces to a contract and an event, and that event is the unique
event of the history carrying its identifier
(`RightsObligations.book_source`, `EventHistory.id_determines`). Events
appended after a well-formed history are dated no earlier than the events
already recorded (`EventHistory.wf_time_mono`). And appending events whose
identifiers are unpaid does not change the settled stock: later metering
cannot rewrite earlier settlement. -/
theorem history_discipline (L : RevenueLedger P K) (t : ℕ)
    (hw : EventHistory.WF (L.hist t)) :
    (∀ o ∈ RightsObligations.book L.contracts (L.hist t) (L.state t).paid,
        ∃ c ∈ L.contracts, ∃ e ∈ L.hist t,
          e.id ∈ (L.state t).paid ∧ e.kind = c.trigger
            ∧ o = ⟨c.payer, c.payee, c.amount, e.id⟩
            ∧ ∀ e' ∈ L.hist t, e'.id = e.id → e' = e)
      ∧ (∀ h₂ : List (Event K), EventHistory.WF (L.hist t ++ h₂) →
          ∀ a ∈ L.hist t, ∀ b ∈ h₂, a.time ≤ b.time)
      ∧ (∀ h₂ : List (Event K), (∀ e ∈ h₂, e.id ∉ (L.state t).paid) →
          EventEconomy.payable L.contracts (L.hist t ++ h₂) (L.state t).paid
            = settledAt L t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro o ho
    obtain ⟨c, hc, e, he, hid, hk, rfl⟩ := RightsObligations.book_source ho
    exact ⟨c, hc, e, he, hid, hk, rfl,
      fun e' he' hids => EventHistory.id_determines hw he' he hids⟩
  · intro h₂ hw₂ a ha b hb
    exact EventHistory.wf_time_mono hw₂ ha hb
  · intro h₂ h₂paid
    have htrig : ∀ c : Contract P K,
        triggered c (L.hist t ++ h₂) (L.state t).paid
          = triggered c (L.hist t) (L.state t).paid := by
      intro c
      simp only [triggered, List.filter_append, List.map_append]
      have hnil : (h₂.filter fun e => decide (Fires c (L.state t).paid e)) = [] := by
        apply List.filter_eq_nil_iff.2
        intro e he
        simp [Fires, h₂paid e he]
      rw [hnil]
      simp
    have hbook : ∀ cs : List (Contract P K),
        RightsObligations.book cs (L.hist t ++ h₂) (L.state t).paid
          = RightsObligations.book cs (L.hist t) (L.state t).paid := by
      intro cs
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        show triggered c (L.hist t ++ h₂) (L.state t).paid
            ++ RightsObligations.book cs (L.hist t ++ h₂) (L.state t).paid
          = triggered c (L.hist t) (L.state t).paid
            ++ RightsObligations.book cs (L.hist t) (L.state t).paid
        rw [htrig c, ih]
    exact congrArg RightsObligations.total (hbook L.contracts)

/-- **Recognition policy is a financing variable at ledger scale.**
Enlarging the recognised set, same history, weakly raises owed revenue in
aggregate (`EventEconomy.payable_mono`) and contract by contract. Shrinking
it by reversal before payment — erasing one identifier from the recognised
set at date `t` — weakly lowers owed at `t` and leaves the settled stock at
`t` unchanged, because settlement reads the paid set only (the ledger form
of Stage B1 `reversal_before_payment` and `owed_mono_recog`). -/
theorem recognition_monotone_ledger (L : RevenueLedger P K) (t : ℕ)
    {R R' : Finset ℕ} (hR : R ⊆ R') (i : ℕ) :
    EventEconomy.payable L.contracts (L.hist t) R
        ≤ EventEconomy.payable L.contracts (L.hist t) R'
      ∧ (∀ c ∈ L.contracts,
          RightsObligations.total (triggered c (L.hist t) R)
            ≤ RightsObligations.total (triggered c (L.hist t) R'))
      ∧ owedAt ⟨L.contracts, L.hist,
            Function.update L.state t
              { L.state t with recog := (L.state t).recog.erase i }⟩ t
          ≤ owedAt L t
      ∧ settledAt ⟨L.contracts, L.hist,
            Function.update L.state t
              { L.state t with recog := (L.state t).recog.erase i }⟩ t
          = settledAt L t := by
  refine ⟨EventEconomy.payable_mono L.contracts (L.hist t) hR,
    fun c _ => EscTransition.total_mono (c := c) (h := L.hist t) hR, ?_, ?_⟩
  · simp only [owedAt, Function.update_self]
    exact EventEconomy.payable_mono L.contracts (L.hist t) (Finset.erase_subset i _)
  · simp only [settledAt, Function.update_self]

/-- **NEGATIVE: a full ledger is not cash.** With an empty paid set at every
date, the settled stock is `0` and receipts are exactly `0` at every date,
however positive recognised revenue and receivables are: recognised but
unsettled claims fund nothing until settlement moves (the ledger form of
Stage B1 `recognised_unsettled_not_cash`). And if nothing is ever
recognised, reachability forces the paid set empty at every date, so
receipts are again exactly `0` however much work the histories record (the
ledger form of Stage B1 `unrecognised_unpaid`). -/
theorem ledger_not_cash {adm upholds closed : ℕ → Prop} (L : RevenueLedger P K)
    (hpaid : ∀ t, (L.state t).paid = ∅) (t : ℕ) :
    settledAt L t = 0 ∧ ledgerReceipts L t = 0
      ∧ (0 < owedAt L t → 0 < ledgerReceivables L t)
      ∧ ((∀ s, DisputeFinality.Reach adm upholds closed (L.state s))
          → (∀ s, (L.state s).recog = ∅) → ledgerReceipts L t = 0) := by
  have hsettled : ∀ s, settledAt L s = 0 := by
    intro s
    simp only [settledAt, hpaid s, EventEconomy.payable,
      RightsObligations.no_recognition_no_duty, RightsObligations.total,
      List.map_nil, List.sum_nil]
  refine ⟨hsettled t, by simp [ledgerReceipts, hsettled], ?_, ?_⟩
  · intro hpos
    simp only [ledgerReceivables, hsettled t, Nat.cast_zero, sub_zero]
    exact_mod_cast hpos
  · intro hreach hrecog
    have hpaid' : ∀ s, (L.state s).paid = ∅ := by
      intro s
      obtain ⟨hfr, hpf, -, -⟩ := DisputeFinality.reach_inv (hreach s)
      rw [hrecog s] at hfr
      exact Finset.eq_empty_of_forall_notMem fun j hj => by
        have := hfr (hpf hj)
        simp at this
    have hsettled' : ∀ s, settledAt L s = 0 := by
      intro s
      simp only [settledAt, hpaid' s, EventEconomy.payable,
        RightsObligations.no_recognition_no_duty, RightsObligations.total,
        List.map_nil, List.sum_nil]
    simp [ledgerReceipts, hsettled']

/-- **NEGATIVE: a duplicated event is owed twice.** Without the `WF`
identifier-uniqueness hypothesis, listing the same triggering event twice
doubles what the contract owes, in triggered-total form and in payable form,
and the duplicated history is not well-formed. Identifier discipline is a
real hypothesis, not bookkeeping taste: whoever controls identifier
assignment controls recognised revenue at the margin. -/
theorem duplicate_event_double_counts (c : Contract P K) (e : Event K)
    (hkind : e.kind = c.trigger) :
    RightsObligations.total (triggered c [e, e] {e.id}) = 2 * c.amount
      ∧ RightsObligations.total (triggered c [e] {e.id}) = c.amount
      ∧ EventEconomy.payable [c] [e, e] {e.id} = 2 * c.amount
      ∧ ¬ EventHistory.WF [e, e] := by
  have hcount2 : List.countP (fun e' => decide (Fires c {e.id} e')) [e, e] = 2 := by
    simp [Fires, hkind]
  have hcount1 : List.countP (fun e' => decide (Fires c {e.id} e')) [e] = 1 := by
    simp [Fires, hkind]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [RightsObligations.duty_contract, hcount2]
    ring
  · rw [RightsObligations.duty_contract, hcount1, mul_one]
  · simp only [EventEconomy.payable, RightsObligations.book, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    rw [RightsObligations.duty_contract, hcount2]
    ring
  · intro hw
    have := hw.1
    simp at this

end ComputeEventRevenueLedger

#print axioms ComputeEventRevenueLedger.ledger_decomposition
#print axioms ComputeEventRevenueLedger.ledger_telescope
#print axioms ComputeEventRevenueLedger.settled_le_owed_ledger
#print axioms ComputeEventRevenueLedger.ledger_budget_join
#print axioms ComputeEventRevenueLedger.history_discipline
#print axioms ComputeEventRevenueLedger.recognition_monotone_ledger
#print axioms ComputeEventRevenueLedger.ledger_not_cash
#print axioms ComputeEventRevenueLedger.duplicate_event_double_counts
