/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EvidenceGate
import RecognitionTransitions
import EventHistory
import AtomicEscrow
import EscrowDispatcher
import EscrowSnapshot
import IntegerEscrowRefinement
import ComputeEventRevenueLedger
import RecognisedReceipts
import EventEconomy
import EscPrimitives
import CanonicalState
import EvidenceAdmission
import ComputeEventStateContracts
import RightsObligations
import PrimaryEscrow

/-!
# Compute settlement replay consistency (Stage 1224)

Stages 1217–1223 built the conversion layer as accounting and gates: a
dated revenue ledger over many contracts (1217), evidence quality chosen
at a cost (1218), appeals with delay priced into funding (1219), an audit
budget that must itself be financed (1220), attestation under common-mode
correlation (1221), contingent payment rights (1222), and escrow, reserve
and waterfall joined without double counting (1223). This stage states
the settlement machine underneath them as a deterministic, replayable
computation: the same admitted log always settles to the same state,
retries are idempotent, stale or conflicting submissions change nothing,
snapshots round-trip canonically, and the replayed settled total is the
Stage 1217 ledger settled stock. None of this makes the log true.
Consistency is a property of the machine; truth is Stages 1218–1221.

Recognised, settled and cash remain three different stocks. Replay
reproduces the settled stock from the admitted log and the paid set; it
creates no recognition, no settlement and no cash that the log does not
already contain, and a falsely admitted event replays exactly as
faithfully as a true one.

**Results.**

* `replay_deterministic`: replaying the admitted record from the initial
  state reproduces the gated run at every date
  (`EvidenceGate.replay_log`); the record is append-only, so log prefixes
  replay to prefix states (`EvidenceGate.log_prefix`,
  `RecognitionTransitions.reach_prefix`); every executed step was
  certified (`EvidenceGate.gated_executed_certified`) and a certified
  date executes exactly the canonical step (`EvidenceGate.gated_step`);
  reachable recognition records are duplicate-free
  (`RecognitionTransitions.reach_nodup`) and each recognition step adds
  exactly one identifier (`RecognitionTransitions.step_card`).
* `retry_idempotent`: a submission commits exactly when the snapshot
  context matches, the request identifier is fresh and the expected
  revision is current (`AtomicEscrow.committed_iff`); every
  non-committing submission leaves the store unchanged
  (`AtomicEscrow.noncommit_unchanged`); resubmitting a committed request
  replays the cached outcome and changes nothing
  (`AtomicEscrow.cached_retry`, `AtomicEscrow.fresh_retry` — the retry
  does not rerun the evidence checks, so changed check functions cannot
  change the outcome); conflicting reuse of a request identifier and
  stale-revision submissions are rejected unchanged
  (`AtomicEscrow.conflicting_retry`, `AtomicEscrow.stale_unchanged`);
  journal entries are retained and journal identifiers stay
  duplicate-free (`AtomicEscrow.journal_retained`,
  `AtomicEscrow.journal_ids_nodup`).
* `snapshot_roundtrip`: canonical snapshots encode and decode
  bijectively (`EscrowSnapshot.decode_encode`,
  `EscrowSnapshot.encode_injective`); every accepted wire form is the
  canonical encoding of the snapshot it decodes to
  (`EscrowSnapshot.accepted_canonical`), so noncanonical rows, lengths
  and receipt duplicates are rejected rather than silently read; a
  snapshot from a mismatched context is rejected
  (`EscrowSnapshot.mismatched_context_rejected`); a saved post-run
  snapshot restores the exact state (`EscrowSnapshot.saved_run_restores`)
  and its real-valued validity (`EscrowSnapshot.restored_initial_valid`).
* `dispatch_soundness`: accepted dispatcher events are exactly the
  guarded steps (`EscrowDispatcher.accepted_iff_guard`,
  `EscrowDispatcher.accepted_sound`); rejected events leave the state
  unchanged (`EscrowDispatcher.rejected_unchanged`); runs preserve
  reachability, cash conservation and receipt monotonicity
  (`EscrowDispatcher.run_reachable`,
  `EscrowDispatcher.run_cash_conservation`,
  `EscrowDispatcher.run_receipts_monotone`); integer minor-unit
  settlement refines real-valued settlement step by step and over whole
  histories (`IntegerEscrow.step_refines`,
  `IntegerEscrow.reachable_refines`, `IntegerEscrow.reachable_valid`,
  `IntegerEscrow.total_cash_conservation`,
  `IntegerEscrow.released_accounting`).
* `ledger_replay_join`: the replayed settled total of a Stage 1217
  ledger at its paid set is exactly the ledger settled stock, and at its
  recognised set exactly the owed stock; under
  `EventHistory.WF` each identifier in the history determines its event
  (`EventHistory.id_determines`, `EventHistory.find_id`); journal
  identifiers are retained and duplicate-free through submissions and
  whole runs, and stored event rows identify their events
  (`AtomicEscrow.eventRow_injective`), so replay cannot double-settle an
  event — the Stage 1217 `duplicate_event_double_counts` failure needs a
  non-well-formed history and is excluded by construction here.
* `regressions`: an empty log settles to zero at every recognised set;
  one admitted done-event settles to Stage B1 single-job receipts
  (`RecognisedReceipts.false_job_funds` form); a dispute-free log in
  which every finished job is paid recovers the Stage B1 `all_settled`
  form; the empty record replays to the initial state, and empty
  submission and dispatch runs are the identity.
* `replay_not_truth` (NEGATIVE): a certified quorum is compatible with a
  false reported figure (`EvidenceGate.certified_not_true`), an admitted
  done-event pays exactly `price` in receipts whether or not the work
  was done (exhibited concretely below), and replay still reproduces
  the resulting state exactly. Replay consistency certifies the
  computation, never the inputs; marketing determinism as correctness is
  the conversion-layer version of booking receivables at par.
* `consistency_not_liveness` (NEGATIVE): a gate that never certifies
  settles nothing forever — the gated run holds at the initial state,
  the record stays empty and replay returns the initial state at every
  date — while remaining perfectly consistent and append-only. Safety
  without liveness is a frozen ledger, and who controls certification
  controls whether settlement happens at all. Liveness is not claimed
  here or in `EvidenceSafety`; it is a governance property (Wave 9).

**Supplied:** the admitted log and contract list, the gate and dispatch
rules, the snapshot context, and the check functions `cc`/`sc` with
their soundness hypotheses. **Derived:** determinism, idempotence,
round-trip, dispatch soundness, the ledger join, and the two boundary
results.

**Built on.** Stage 1217 `ComputeEventRevenueLedger` (`RevenueLedger`,
`owedAt`, `settledAt`, `duplicate_event_double_counts` — the replay
target), Stage B1 `RecognisedReceipts` (`DatedBook`, `receipts`,
`settledDone`, `settledOutage`, `false_job_funds`, `all_settled`),
Stage 1142 `ComputeEventStateContracts` (`JobKind`),
`EvidenceAdmission` (`Admits`, `authYes`), `EvidenceGate` (`Gate`,
`Cert`, `gatedRun`, `log`, `replay`, `replay_log`, `log_prefix`,
`gated_executed_certified`, `gated_step`, `certified_not_true`),
`RecognitionTransitions` (`Step`, `Reach`, `Run`, `reach_nodup`,
`reach_prefix`, `step_card`), `EventHistory` (`WF`, `id_determines`,
`find_id`), `AtomicEscrow` (`Request`, `requestKey`, `Entry`, `Store`,
`Mode`, `lookup`, `submit`, `run`, `committed_iff`,
`noncommit_unchanged`, `cached_retry`, `conflicting_retry`,
`stale_unchanged`, `fresh_retry`, `journal_retained`,
`journal_ids_nodup`, `run_ids_nodup`, `eventRow_injective`),
`EscrowDispatcher` (`Event`, `Guard`, `dispatch`, `run`,
`accepted_iff_guard`, `accepted_sound`, `rejected_unchanged`,
`run_reachable`, `run_cash_conservation`, `run_receipts_monotone`),
`EscrowSnapshot` (`Wire`, `Snapshot`, `encode`, `decode`, `context`,
`loadBound`, `afterRun`, `decode_encode`, `accepted_canonical`,
`encode_injective`, `mismatched_context_rejected`,
`saved_run_restores`, `restored_initial_valid`),
`IntegerEscrowRefinement` (`IntegerEscrow.Step`,
`IntegerEscrow.Reachable`, `IntegerEscrow.step_refines`,
`IntegerEscrow.reachable_refines`, `IntegerEscrow.reachable_valid`,
`IntegerEscrow.total_cash_conservation`,
`IntegerEscrow.released_accounting`), Stage 1100 `EventEconomy`
(`payable`), `EscPrimitives` (`Event`, `Contract`), `CanonicalState`
(`Inputs`, `State`, `step`), `RightsObligations` (`book`, `total`),
`PrimaryEscrow` (`Step`, `Reachable`, `Valid`).

**Status: PARTIAL.** Consistency of the specified machine is proved:
deterministic replay, idempotent retry, canonical snapshots, guarded
dispatch and the ledger join. The storage backend, transport and the
soundness of the external checks `cc`/`sc` are outside the model, per
the machinery modules' headers; admission truth is Stages 1218–1221,
and who sets the gate, quorum and check rules is Wave 9 governance.

**Not claimed.** That the admitted log is true, complete or live; that
replay consistency is correctness; or any number about a real economy.
-/

namespace ComputeSettlementReplayConsistency

open scoped BigOperators Classical

open EscPrimitives

variable {P K : Type*} [DecidableEq K]

/-- A settlement log: the contract list and the admitted event history
whose settlement is replayed. Well-formedness of the history
(`EventHistory.WF`) and the paid/recognised sets enter as hypotheses,
not fields, as in Stage 1217. -/
structure SettlementLog (P K : Type*) where
  contracts : List (Contract P K)
  events : List (Event K)

/-- **The replayed settled total** of a settlement log at a set `R` of
paid (or recognised) identifiers: the Stage 1100 payable total of the
contracts over the admitted history. Replay reads the log; it adds no
recognition and no cash. -/
def replaySettled (L : SettlementLog P K) (R : Finset ℕ) : ℕ :=
  EventEconomy.payable L.contracts L.events R

/-- **Replay is deterministic.** Replaying the admitted record from the
initial state reproduces the gated run at every date; the record is
append-only, so prefixes replay to prefix states; every executed step
was certified, and a certified date executes exactly the canonical
step. Reachable recognition records are duplicate-free and each
recognition step adds exactly one identifier. -/
theorem replay_deterministic {H J S A : Type*} [Fintype H] [Fintype J] [Fintype S]
    [Nonempty H] {N : J → ℝ} (hN : ∀ j, 0 < N j) (G : EvidenceGate.Gate A J)
    (x : ℕ → CanonicalState.Inputs H J S) (s0 : CanonicalState.State H J N) :
    (∀ t, EvidenceGate.replay hN s0 (EvidenceGate.log G x t)
        = EvidenceGate.gatedRun hN G x s0 t)
      ∧ (∀ t k, EvidenceGate.log G x t <+: EvidenceGate.log G x (t + k))
      ∧ (∀ t, EvidenceGate.gatedRun hN G x s0 (t + 1)
            ≠ EvidenceGate.gatedRun hN G x s0 t
          → EvidenceGate.Cert G t)
      ∧ (∀ t, EvidenceGate.Cert G t
          → EvidenceGate.gatedRun hN G x s0 (t + 1)
            = CanonicalState.step hN (x t) (EvidenceGate.gatedRun hN G x s0 t))
      ∧ (∀ {adm : ℕ → Prop} {s t : List ℕ},
          RecognitionTransitions.Run adm s t → s <+: t)
      ∧ (∀ {adm : ℕ → Prop} {s : List ℕ},
          RecognitionTransitions.Reach adm s → s.Nodup)
      ∧ (∀ {adm : ℕ → Prop} {s t : List ℕ},
          RecognitionTransitions.Step adm s t
          → t.toFinset.card = s.toFinset.card + 1) := by
  refine ⟨EvidenceGate.replay_log hN G x s0,
    fun t k => EvidenceGate.log_prefix G x t k,
    fun t h => EvidenceGate.gated_executed_certified hN G x s0 t h,
    fun t hc => EvidenceGate.gated_step hN G x s0 t hc, ?_, ?_, ?_⟩
  · intro adm s t h
    exact RecognitionTransitions.reach_prefix h
  · intro adm s h
    exact RecognitionTransitions.reach_nodup h
  · intro adm s t h
    exact RecognitionTransitions.step_card h

/-- **Retry is idempotent.** A submission commits exactly when the
snapshot context matches, the request identifier is fresh and the
expected revision is current; every non-committing submission leaves
the store unchanged. Resubmitting a committed request replays the
cached outcome and changes nothing, even under changed check functions;
conflicting reuse of a request identifier and stale-revision
submissions are rejected unchanged. Journal entries are retained and
journal identifiers stay duplicate-free. -/
theorem retry_idempotent {n : ℕ} (expected : EscrowSnapshot.Wire)
    (cc sc : Fin n → ℕ → ℕ → Bool) (s : AtomicEscrow.Store n)
    (r : AtomicEscrow.Request n) :
    ((AtomicEscrow.submit expected cc sc s r).mode = .committed ↔
        EscrowSnapshot.context s.current = expected
          ∧ AtomicEscrow.lookup r.id s.journal = none
          ∧ r.expectedRevision = s.current.revision)
      ∧ ((AtomicEscrow.submit expected cc sc s r).mode ≠ .committed
          → (AtomicEscrow.submit expected cc sc s r).store = s)
      ∧ (∀ old : AtomicEscrow.Entry n,
          EscrowSnapshot.context s.current = expected
          → AtomicEscrow.lookup r.id s.journal = some old
          → AtomicEscrow.requestKey old.request = AtomicEscrow.requestKey r
          → AtomicEscrow.submit expected cc sc s r = ⟨.replay, s, some old⟩)
      ∧ (∀ old : AtomicEscrow.Entry n,
          EscrowSnapshot.context s.current = expected
          → AtomicEscrow.lookup r.id s.journal = some old
          → AtomicEscrow.requestKey old.request ≠ AtomicEscrow.requestKey r
          → AtomicEscrow.submit expected cc sc s r = ⟨.conflict, s, none⟩)
      ∧ (EscrowSnapshot.context s.current = expected
          → AtomicEscrow.lookup r.id s.journal = none
          → r.expectedRevision ≠ s.current.revision
          → AtomicEscrow.submit expected cc sc s r = ⟨.stale, s, none⟩)
      ∧ ((AtomicEscrow.submit expected cc sc s r).mode = .committed
          → ∀ cc' sc' : Fin n → ℕ → ℕ → Bool,
            (AtomicEscrow.submit expected cc' sc'
                (AtomicEscrow.submit expected cc sc s r).store r).mode = .replay
              ∧ (AtomicEscrow.submit expected cc' sc'
                  (AtomicEscrow.submit expected cc sc s r).store r).store
                = (AtomicEscrow.submit expected cc sc s r).store
              ∧ (AtomicEscrow.submit expected cc' sc'
                  (AtomicEscrow.submit expected cc sc s r).store r).outcome
                = (AtomicEscrow.submit expected cc sc s r).outcome)
      ∧ (∀ e ∈ s.journal,
          e ∈ (AtomicEscrow.submit expected cc sc s r).store.journal)
      ∧ ((s.journal.map fun e => e.request.id).Nodup
          → ((AtomicEscrow.submit expected cc sc s r).store.journal.map
              fun e => e.request.id).Nodup) :=
  ⟨AtomicEscrow.committed_iff expected cc sc s r,
    fun h => AtomicEscrow.noncommit_unchanged expected cc sc s r h,
    fun old hc hl hk =>
      AtomicEscrow.cached_retry expected cc sc s r old hc hl hk,
    fun old hc hl hk =>
      AtomicEscrow.conflicting_retry expected cc sc s r old hc hl hk,
    fun hc hl hv => AtomicEscrow.stale_unchanged expected cc sc s r hc hl hv,
    fun h cc' sc' => AtomicEscrow.fresh_retry expected cc sc cc' sc' s r h,
    AtomicEscrow.journal_retained expected cc sc s r,
    fun hn => AtomicEscrow.journal_ids_nodup expected cc sc s r hn⟩

/-- **Snapshots round-trip canonically.** Encoding then decoding returns
the snapshot; every accepted wire form is the canonical encoding of the
snapshot it decodes to; encoding is injective; a snapshot from a
mismatched context is rejected; a saved post-run snapshot restores the
exact state and, from an initial state, its real-valued validity. -/
theorem snapshot_roundtrip {n : ℕ} (s : EscrowSnapshot.Snapshot n) :
    EscrowSnapshot.decode n (EscrowSnapshot.encode s) = some s
      ∧ (∀ wire : EscrowSnapshot.Wire, ∀ t : EscrowSnapshot.Snapshot n,
          EscrowSnapshot.decode n wire = some t
          → EscrowSnapshot.encode t = wire)
      ∧ Function.Injective (EscrowSnapshot.encode (n := n))
      ∧ (∀ expected : EscrowSnapshot.Snapshot n,
          EscrowSnapshot.context s ≠ EscrowSnapshot.context expected
          → EscrowSnapshot.loadBound expected (EscrowSnapshot.encode s)
            = none)
      ∧ (∀ cc sc : Fin n → ℕ → ℕ → Bool,
          ∀ events : List (EscrowDispatcher.Event (Fin n)),
          EscrowSnapshot.loadBound s
              (EscrowSnapshot.encode (EscrowSnapshot.afterRun s cc sc events))
            = some (EscrowSnapshot.afterRun s cc sc events))
      ∧ (∀ (delta : ℝ) (hd : 0 < delta)
          (consent settled : Fin n → ℕ → ℕ → Prop)
          (cc sc : Fin n → ℕ → ℕ → Bool),
          (∀ a q r, cc a q r = true → consent a q r)
          → (∀ a q r, sc a q r = true → settled a q r)
          → ∀ events : List (EscrowDispatcher.Event (Fin n)),
            s.state = IntegerEscrow.initial s.initialCash
            → let t := EscrowSnapshot.afterRun s cc sc events
              EscrowSnapshot.loadBound s (EscrowSnapshot.encode t) = some t
                ∧ PrimaryEscrow.Valid
                    (IntegerEscrow.decodeTerms delta hd s.terms)
                    (IntegerEscrow.moneyMap delta s.initialCash)
                    (IntegerEscrow.decode delta t.state)) :=
  ⟨EscrowSnapshot.decode_encode s,
    fun _wire _t h => EscrowSnapshot.accepted_canonical h,
    EscrowSnapshot.encode_injective,
    fun expected h => EscrowSnapshot.mismatched_context_rejected expected s h,
    fun cc sc events => EscrowSnapshot.saved_run_restores s cc sc events,
    fun _delta hd consent settled cc sc hc hs events hi =>
      EscrowSnapshot.restored_initial_valid hd s consent settled cc sc hc hs
        events hi⟩

/-- **Dispatch is sound.** Accepted events are exactly the guarded
steps, and an accepted event is a step of the integer escrow relation;
rejected events leave the state unchanged. Runs preserve reachability,
cash conservation and receipt monotonicity, and integer minor-unit
settlement refines real-valued settlement step by step and over whole
histories, with validity, cash conservation and released accounting
carried across the refinement. -/
theorem dispatch_soundness {A : Type*} [Fintype A] [DecidableEq A]
    (T : IntegerEscrow.Terms A) (consent settled : A → ℕ → ℕ → Prop)
    (cc sc : A → ℕ → ℕ → Bool)
    (hc : ∀ a q r, cc a q r = true → consent a q r)
    (hs : ∀ a q r, sc a q r = true → settled a q r)
    (s : IntegerEscrow.State A) (e : EscrowDispatcher.Event A) :
    ((EscrowDispatcher.dispatch T cc sc s e).accepted = true
        ↔ EscrowDispatcher.Guard T cc sc s e)
      ∧ ((EscrowDispatcher.dispatch T cc sc s e).accepted = true
          → IntegerEscrow.Step T consent settled s
              (EscrowDispatcher.dispatch T cc sc s e).state)
      ∧ ((EscrowDispatcher.dispatch T cc sc s e).accepted = false
          → (EscrowDispatcher.dispatch T cc sc s e).state = s)
      ∧ (∀ cash : A → ℕ, ∀ events : List (EscrowDispatcher.Event A),
          IntegerEscrow.Reachable T consent settled cash s
          → IntegerEscrow.Reachable T consent settled cash
              (EscrowDispatcher.run T cc sc s events))
      ∧ (∀ cash : A → ℕ, ∀ events : List (EscrowDispatcher.Event A),
          let t := EscrowDispatcher.run T cc sc (IntegerEscrow.initial cash)
            events
          (∑ a, t.funds.wallet a) + t.funds.escrow + t.funds.operating
              + t.funds.builderPaid = ∑ a, cash a)
      ∧ (∀ events : List (EscrowDispatcher.Event A),
          s.receipts ⊆ (EscrowDispatcher.run T cc sc s events).receipts)
      ∧ (∀ (delta : ℝ) (hd : 0 < delta) (t : IntegerEscrow.State A),
          IntegerEscrow.Step T consent settled s t
          → PrimaryEscrow.Step (IntegerEscrow.decodeTerms delta hd T)
              consent settled (IntegerEscrow.decode delta s)
              (IntegerEscrow.decode delta t))
      ∧ (∀ (delta : ℝ) (hd : 0 < delta) (cash : A → ℕ)
          (t : IntegerEscrow.State A),
          IntegerEscrow.Reachable T consent settled cash t
          → PrimaryEscrow.Reachable (IntegerEscrow.decodeTerms delta hd T)
              consent settled (IntegerEscrow.moneyMap delta cash)
              (IntegerEscrow.decode delta t))
      ∧ (∀ (delta : ℝ) (hd : 0 < delta) (cash : A → ℕ)
          (t : IntegerEscrow.State A),
          IntegerEscrow.Reachable T consent settled cash t
          → PrimaryEscrow.Valid (IntegerEscrow.decodeTerms delta hd T)
              (IntegerEscrow.moneyMap delta cash)
              (IntegerEscrow.decode delta t))
      ∧ (∀ (delta : ℝ) (_hd : 0 < delta) (cash : A → ℕ)
          (t : IntegerEscrow.State A),
          IntegerEscrow.Reachable T consent settled cash t
          → (∑ a, t.funds.wallet a) + t.funds.escrow + t.funds.operating
              + t.funds.builderPaid = ∑ a, cash a)
      ∧ (∀ (delta : ℝ) (_hd : 0 < delta) (cash : A → ℕ)
          (t : IntegerEscrow.State A),
          IntegerEscrow.Reachable T consent settled cash t
          → t.phase = .released
          → t.funds.builderPaid = T.construction
            ∧ T.reserve ≤ t.funds.operating
            ∧ t.funds.escrow = 0 ∧ IntegerEscrow.totalUnits t = T.cap
            ∧ Finset.univ ⊆ t.releaseEvidence
            ∧ t.releaseTime ≤ T.releaseDeadline) :=
  ⟨EscrowDispatcher.accepted_iff_guard T cc sc s e,
    fun ha =>
      EscrowDispatcher.accepted_sound T consent settled cc sc hc hs s e ha,
    fun hr => EscrowDispatcher.rejected_unchanged T cc sc s e hr,
    fun cash events hr =>
      EscrowDispatcher.run_reachable T consent settled cc sc hc hs cash s
        events hr,
    fun cash events =>
      EscrowDispatcher.run_cash_conservation T consent settled cc sc hc hs
        cash events,
    fun events =>
      EscrowDispatcher.run_receipts_monotone T consent settled cc sc hc hs s
        events,
    fun _delta hd t h =>
      IntegerEscrow.step_refines hd T consent settled s t h,
    fun _delta hd cash t hr =>
      IntegerEscrow.reachable_refines hd T consent settled cash t hr,
    fun _delta hd cash t hr =>
      IntegerEscrow.reachable_valid hd T consent settled cash t hr,
    fun _delta hd cash t hr =>
      IntegerEscrow.total_cash_conservation hd T consent settled cash t hr,
    fun _delta hd cash t hr hp =>
      IntegerEscrow.released_accounting hd T consent settled cash t hr hp⟩

/-- **Replay joins the ledger.** The replayed settled total of a Stage
1217 ledger at its paid set is exactly the ledger settled stock, and at
its recognised set exactly the owed stock. Under well-formedness each
identifier determines its event and is found uniquely; journal entries
are retained and journal identifiers stay duplicate-free through
submissions and whole runs, and stored event rows identify their
events, so replay cannot double-settle an event. The double-counting
failure of Stage 1217 needs a duplicated, non-well-formed history. -/
theorem ledger_replay_join
    (L : ComputeEventRevenueLedger.RevenueLedger P K) (t : ℕ)
    (hwf : EventHistory.WF (L.hist t)) :
    replaySettled ⟨L.contracts, L.hist t⟩ (L.state t).paid
        = ComputeEventRevenueLedger.settledAt L t
      ∧ replaySettled ⟨L.contracts, L.hist t⟩ (L.state t).recog
        = ComputeEventRevenueLedger.owedAt L t
      ∧ (∀ a ∈ L.hist t, ∀ b ∈ L.hist t, a.id = b.id → a = b)
      ∧ (∀ e ∈ L.hist t,
          (L.hist t).find? (fun a => decide (a.id = e.id)) = some e)
      ∧ (∀ {n : ℕ} (expected : EscrowSnapshot.Wire)
          (cc sc : Fin n → ℕ → ℕ → Bool) (s : AtomicEscrow.Store n)
          (r : AtomicEscrow.Request n),
          (∀ e ∈ s.journal,
            e ∈ (AtomicEscrow.submit expected cc sc s r).store.journal)
            ∧ ((s.journal.map fun e => e.request.id).Nodup
                → ((AtomicEscrow.submit expected cc sc s r).store.journal.map
                    fun e => e.request.id).Nodup)
            ∧ (∀ rs : List (AtomicEscrow.Request n),
                (s.journal.map fun e => e.request.id).Nodup
                → ((AtomicEscrow.run expected cc sc s rs).journal.map
                    fun e => e.request.id).Nodup)
            ∧ Function.Injective (AtomicEscrow.eventRow (n := n)))
      ∧ (∀ c : Contract P K, ∀ e : Event K, e.kind = c.trigger
          → EventEconomy.payable [c] [e, e] {e.id} = 2 * c.amount
            ∧ ¬ EventHistory.WF [e, e]) := by
  refine ⟨rfl, rfl,
    fun a ha b hb hab => EventHistory.id_determines hwf ha hb hab,
    fun e he => EventHistory.find_id hwf he, ?_,
    fun c e hkind =>
      ⟨(ComputeEventRevenueLedger.duplicate_event_double_counts c e
          hkind).2.2.1,
        (ComputeEventRevenueLedger.duplicate_event_double_counts c e
          hkind).2.2.2⟩⟩
  intro n expected cc sc s r
  exact ⟨AtomicEscrow.journal_retained expected cc sc s r,
    fun hn => AtomicEscrow.journal_ids_nodup expected cc sc s r hn,
    fun rs hn => AtomicEscrow.run_ids_nodup expected cc sc s rs hn,
    AtomicEscrow.eventRow_injective⟩

/-- **Regressions.** An empty log settles to zero at every recognised
set; one admitted done-event settles to Stage B1 single-job receipts; a
log in which every finished job is paid recovers the Stage B1
`all_settled` form; the empty record replays to the initial state; and
empty submission and dispatch runs are the identity. -/
theorem regressions :
    (∀ (cs : List (Contract P K)) (R : Finset ℕ),
        replaySettled ⟨cs, []⟩ R = 0)
      ∧ (∀ {A : Type*} {auth : Finset A} {k w t : ℕ} {r : A → Bool}
          (b : RecognisedReceipts.DatedBook P)
          (e : Event ComputeEventStateContracts.JobKind),
          e.kind = .done → k ≤ EvidenceAdmission.authYes auth r
          → e.time ≤ t → t ≤ e.time + w → b.hist 0 = [e] → b.hist 1 = [e]
          → (b.state 0).paid = ∅ → (b.state 1).paid = {e.id}
          → RecognisedReceipts.settledOutage b 1
            = RecognisedReceipts.settledOutage b 0
          → EvidenceAdmission.Admits auth k w r t e
            ∧ RecognisedReceipts.receipts b 0 = b.price)
      ∧ (∀ (b : RecognisedReceipts.DatedBook P) (t : ℕ),
          (∀ e ∈ b.hist t, e.kind = .done → e.id ∈ (b.state t).paid)
          → RecognisedReceipts.settledDone b t
            = b.price * (b.hist t).countP fun e => decide (e.kind = .done))
      ∧ (∀ {H J S A : Type*} [Fintype H] [Fintype J] [Fintype S]
          [Nonempty H] {N : J → ℝ} (hN : ∀ j, 0 < N j)
          (G : EvidenceGate.Gate A J)
          (x : ℕ → CanonicalState.Inputs H J S)
          (s0 : CanonicalState.State H J N),
          EvidenceGate.log G x 0 = []
            ∧ EvidenceGate.replay hN s0
                ([] : List (ℕ × CanonicalState.Inputs H J S)) = s0
            ∧ EvidenceGate.gatedRun hN G x s0 0 = s0)
      ∧ (∀ {n : ℕ} (expected : EscrowSnapshot.Wire)
          (cc sc : Fin n → ℕ → ℕ → Bool) (s : AtomicEscrow.Store n),
          AtomicEscrow.run expected cc sc s [] = s)
      ∧ (∀ {A : Type*} [Fintype A] [DecidableEq A]
          (T : IntegerEscrow.Terms A) (cc sc : A → ℕ → ℕ → Bool)
          (s : IntegerEscrow.State A),
          EscrowDispatcher.run T cc sc s [] = s) := by
  refine ⟨?_, ?_,
    fun b t hall => RecognisedReceipts.all_settled b t hall, ?_, ?_, ?_⟩
  · intro cs R
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      show EventEconomy.payable (c :: cs) [] R = 0
      simp only [EventEconomy.payable, RightsObligations.book,
        List.flatMap_cons, EscPrimitives.triggered_nil, List.nil_append]
      exact ih
  · intro A auth k w t r b e hdone hk h1 h2 h0 h1' hp0 hp1 hout
    exact RecognisedReceipts.false_job_funds b e hdone hk h1 h2 h0 h1' hp0
      hp1 hout
  · intro H J S A _ _ _ _ N hN G x s0
    exact ⟨rfl, rfl, rfl⟩
  · intro n expected cc sc s
    rfl
  · intro A _ _ T cc sc s
    rfl

/-- **NEGATIVE: replay is not truth.** A certified quorum is compatible
with a false reported figure; an admitted done-event pays exactly
`price` in receipts, exhibited concretely, with nothing in the log
recording whether the work was done; and replay still reproduces the
resulting state exactly. Consistency certifies the computation, never
the inputs. -/
theorem replay_not_truth :
    (∃ (sig : Unit → Finset Unit) (reported truth : Unit → ℝ),
      EvidenceGate.QuorumOK (fun _ => True) 1 sig ∧ reported () ≠ truth ())
      ∧ (∃ (b : RecognisedReceipts.DatedBook Unit)
          (e : Event ComputeEventStateContracts.JobKind),
          e.kind = .done ∧ 0 < b.price
            ∧ EvidenceAdmission.Admits {()} 1 0 (fun _ => true) e.time e
            ∧ RecognisedReceipts.receipts b 0 = b.price)
      ∧ (∀ {H J S A : Type*} [Fintype H] [Fintype J] [Fintype S]
          [Nonempty H] {N : J → ℝ} (hN : ∀ j, 0 < N j)
          (G : EvidenceGate.Gate A J)
          (x : ℕ → CanonicalState.Inputs H J S)
          (s0 : CanonicalState.State H J N) (t : ℕ),
          EvidenceGate.replay hN s0 (EvidenceGate.log G x t)
            = EvidenceGate.gatedRun hN G x s0 t) := by
  refine ⟨EvidenceGate.certified_not_true, ?_, ?_⟩
  · refine ⟨⟨(), (), 5, 0, fun _ => [⟨0, 0, .done⟩],
        fun t => if t = 0 then ⟨∅, ∅, ∅, ∅⟩ else ⟨{0}, {0}, ∅, {0}⟩⟩,
      ⟨0, 0, .done⟩, rfl, by norm_num, ?_, ?_⟩
    · refine ⟨?_, le_rfl, by simp⟩
      simp [EvidenceAdmission.authYes]
    · have hk : 1 ≤ EvidenceAdmission.authYes ({()} : Finset Unit)
          (fun _ => true) := by
        simp [EvidenceAdmission.authYes]
      have hout : RecognisedReceipts.settledOutage
            ⟨(), (), 5, 0, fun _ => [⟨0, 0, .done⟩],
              fun t => if t = 0 then ⟨∅, ∅, ∅, ∅⟩
                else ⟨{0}, {0}, ∅, {0}⟩⟩ 1
          = RecognisedReceipts.settledOutage
            ⟨(), (), 5, 0, fun _ => [⟨0, 0, .done⟩],
              fun t => if t = 0 then ⟨∅, ∅, ∅, ∅⟩
                else ⟨{0}, {0}, ∅, {0}⟩⟩ 0 := by
        simp [RecognisedReceipts.settledOutage_eq]
      exact (RecognisedReceipts.false_job_funds (auth := ({()} : Finset Unit))
        (k := 1) (w := 0) (t := 0) (r := fun _ => true)
        ⟨(), (), 5, 0, fun _ => [⟨0, 0, .done⟩],
          fun t => if t = 0 then ⟨∅, ∅, ∅, ∅⟩ else ⟨{0}, {0}, ∅, {0}⟩⟩
        ⟨0, 0, .done⟩ rfl hk le_rfl (by simp) rfl rfl rfl rfl hout).2
  · intro H J S A _ _ _ _ N hN G x s0 t
    exact EvidenceGate.replay_log hN G x s0 t

/-- **NEGATIVE: consistency is not liveness.** A gate that never
certifies settles nothing forever: the gated run holds at the initial
state, the record stays empty, and replay returns the initial state at
every date, while the record remains append-only and replay remains
exact. Safety without liveness is a frozen ledger; who controls
certification controls whether settlement happens at all. -/
theorem consistency_not_liveness {H J S A : Type*} [Fintype H] [Fintype J]
    [Fintype S] [Nonempty H] {N : J → ℝ} (hN : ∀ j, 0 < N j)
    (G : EvidenceGate.Gate A J) (x : ℕ → CanonicalState.Inputs H J S)
    (s0 : CanonicalState.State H J N)
    (hnever : ∀ t, ¬ EvidenceGate.Cert G t) :
    (∀ t, EvidenceGate.gatedRun hN G x s0 t = s0)
      ∧ (∀ t, EvidenceGate.log G x t = [])
      ∧ (∀ t, EvidenceGate.replay hN s0 (EvidenceGate.log G x t) = s0)
      ∧ (∀ t, EvidenceGate.replay hN s0 (EvidenceGate.log G x t)
          = EvidenceGate.gatedRun hN G x s0 t)
      ∧ (∀ t k, EvidenceGate.log G x t <+: EvidenceGate.log G x (t + k)) := by
  have hrun : ∀ t, EvidenceGate.gatedRun hN G x s0 t = s0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show (if EvidenceGate.Cert G t
          then CanonicalState.step hN (x t)
            (EvidenceGate.gatedRun hN G x s0 t)
          else EvidenceGate.gatedRun hN G x s0 t) = s0
      rw [ite_eq_right (hnever t), ih]
  have hlog : ∀ t, EvidenceGate.log G x t = [] := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show (if EvidenceGate.Cert G t
          then EvidenceGate.log G x t ++ [(t, x t)]
          else EvidenceGate.log G x t) = []
      rw [ite_eq_right (hnever t), ih]
  exact ⟨hrun, hlog, fun t => by simp [hlog t, EvidenceGate.replay],
    fun t => EvidenceGate.replay_log hN G x s0 t,
    fun t k => EvidenceGate.log_prefix G x t k⟩

end ComputeSettlementReplayConsistency

#print axioms ComputeSettlementReplayConsistency.replaySettled
#print axioms ComputeSettlementReplayConsistency.replay_deterministic
#print axioms ComputeSettlementReplayConsistency.retry_idempotent
#print axioms ComputeSettlementReplayConsistency.snapshot_roundtrip
#print axioms ComputeSettlementReplayConsistency.dispatch_soundness
#print axioms ComputeSettlementReplayConsistency.ledger_replay_join
#print axioms ComputeSettlementReplayConsistency.regressions
#print axioms ComputeSettlementReplayConsistency.replay_not_truth
#print axioms ComputeSettlementReplayConsistency.consistency_not_liveness
