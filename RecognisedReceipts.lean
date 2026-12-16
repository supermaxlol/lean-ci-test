/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeEventStateContracts
import DisputeFinality
import EventEconomy

/-!
# Recognised receipts: dated settlement of the compute book (Stage B1)

Stage 1142 priced recognition for one undated history: the buyer owes `price` per recognised
finished job, the operator owes `penalty` per recognised outage. Nothing turned "owed" into
dated cash. This stage dates the book. A `DatedBook` carries the metering history recorded by
each date and the dispute record (`DisputeFinality.St`: recognised, final, reversed, paid) at
the opening of each date. Receipts at date `t` are the increment in settled amounts during
`t`: settled job payments minus settled outage penalties, cast once from `ℕ` through `ℤ` to
`ℝ` so every later finance stage sees only `ℝ`. Receipts can be negative — penalties settling
faster than job payments — and are not clamped.

* `settledDone_eq`, `settledOutage_eq`: cumulative settled amounts are `price` (resp.
  `penalty`) times the paid done (resp. outage) count, by Stage 1142 `buyer_owes` /
  `operator_owes` with the paid set in place of the recognised set.
* `receipts_telescope`: receipts summed over a horizon are exactly the change in net settled
  amounts. Nothing is created or lost in the dating.
* `settled_le_recognised`: at a reachable dispute record, settled never exceeds recognised,
  for jobs and for outages. The gap is receivables, a derived quantity (`receivables`).
* `unrecognised_unpaid` (NEGATIVE): if nothing is ever recognised, receipts are exactly `0`
  at every date, however much work was recorded. Completed-but-unrecognised work cannot fund
  anything; settlement reads recognition, not metering.
* `recognised_unsettled_not_cash` (NEGATIVE): a date on which settled amounts do not move has
  receipts `0`, however much recognition grew. `owed_increment_eq` makes the overstatement
  exact: booking owed increments as cash overstates receipts by exactly the change in
  receivables.
* `reversal_before_payment`: a reversed event is never paid (Stage 1068 `reversed_unpaid`),
  so a reversed job contributes nothing to settled amounts. Appeals that succeed before
  finality cost the operator the receipt, not a clawback; clawback after payment is not
  claimed.
* `false_job_funds` (NEGATIVE): a job certified by an on-time quorum and then paid
  contributes `price` to receipts whether or not it was done (Stage 1142
  `certified_not_done`). Financeability derived from receipts is about settlement, not truth;
  joining settlement to truth needs the audit deterrence condition of Stage 1143.
* `settled_mono_paid`, `owed_mono_recog`: enlarging the paid (resp. recognised) set never
  lowers settled (resp. owed) amounts. Recognition policy is a financing variable.
* `all_settled`: when every recorded finished job is paid, cumulative settled job receipts
  are `price` times the number of finished jobs (Stage 1142 `all_metered` at the paid set).

**Supplied:** metering histories, admission and dispute outcomes (the path of dispute
records), contract price and penalty, the parties. **Derived:** owed, settled, receivables,
dated receipts.

**Built on.** Stage 1142 (`useContract`, `serviceContract`, `buyer_owes`, `operator_owes`,
`nothing_unrecognised`, `more_recognised_more_owed`, `all_metered`, `certified_not_done`),
Stage 1068 `DisputeFinality` (`St`, `Reach`, `reach_inv`, `reversed_unpaid`), Stage 1100
`EventEconomy` (`payable`, `institutional_consistent`).

**Status: PARTIAL.** Settlement is derived and dated, but metering, admission, dispute
outcomes and buyer solvency are supplied: the buyer is assumed to pay what settles. The
buyer-side budget, price formation and the purchasing power of the settlement unit are later
stages.

**Not claimed.** That histories are complete or truthful, that recognition tracks work done
without the Stage 1143 audit condition, or any number about a real economy.
-/

namespace RecognisedReceipts

open EscPrimitives ComputeEventStateContracts

variable {P A : Type*}

/-- A dated compute book: metering history recorded by each date, and the dispute record at
the opening of each date. Validity — histories accumulating, records evolving by dispute
steps from the empty record — enters as hypotheses (`Reach` at each date), not fields. -/
structure DatedBook (P : Type*) where
  buyer : P
  op : P
  price : ℕ
  penalty : ℕ
  hist : ℕ → List (Event JobKind)
  state : ℕ → DisputeFinality.St

/-- What the buyer owes at the opening of date `t`: recognised finished jobs at `price`. -/
def owedDone (b : DatedBook P) (t : ℕ) : ℕ :=
  RightsObligations.total (triggered (useContract b.buyer b.op b.price)
    (b.hist t) (b.state t).recog)

/-- What the operator owes at the opening of date `t`: recognised outages at `penalty`. -/
def owedOutage (b : DatedBook P) (t : ℕ) : ℕ :=
  RightsObligations.total (triggered (serviceContract b.op b.buyer b.penalty)
    (b.hist t) (b.state t).recog)

/-- Cumulative settled job payments at the opening of date `t`: paid finished jobs. -/
def settledDone (b : DatedBook P) (t : ℕ) : ℕ :=
  RightsObligations.total (triggered (useContract b.buyer b.op b.price)
    (b.hist t) (b.state t).paid)

/-- Cumulative settled outage penalties at the opening of date `t`: paid outages. -/
def settledOutage (b : DatedBook P) (t : ℕ) : ℕ :=
  RightsObligations.total (triggered (serviceContract b.op b.buyer b.penalty)
    (b.hist t) (b.state t).paid)

/-- **Receipts at date `t`**: cash arriving during `t`, the increment in settled job payments
minus the increment in settled outage penalties. The single `ℕ → ℤ → ℝ` cast of the bridge;
receipts may be negative and are not clamped. -/
def receipts (b : DatedBook P) (t : ℕ) : ℝ :=
  (((settledDone b (t + 1) : ℤ) - settledDone b t)
    - ((settledOutage b (t + 1) : ℤ) - settledOutage b t) : ℝ)

/-- **Receivables at date `t`**: recognised-but-unsettled net claims, owed minus settled.
A claim is not cash until paid; this is the exact gap. -/
def receivables (b : DatedBook P) (t : ℕ) : ℝ :=
  (((owedDone b t : ℤ) - settledDone b t)
    - ((owedOutage b t : ℤ) - settledOutage b t) : ℝ)

/-- **Cumulative settled job payments in count form** (Stage 1142 `buyer_owes` at the paid
set). -/
theorem settledDone_eq (b : DatedBook P) (t : ℕ) :
    settledDone b t = b.price * (b.hist t).countP
      fun e => decide (e.id ∈ (b.state t).paid ∧ e.kind = .done) :=
  buyer_owes b.buyer b.op b.price (b.hist t) (b.state t).paid

/-- **Cumulative settled outage penalties in count form** (Stage 1142 `operator_owes` at the
paid set). -/
theorem settledOutage_eq (b : DatedBook P) (t : ℕ) :
    settledOutage b t = b.penalty * (b.hist t).countP
      fun e => decide (e.id ∈ (b.state t).paid ∧ e.kind = .outage) :=
  operator_owes b.op b.buyer b.penalty (b.hist t) (b.state t).paid

/-- **Receipts telescope.** Summed over a horizon, receipts are exactly the change in net
settled amounts. Dating creates and destroys nothing. -/
theorem receipts_telescope (b : DatedBook P) (T : ℕ) :
    ∑ t ∈ Finset.range T, receipts b t
      = (((settledDone b T : ℤ) - settledDone b 0)
          - ((settledOutage b T : ℤ) - settledOutage b 0) : ℝ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [receipts]
    push_cast
    ring

/-- **Settled never exceeds recognised** at a reachable dispute record, for jobs and for
outages: paid ⊆ final ⊆ recognised (Stage 1068 `reach_inv`), and owed amounts are monotone
in the set (Stage 1142 `more_recognised_more_owed`). -/
theorem settled_le_recognised {adm upholds closed : ℕ → Prop} (b : DatedBook P) (t : ℕ)
    (ht : DisputeFinality.Reach adm upholds closed (b.state t)) :
    settledDone b t ≤ owedDone b t ∧ settledOutage b t ≤ owedOutage b t := by
  obtain ⟨hfr, hpf, -, -⟩ := DisputeFinality.reach_inv ht
  exact ⟨more_recognised_more_owed _ _ (hpf.trans hfr),
    more_recognised_more_owed _ _ (hpf.trans hfr)⟩

/-- **NEGATIVE: unrecognised work is unpaid work.** If nothing is ever recognised, receipts
are exactly `0` at every date, however much work the metering history records. Paid is
contained in recognised, so nothing settles; completed-but-unrecognised work cannot fund
anything. -/
theorem unrecognised_unpaid {adm upholds closed : ℕ → Prop} (b : DatedBook P)
    (hreach : ∀ t, DisputeFinality.Reach adm upholds closed (b.state t))
    (hrecog : ∀ t, (b.state t).recog = ∅) (t : ℕ) :
    receipts b t = 0 := by
  have hpaid : ∀ s, (b.state s).paid = ∅ := by
    intro s
    obtain ⟨hfr, hpf, -, -⟩ := DisputeFinality.reach_inv (hreach s)
    rw [hrecog s] at hfr
    exact Finset.eq_empty_of_forall_notMem fun i hi => by
      have := hfr (hpf hi)
      simp at this
  have hdone : ∀ s, settledDone b s = 0 := by
    intro s
    simp [settledDone, hpaid s, nothing_unrecognised, RightsObligations.total]
  have hout : ∀ s, settledOutage b s = 0 := by
    intro s
    simp [settledOutage, hpaid s, nothing_unrecognised, RightsObligations.total]
  simp [receipts, hdone, hout]

/-- **NEGATIVE: recognised but unsettled is not cash.** A date on which settled amounts do
not move has receipts exactly `0`, however much recognition grew during it. -/
theorem recognised_unsettled_not_cash (b : DatedBook P) (t : ℕ)
    (hdone : settledDone b (t + 1) = settledDone b t)
    (hout : settledOutage b (t + 1) = settledOutage b t) :
    receipts b t = 0 := by
  simp [receipts, hdone, hout]

/-- **Booking owed as cash overstates by exactly the receivables change.** The net owed
increment over a date splits into receipts plus the change in receivables; no other term
exists. -/
theorem owed_increment_eq (b : DatedBook P) (t : ℕ) :
    (((owedDone b (t + 1) : ℤ) - owedDone b t)
        - ((owedOutage b (t + 1) : ℤ) - owedOutage b t) : ℝ)
      = receipts b t + (receivables b (t + 1) - receivables b t) := by
  simp only [receipts, receivables]
  push_cast
  ring

/-- **Reversal before payment costs the receipt.** A reversed event is never paid (Stage 1068
`reversed_unpaid`), so a book whose only recorded job was reversed has settled job payments
of exactly `0`. -/
theorem reversal_before_payment {adm upholds closed : ℕ → Prop} (b : DatedBook P) (t : ℕ)
    (ht : DisputeFinality.Reach adm upholds closed (b.state t))
    (e : Event JobKind) (_hkind : e.kind = .done) (hhist : b.hist t = [e])
    (hrev : e.id ∈ (b.state t).rev) :
    settledDone b t = 0 := by
  have hpaid : e.id ∉ (b.state t).paid := DisputeFinality.reversed_unpaid ht hrev
  rw [settledDone_eq, hhist]
  simp [hpaid]

/-- **NEGATIVE: a certified false job funds the project.** An on-time authorised quorum gets
the job recognised whether or not it was done (Stage 1142 `certified_not_done`); once paid,
it contributes exactly `price` to that date's receipts, identically to a real job.
Financeability derived from receipts is about settlement, not truth. -/
theorem false_job_funds {auth : Finset A} {k w t : ℕ} {r : A → Bool}
    (b : DatedBook P) (e : Event JobKind) (hdone : e.kind = .done)
    (hk : k ≤ EvidenceAdmission.authYes auth r)
    (h1 : e.time ≤ t) (h2 : t ≤ e.time + w)
    (_hhist0 : b.hist 0 = [e]) (hhist1 : b.hist 1 = [e])
    (hpaid0 : (b.state 0).paid = ∅) (hpaid1 : (b.state 1).paid = {e.id})
    (hout : settledOutage b 1 = settledOutage b 0) :
    EvidenceAdmission.Admits auth k w r t e ∧ receipts b 0 = b.price := by
  obtain ⟨hadm, -⟩ := certified_not_done b.buyer b.op b.price e hdone hk h1 h2
  refine ⟨hadm, ?_⟩
  have h0 : settledDone b 0 = 0 := by
    simp [settledDone, hpaid0, nothing_unrecognised, RightsObligations.total]
  have h1' : settledDone b 1 = b.price := by
    rw [settledDone_eq, hhist1, hpaid1]
    simp [hdone]
  simp [receipts, h0, h1', hout]

/-- **More settlement never lowers settled amounts** (Stage 1142
`more_recognised_more_owed` at the paid set). -/
theorem settled_mono_paid (b : DatedBook P) (h : List (Event JobKind))
    {R R' : Finset ℕ} (hR : R ⊆ R') :
    RightsObligations.total (triggered (useContract b.buyer b.op b.price) h R)
      ≤ RightsObligations.total (triggered (useContract b.buyer b.op b.price) h R') :=
  more_recognised_more_owed _ _ hR

/-- **More recognition never lowers owed amounts** (Stage 1142
`more_recognised_more_owed`). Recognition policy is a financing variable: stricter admission
trades fraud resistance against fundable cash flow. -/
theorem owed_mono_recog (b : DatedBook P) (h : List (Event JobKind))
    {R R' : Finset ℕ} (hR : R ⊆ R') :
    RightsObligations.total (triggered (serviceContract b.op b.buyer b.penalty) h R)
      ≤ RightsObligations.total (triggered (serviceContract b.op b.buyer b.penalty) h R') :=
  more_recognised_more_owed _ _ hR

/-- **When every recorded finished job is paid, the operator has received `price` for every
finished job** (Stage 1142 `all_metered` at the paid set): the full-recognition,
full-settlement boundary of the dated book. -/
theorem all_settled (b : DatedBook P) (t : ℕ)
    (hall : ∀ e ∈ b.hist t, e.kind = .done → e.id ∈ (b.state t).paid) :
    settledDone b t
      = b.price * (b.hist t).countP fun e => decide (e.kind = .done) :=
  all_metered b.buyer b.op b.price (b.hist t) (b.state t).paid hall

end RecognisedReceipts

#print axioms RecognisedReceipts.settledDone_eq
#print axioms RecognisedReceipts.settledOutage_eq
#print axioms RecognisedReceipts.receipts_telescope
#print axioms RecognisedReceipts.settled_le_recognised
#print axioms RecognisedReceipts.unrecognised_unpaid
#print axioms RecognisedReceipts.recognised_unsettled_not_cash
#print axioms RecognisedReceipts.owed_increment_eq
#print axioms RecognisedReceipts.reversal_before_payment
#print axioms RecognisedReceipts.false_job_funds
#print axioms RecognisedReceipts.settled_mono_paid
#print axioms RecognisedReceipts.owed_mono_recog
#print axioms RecognisedReceipts.all_settled
