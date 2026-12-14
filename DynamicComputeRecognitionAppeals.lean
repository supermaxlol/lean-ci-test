/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DisputeFinality
import DynamicSettlement
import EventsToStates
import AppealsCorrection
import AdversarialComputeEvidence
import DisputeAudit
import RecognisedReceipts
import EscFinancedProject
import ComputeEventRevenueLedger

/-!
# Dynamic compute recognition appeals (Stage 1219)

Recognition over time. A disputed event enters appeal rounds; each round
multiplies the residual error mass by a survival factor, delays settlement,
and moves the funding buffer; finality — paid is final, reversal only before
payment — bounds what appeals can correct. Stages B1/B2 took the recognition
lag as supplied; this stage prices the delay that due process itself creates.

The wave's accounting rule applies throughout: recognised, settled and cash
are three different stocks. Appeals act on the recognised stock, settlement
moves cash, and once cash has moved an appeal has nothing left to correct:
the recognised-but-unpaid receivables of Stage 1217 are the maximal
correctable amount, and correctness arriving after finality has zero cash
value. Recognition is not truth at any round count: the residual error
channel is stated at every optimum, and at survival factor one appeals
correct nothing however many rounds the supplied rule allows.

**Results.**

* `appeal_error_decay`: residual error after `r` rounds is `e₁ * e₂ ^ r`
  (`AppealsCorrection.rounds_error`), weakly falling in `r`, vanishing as
  rounds grow when `e₂ < 1` (`AppealsCorrection.rounds_vanish`), and
  constant at `e₁` for every round count when `e₂ = 1`.
* `appeal_delay_buffer`: delaying a settled receipt by one date weakly
  raises the required buffer, strictly by exactly the delayed amount at a
  binding deficit date (Stage B2 `recognition_lag_costs_buffer`,
  `recognition_lag_strict`); against Stage B2 `financeable_from_activity`
  this gives a maximal tolerable delay cost for given subscriptions, with
  both signs derived.
* `finality_bounds_correction`: at a reachable dispute record every paid
  event is admitted, final and never reversed
  (`DisputeFinality.paid_final`); a reversal step requires the event not
  yet final (`DisputeFinality.reverse_needs_open`); and on the Stage 1217
  ledger settled never exceeds final, final never exceeds recognised, and
  receivables are exactly the recognised-unsettled gap
  (`settled_le_owed_ledger`) — the maximal stock appeals can still move.
* `appeal_path_consistency`: along any dispute run the settled total is
  monotone, the final set grows, and reversed events are never paid
  (`DynamicSettlement.settlement_path`); the dispute fund is conserved
  (`DisputeAudit.conservation`), a disputed claim that was paid was upheld
  (`DisputeAudit.paid_disputed_upheld`), and no payment step applies while
  a claim is disputed (`DisputeAudit.no_pay_while_disputed`).
* `optimal_appeal_length`: with a supplied error-loss value and a delay
  cost growing without bound, total cost (residual error loss plus delay
  buffer cost) attains a minimum at a finite round count; zero delay cost
  makes more rounds weakly better, and zero error value with monotone
  delay cost makes zero rounds optimal. No uniqueness is claimed.
* `regressions`: zero rounds recover the initial error and Stage B1
  receipts telescope unchanged (`receipts_telescope`); the priced error
  form is Stage 1143 `appeals_clear_errors`; under an honest quorum every
  recognised and every paid event happened
  (`EventsToStates.recognised_happened`), so appeals are vacuous on that
  stock.
* `appeals_delay_funding` (NEGATIVE): exhibited parameters where a project
  financeable with immediate settlement is not financeable under the
  appeal delay at the same subscriptions. Due process has a funding
  price, and pretending otherwise overstates financeability exactly as
  counting receivables as cash does.
* `late_truth_unpaid` (NEGATIVE): a certified false job paid before the
  appeal concludes stays paid and contributes exactly `price` to receipts
  (Stage B1 `false_job_funds`), and at any reachable record it is not in
  the reversed set. Appeal windows that close after payment protect
  nothing.

**Supplied:** the appeal rule (rounds allowed, who may appeal), the error
factors `e₁` and `e₂`, the per-round delay cost, the error-loss value, and
the dispute predicates `adm`, `upholds`, `closed`. **Derived:** the error
decay, the delay-buffer bound and maximal tolerable delay, the
correctable-stock bound, and existence of a finite optimal round count.

**Built on.** `AppealsCorrection` (`appeal_helps`, `rounds_error`,
`rounds_vanish`), Stage 1143 `AdversarialComputeEvidence`
(`appeals_clear_errors`), Stage 1068 `DisputeFinality` (`St`, `Step`,
`Reach`, `Run`, `paid_final`, `reversed_unpaid`, `reverse_needs_open`,
`reach_inv`), `DynamicSettlement` (`reach_run`, `settlement_path`),
`EventsToStates` (`state_valid`, `recognised_happened`), `DisputeAudit`
(`conservation`, `paid_disputed_upheld`, `no_pay_while_disputed`), Stage B1
`RecognisedReceipts` (`DatedBook`, `receipts`, `receipts_telescope`,
`reversal_before_payment`, `false_job_funds`), Stage B2
`EscFinancedProject` (`escBudget`, `financeable_from_activity`,
`recognition_lag_costs_buffer`, `recognition_lag_strict`), Stage 1217
`ComputeEventRevenueLedger` (`RevenueLedger`, `owedAt`, `settledAt`,
`ledgerReceivables`, `settled_le_owed_ledger`).

**Status: PARTIAL.** The error technology and the appeal rule are supplied;
strategic appeal filing (who appeals, and whether delay is used as a
weapon) and rule governance are Wave 9. The residual false-recognition
channel remains open at every finite round count with `e₂ > 0`, and buyer
solvency is still supplied.

**Not claimed.** That appeals reach truth, that the optimal round count is
unique or implementable, or any number about a real economy.
-/

namespace DynamicComputeRecognitionAppeals

open scoped BigOperators

/-- The supplied appeal technology: initial error mass, per-round survival
factor, rounds allowed by the supplied rule, and the buffer cost of
settlement delayed by a given number of rounds. -/
structure AppealProcess where
  e₁ : ℝ
  e₂ : ℝ
  rounds : ℕ
  delayCost : ℕ → ℝ

/-- Residual error mass after `r` appeal rounds. -/
def residualError (p : AppealProcess) (r : ℕ) : ℝ := p.e₁ * p.e₂ ^ r

/-- Total cost of `r` rounds at error-loss value `v`: residual error loss
plus the delay buffer cost. Both terms are booked; neither is waived. -/
def totalAppealCost (p : AppealProcess) (v : ℝ) (r : ℕ) : ℝ :=
  v * residualError p r + p.delayCost r

/-- **Appeal rounds decay error geometrically, and only geometrically.**
The residual after `r` rounds is the `r`-fold iterate of one round's
multiplication (`AppealsCorrection.rounds_error`), weakly falling in `r`
when the survival factor is at most one, vanishing as rounds grow when it
is below one (`AppealsCorrection.rounds_vanish`), and exactly the initial
error at every round count when it equals one: a rule whose rounds never
correct is not improved by allowing more of them. -/
theorem appeal_error_decay (p : AppealProcess) (h1 : 0 ≤ p.e₁)
    (h0 : 0 ≤ p.e₂) (h2 : p.e₂ ≤ 1) :
    (∀ r : ℕ, residualError p r = (fun x => x * p.e₂)^[r] p.e₁)
      ∧ Antitone (residualError p)
      ∧ (p.e₂ < 1 → Filter.Tendsto (residualError p) Filter.atTop (nhds 0))
      ∧ (p.e₂ = 1 → ∀ r : ℕ, residualError p r = p.e₁) := by
  refine ⟨fun r => (AppealsCorrection.rounds_error p.e₁ p.e₂ r).symm, ?_, ?_, ?_⟩
  · intro r s hrs
    obtain ⟨d, rfl⟩ := Nat.le.dest hrs
    have hle : p.e₂ ^ (r + d) ≤ p.e₂ ^ r := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg h0 r) (pow_le_one₀ h0 h2)
    exact mul_le_mul_of_nonneg_left hle h1
  · intro hlt
    exact AppealsCorrection.rounds_vanish p.e₁ h0 hlt
  · intro hone r
    simp [residualError, hone]

/-- **Appeal delay is priced into the funding buffer.** Delaying a settled
receipt of `d ≥ 0` by one date weakly raises the required buffer, and at a
binding deficit date raises it by exactly `d` (Stage B2
`recognition_lag_costs_buffer`, `recognition_lag_strict`). Against Stage B2
`financeable_from_activity`, subscriptions `S` therefore tolerate a delay
cost of at most `S - (K + R + buffer)`: at or below that bound the project
stays financeable, above it no appeal length with that delay cost is
financeable at the same subscriptions. The bound is derived and signed,
not assumed. -/
theorem appeal_delay_buffer {P : Type*}
    (b : RecognisedReceipts.DatedBook P) (lines : ComputeFirmBudgetPath.Budget)
    (S K R : ℝ) (T : ℕ) (hcash : lines.cash0 = S - (K + R))
    (hfin : ∀ t, lines.financeIn t = 0) :
    (∀ (x y d : ℝ) (xs : List ℝ), 0 ≤ d →
        FormationLedgerCore.bufferNeeded (x :: y :: xs)
          ≤ FormationLedgerCore.bufferNeeded ((x - d) :: (y + d) :: xs))
      ∧ (∀ (x y d : ℝ) (xs : List ℝ), 0 < d → x < 0 →
          FormationLedgerCore.bufferNeeded (y :: xs) = 0 →
          FormationLedgerCore.bufferNeeded ((x - d) :: (y + d) :: xs)
            = FormationLedgerCore.bufferNeeded (x :: y :: xs) + d)
      ∧ ((EscFinancedProject.escBudget b lines).Solvent T
          ↔ K + R + FormationLedgerCore.bufferNeeded
              ((List.range T).map (EscFinancedProject.escBudget b lines).net) ≤ S)
      ∧ (∀ Δ : ℝ, Δ ≤ S - (K + R + FormationLedgerCore.bufferNeeded
              ((List.range T).map (EscFinancedProject.escBudget b lines).net)) →
            K + R + (FormationLedgerCore.bufferNeeded
              ((List.range T).map (EscFinancedProject.escBudget b lines).net) + Δ) ≤ S)
      ∧ (∀ Δ : ℝ, S - (K + R + FormationLedgerCore.bufferNeeded
              ((List.range T).map (EscFinancedProject.escBudget b lines).net)) < Δ →
            ¬ K + R + (FormationLedgerCore.bufferNeeded
              ((List.range T).map (EscFinancedProject.escBudget b lines).net) + Δ) ≤ S) := by
  refine ⟨fun x y d xs hd =>
      EscFinancedProject.recognition_lag_costs_buffer hd xs,
    fun x y d xs hd hx hxs =>
      EscFinancedProject.recognition_lag_strict hd hx xs hxs,
    EscFinancedProject.financeable_from_activity (b := b) (lines := lines)
      S K R T hcash hfin, fun Δ hΔ => by linarith, fun Δ hΔ hle => by linarith⟩

/-- **Finality bounds what appeals can correct.** At a reachable dispute
record, every paid event is admitted, final and never reversed
(`DisputeFinality.paid_final`), and a reversal step requires the event not
yet final (`DisputeFinality.reverse_needs_open`; compare Stage B1
`reversal_before_payment`). On the Stage 1217 ledger the settled stock
never exceeds the final stock, the final stock never exceeds the
recognised stock, and receivables are exactly the recognised-unsettled
gap (`settled_le_owed_ledger`): that gap, and nothing already settled, is
the maximal amount an appeal can still move. -/
theorem finality_bounds_correction {adm upholds closed : ℕ → Prop}
    {P K : Type*} [DecidableEq K]
    (L : ComputeEventRevenueLedger.RevenueLedger P K) (t : ℕ)
    (ht : DisputeFinality.Reach adm upholds closed (L.state t)) :
    (∀ i ∈ (L.state t).paid, adm i ∧ i ∈ (L.state t).fin ∧ i ∉ (L.state t).rev)
      ∧ (∀ (s t' : DisputeFinality.St) (i : ℕ),
          DisputeFinality.Step adm upholds closed s t' →
          i ∈ t'.rev → i ∉ s.rev → i ∉ s.fin)
      ∧ ComputeEventRevenueLedger.settledAt L t
          ≤ EventEconomy.payable L.contracts (L.hist t) (L.state t).fin
      ∧ EventEconomy.payable L.contracts (L.hist t) (L.state t).fin
          ≤ ComputeEventRevenueLedger.owedAt L t
      ∧ ComputeEventRevenueLedger.ledgerReceivables L t
          = ((ComputeEventRevenueLedger.owedAt L t
              - ComputeEventRevenueLedger.settledAt L t : ℕ) : ℝ)
      ∧ 0 ≤ ComputeEventRevenueLedger.ledgerReceivables L t := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    ComputeEventRevenueLedger.settled_le_owed_ledger L t ht
  exact ⟨fun i hi => DisputeFinality.paid_final ht hi,
    fun s t' i h hrev hnew => DisputeFinality.reverse_needs_open h hrev hnew,
    h1, h2, h3, h4⟩

/-- **Appeal paths are consistent, and the dispute fund is conserved.**
Along any run of dispute states from a reachable record, the settled total
is monotone, the final set grows, and reversed events are never paid
(`DynamicSettlement.settlement_path`). In the claim-level dispute machine,
funds plus payouts equal the initial funds (`DisputeAudit.conservation`),
a disputed claim that was paid was upheld
(`DisputeAudit.paid_disputed_upheld`), and no payment step applies to a
claim while it is disputed (`DisputeAudit.no_pay_while_disputed`). Due
process delays payment; it does not create or destroy the fund. -/
theorem appeal_path_consistency {adm upholds closed : ℕ → Prop}
    {P K : Type*} [DecidableEq K] {s t : DisputeFinality.St}
    (hs : DisputeFinality.Reach adm upholds closed s)
    (h : DisputeFinality.Run adm upholds closed s t)
    (cs : List (EscPrimitives.Contract P K))
    (hh : List (EscPrimitives.Event K))
    {n : ℕ} {attests auditUpholds : Fin n → Prop} (f0 : ℕ) (amt : Fin n → ℕ)
    {sa : DisputeAudit.State n}
    (hr : DisputeAudit.Reachable attests auditUpholds
      (DisputeAudit.initial f0 amt) sa) :
    (EventEconomy.payable cs hh s.paid ≤ EventEconomy.payable cs hh t.paid
        ∧ s.fin ⊆ t.fin ∧ ∀ i ∈ t.rev, i ∉ t.paid)
      ∧ sa.funds + ∑ i, DisputeAudit.paidAmt sa i = f0
      ∧ (∀ i : Fin n, (sa.claims i).st = DisputeAudit.Status.paid →
          (sa.claims i).wasDisputed = true → auditUpholds i)
      ∧ (∀ (s' : DisputeAudit.State n) (i : Fin n),
          (s'.claims i).st = DisputeAudit.Status.disputed →
          ¬ ((s'.claims i).st = DisputeAudit.Status.approved
            ∨ (s'.claims i).st = DisputeAudit.Status.upheld)) :=
  ⟨DynamicSettlement.settlement_path (P := P) (K := K) hs h cs hh,
    DisputeAudit.conservation f0 amt hr,
    fun i hp hw => DisputeAudit.paid_disputed_upheld f0 amt hr i hp hw,
    fun s' i hd => DisputeAudit.no_pay_while_disputed s' i hd⟩

/-- **A finite optimal appeal length exists when delay is priced.** With a
non-negative error-loss value, a survival factor below one, and a delay
cost growing without bound, total cost attains a minimum at some finite
round count. The corners are exact: at zero delay cost more rounds are
weakly better, and at zero error value with monotone delay cost zero
rounds are optimal. No uniqueness is claimed, and the residual error at
the optimum is not claimed to be zero. -/
theorem optimal_appeal_length (p : AppealProcess) (v : ℝ) (hv : 0 ≤ v)
    (h1 : 0 ≤ p.e₁) (h0 : 0 ≤ p.e₂) (h2 : p.e₂ < 1)
    (hdelay : Filter.Tendsto p.delayCost Filter.atTop Filter.atTop) :
    (∃ r : ℕ, ∀ s : ℕ, totalAppealCost p v r ≤ totalAppealCost p v s)
      ∧ (p.delayCost = (fun _ : ℕ => (0 : ℝ)) → ∀ r s : ℕ, r ≤ s →
          totalAppealCost p v s ≤ totalAppealCost p v r)
      ∧ (v = 0 → Monotone p.delayCost → ∀ s : ℕ,
          totalAppealCost p v 0 ≤ totalAppealCost p v s) := by
  have herr : ∀ r : ℕ, 0 ≤ v * residualError p r := fun r =>
    mul_nonneg hv (mul_nonneg h1 (pow_nonneg h0 r))
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hdelay.eventually_ge_atTop (totalAppealCost p v 0))
    obtain ⟨r, hrN, hrmin⟩ := Finset.exists_min_image (Finset.range (N + 1))
      (totalAppealCost p v) ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
    refine ⟨r, fun s => ?_⟩
    by_cases hs : s < N + 1
    · exact hrmin s (Finset.mem_range.2 hs)
    · have hsN : N ≤ s := Nat.le_of_not_lt (fun hlt => hs (Nat.lt_succ_of_lt hlt))
      have hr0 : totalAppealCost p v r ≤ totalAppealCost p v 0 :=
        hrmin 0 (Finset.mem_range.2 (Nat.succ_pos N))
      have hge : totalAppealCost p v 0 ≤ p.delayCost s := hN s hsN
      simp only [totalAppealCost] at hr0 hge ⊢
      linarith [herr s, herr r]
  · intro hzero r s hrs
    obtain ⟨d, rfl⟩ := Nat.le.dest hrs
    have hle : p.e₂ ^ (r + d) ≤ p.e₂ ^ r := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg h0 r) (pow_le_one₀ h0 h2.le)
    have hcost : v * residualError p (r + d) ≤ v * residualError p r :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle h1) hv
    simp only [totalAppealCost, hzero]
    simpa using hcost
  · intro hv0 hmono s
    simp only [totalAppealCost, hv0, zero_mul, zero_add]
    exact hmono (Nat.zero_le s)

/-- **Regressions.** Zero rounds recover the initial error, and Stage B1
receipts telescope over any horizon exactly as supplied-lag settlement
requires (`receipts_telescope`): appeals change when cash arrives, not
the accounting. The priced error form is Stage 1143
`appeals_clear_errors`. And under an honest quorum every recognised and
every paid event happened (`EventsToStates.recognised_happened`), so on
that stock there is nothing for an appeal to correct. -/
theorem regressions (p : AppealProcess) (h0 : 0 ≤ p.e₂) :
    residualError p 0 = p.e₁
      ∧ (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P) (T : ℕ),
          ∑ t ∈ Finset.range T, RecognisedReceipts.receipts b t
            = (((RecognisedReceipts.settledDone b T : ℤ)
                - RecognisedReceipts.settledDone b 0)
              - ((RecognisedReceipts.settledOutage b T : ℤ)
                - RecognisedReceipts.settledOutage b 0) : ℝ))
      ∧ (∀ price m : ℝ,
          (∀ k : ℕ, price * m * (fun x => x * p.e₂)^[k] p.e₁
              = price * m * residualError p k)
            ∧ (p.e₂ < 1 → Filter.Tendsto
                (fun k : ℕ => price * m * residualError p k)
                Filter.atTop (nhds 0)))
      ∧ (∀ {A K : Type*} {h : List (EscPrimitives.Event K)}
            {auth : Finset A} {k w : ℕ} {r : ℕ → A → Bool} {tf : ℕ → ℕ}
            {upholds closed : ℕ → Prop} {s : DisputeFinality.St},
          DisputeFinality.Reach (EscTransition.admRule h auth k w r tf)
              upholds closed s →
          ∀ (happened : ℕ → Prop) [DecidablePred happened]
            (honest : A → Prop) [DecidablePred honest],
            (∀ i, ∀ a ∈ auth, honest a → r i a = decide (happened i)) →
            (auth.filter fun a => ¬ honest a).card < k →
            (∀ i ∈ s.recog, happened i) ∧ ∀ i ∈ s.paid, happened i) := by
  refine ⟨by simp [residualError],
    fun b T => RecognisedReceipts.receipts_telescope b T, fun price m => ?_,
    ?_⟩
  · constructor
    · intro k
      rw [AppealsCorrection.rounds_error]
      rfl
    · intro hlt
      obtain ⟨-, hlim⟩ := AdversarialComputeEvidence.appeals_clear_errors
        (e₂ := p.e₂) price m p.e₁ h0 hlt
      simpa only [residualError] using hlim
  · intro A K h auth k w r tf upholds closed s hs happened _ honest _
      htruth hfew
    exact EventsToStates.recognised_happened hs happened honest htruth hfew

/-- **NEGATIVE: appeals delay funding.** Exhibited parameters: a net path
losing `1` at the first date and gaining `2` at the second needs a buffer
of exactly `1`, so subscriptions of `1` finance it with immediate
settlement. Delaying the second date's receipt by `1` — the appeal round —
raises the required buffer to exactly `2` (Stage B2
`recognition_lag_strict`), and the same subscriptions no longer finance
the project. Due process has a funding price; a financeability claim that
ignores appeal delay overstates what subscriptions can fund, exactly as
counting receivables as cash does. -/
theorem appeals_delay_funding :
    FormationLedgerCore.bufferNeeded ([-1, 2] : List ℝ) = 1
      ∧ FormationLedgerCore.bufferNeeded ([-2, 3] : List ℝ) = 2
      ∧ 0 + 0 + FormationLedgerCore.bufferNeeded ([-1, 2] : List ℝ) ≤ 1
      ∧ ¬ 0 + 0 + FormationLedgerCore.bufferNeeded ([-2, 3] : List ℝ) ≤ 1 := by
  have htail : FormationLedgerCore.bufferNeeded ([2] : List ℝ) = 0 := by
    show max 0 (FormationLedgerCore.bufferNeeded ([] : List ℝ) - 2) = 0
    norm_num [FormationLedgerCore.bufferNeeded]
  have himm : FormationLedgerCore.bufferNeeded ([-1, 2] : List ℝ) = 1 := by
    show max 0 (FormationLedgerCore.bufferNeeded ([2] : List ℝ) - (-1)) = 1
    rw [htail]
    norm_num
  have hdel : FormationLedgerCore.bufferNeeded ([-2, 3] : List ℝ) = 2 := by
    have h := EscFinancedProject.recognition_lag_strict (x := (-1 : ℝ))
      (y := (2 : ℝ)) (d := (1 : ℝ)) one_pos (by norm_num) [] htail
    rw [himm] at h
    norm_num at h
    exact h
  exact ⟨himm, hdel, by rw [himm]; norm_num, by rw [hdel]; norm_num⟩

/-- **NEGATIVE: late truth is unpaid.** A certified false job — recognised
by an on-time authorised quorum whether or not it was done — paid before
the appeal concludes contributes exactly `price` to receipts, identically
to a real job (Stage B1 `false_job_funds`), and at any reachable dispute
record it is not in the reversed set (`DisputeFinality.paid_final`):
correctness arriving after finality has zero cash value. Appeal windows
that close after payment protect nothing; the protection, if any, is in
delaying payment, and that delay is priced by `appeal_delay_buffer`. -/
theorem late_truth_unpaid {P A : Type*} {auth : Finset A} {k w t : ℕ}
    {r : A → Bool} (b : RecognisedReceipts.DatedBook P)
    (e : EscPrimitives.Event ComputeEventStateContracts.JobKind)
    (hdone : e.kind = .done)
    (hk : k ≤ EvidenceAdmission.authYes auth r)
    (h1 : e.time ≤ t) (h2 : t ≤ e.time + w)
    (hhist0 : b.hist 0 = [e]) (hhist1 : b.hist 1 = [e])
    (hpaid0 : (b.state 0).paid = ∅) (hpaid1 : (b.state 1).paid = {e.id})
    (hout : RecognisedReceipts.settledOutage b 1
      = RecognisedReceipts.settledOutage b 0) :
    EvidenceAdmission.Admits auth k w r t e
      ∧ RecognisedReceipts.receipts b 0 = b.price
      ∧ ∀ adm upholds closed : ℕ → Prop,
          DisputeFinality.Reach adm upholds closed (b.state 1) →
          e.id ∉ (b.state 1).rev := by
  obtain ⟨hadm, hrec⟩ := RecognisedReceipts.false_job_funds (auth := auth)
    (k := k) (w := w) (t := t) (r := r) b e hdone hk h1 h2 hhist0 hhist1
    hpaid0 hpaid1 hout
  refine ⟨hadm, hrec, fun adm upholds closed hreach => ?_⟩
  have hpaid : e.id ∈ (b.state 1).paid := by
    rw [hpaid1]
    exact Finset.mem_singleton_self e.id
  exact (DisputeFinality.paid_final hreach hpaid).2.2

end DynamicComputeRecognitionAppeals

#print axioms DynamicComputeRecognitionAppeals.AppealProcess
#print axioms DynamicComputeRecognitionAppeals.residualError
#print axioms DynamicComputeRecognitionAppeals.totalAppealCost
#print axioms DynamicComputeRecognitionAppeals.appeal_error_decay
#print axioms DynamicComputeRecognitionAppeals.appeal_delay_buffer
#print axioms DynamicComputeRecognitionAppeals.finality_bounds_correction
#print axioms DynamicComputeRecognitionAppeals.appeal_path_consistency
#print axioms DynamicComputeRecognitionAppeals.optimal_appeal_length
#print axioms DynamicComputeRecognitionAppeals.regressions
#print axioms DynamicComputeRecognitionAppeals.appeals_delay_funding
#print axioms DynamicComputeRecognitionAppeals.late_truth_unpaid
