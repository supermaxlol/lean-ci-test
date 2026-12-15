/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EscFinancedProject
import RecognisedReceipts
import ComputeEventRevenueLedger
import DynamicComputeRecognitionAppeals
import EndogenousComputeEvidenceQuality
import ComputeCommonModeAttestationEquilibrium
import ComputeAuditBudgetEquilibrium
import ComputeProjectFinanceability
import FinanceabilityFrontier
import FormationLedgerCore
import EndogenousComputeSubscriptions
import ComputeInvestmentFundingClearing
import ContingentComputePaymentRights
import EscReplacementAndDistribution
import ComputeEquityIssueClearing
import ComputeFirmBudgetPath
import ComputeSecondaryOwnershipMarket
import FirmComputeInvestmentFunding
import VoluntaryPrimaryMarket
import PrimaryCRRAFormation
import ComputeClaims
import DisputeFinality
import NoArbitrageIssue

/-!
# Compute claims financeability bridge (Stage 1225)

Stages 1217–1224 built and priced the conversion layer: a dated revenue
ledger over many contracts (1217), evidence quality chosen at a cost
(1218), appeals with delay priced into funding (1219), an audit budget
that must itself be financed (1220), attestation under common-mode
correlation (1221), contingent payment rights (1222), escrow, reserve
and waterfall joined without double counting (1223), and replayable
settlement separated from truth (1224). This stage is the bridge Stage
B2 built for one project, generalised and haircut: recognised claims —
the Stage 1217 ledger stock and Stage 1222 rights — support
financeability only through settled receipts, and the buffer that
settled-receipt timing forces subscriptions to carry increases in each
recognition friction separately. Booking recognised receipts at par
overstates cash by exactly the receivables change: the stored-loss
mechanism in miniature, recognised before distribution or not at all.

Recognised, settled and cash remain three different stocks throughout.
The receivables gap is carried in the structure below precisely so that
it can be proved irrelevant to financeability except through the dated
settled net flows: no term in the financeability test reads it.

**Results.**

* `claims_financeable_iff`: financeability holds exactly when
  construction, reserve and the haircut on settled net flows fit inside
  subscriptions (Stage 1140 `financeable_iff` at the bridge); the Stage
  1217 ledger telescope (settled stock change, owed increment split into
  receipts plus receivables change); Stage B2
  `financeable_from_activity` for one book; the all-states form
  (`FormationLedgerCore.all_states_funding_iff`): financeable in every
  recognition state exactly when the buffer covers the worst state; and
  the safe reserve window (`FinanceabilityFrontier.safe_reserve_window`).
* `par_accounting_overstates`: booking owed increments instead of
  settled receipts overstates terminal cash by exactly the receivables
  change, and owed-basis cash below that gap means settled insolvency
  (Stage B2 `receivables_overstate`, Stage B1 `owed_increment_eq`);
  exhibited parameters are financeable at par and insolvent in settled
  cash, with the shortfall signed; distributions are bounded by free
  cash after the buffer (Stage B3 `distributions_only_free`), so the
  gap is recognised before distribution or not at all.
* `haircut_components`: the buffer weakly increases in each recognition
  friction separately — admission lag (Stage B2
  `recognition_lag_costs_buffer`, strict form via Stage 1219
  `appeal_delay_buffer` with the maximal tolerable delay cost derived),
  appeal delay, false-reject exposure (Stage 1218
  `quality_buffer_tradeoff`: antitone buffer, lag, first-date loss,
  exhibited strict increase), and the attestation floor (Stage 1221
  `more_attesters_not_more_safety` floor at every count, Stage B2
  `bufferNeeded_ge_of_losses` linear buffer bound). Components are not
  assumed additive, and non-additivity is exhibited: the joint increase
  can be strictly less than the sum of the separate increases.
* `audit_budget_in_frontier`: the financeability frontier is exact and
  its reserve form separates physical cost from buffer
  (`FinanceabilityFrontier.exact_frontier`, `reserve_frontier`,
  `above_frontier_no_formation`); financing institutional spend from
  subscriptions shifts the required total by exactly the spend, in the
  frontier inequality and in the bridge test alike; the Stage 1220
  deterrence budget is exact (`deterrence_budget_exact`), its spend is
  the threshold amount (`audit_not_self_financing`), and an underfunded
  budget does not shift the frontier back — it reopens the false-job
  channel (`underfunded_audit_theatre`). The Stage 1209
  `frontier_form` and `insolvency_boundary` joins are stated at the
  bridge. The frontier is a function of institutional spend, not just
  physical cost.
* `rights_sale_bounded`: a contingent right can price strictly
  positively while settled receipts are zero and nothing positive is
  spendable from them (Stage 1222 `contingent_right_not_cash`);
  subscriptions are bounded by saving plus retained cash (Stage 1207
  `subscriptions_cannot_exceed_saving`) and a supplied subscription
  total overstates exactly when actual subscriptions fall short
  (`supplied_S_overstates`); issue proceeds are capped by subscriber
  cash however high the value mark (Stage 1208
  `issue_price_not_funding`); secondary trade nets to zero cash and
  funds no top-up (Stage 1213 `secondary_creates_no_funding`); and
  financeability computed at right prices rather than sale proceeds
  overstates by the signed price–cash gap.
* `regressions`: a non-negative settled flow path needs no haircut and
  the test collapses to construction plus reserve inside subscriptions;
  Stage 1140 `financeable_iff` and `start_loss_needs_buffer` recovered;
  Stage B2 `competitive_receipts` competitive form, in which the buffer
  vanishes and solvency is construction plus outside option inside
  subscriptions; one project recovers Stage B2 exactly, with the bridge
  test at the escrow budget's net path equivalent to dated solvency;
  and the Stage 1207 `financeable_iff_subscribed` form at derived
  subscriptions.
* `recognised_not_financeable` (NEGATIVE): with empty recognition the
  buffer grows at least linearly in the horizon under positive upkeep
  and solvency breaks in finite time (Stage B2
  `unrecognised_cannot_fund`); a constant per-date loss needs a buffer
  growing without bound (`losses_unbounded`, `no_reserve_forever`,
  `overpay_unsafe`); and at every receivables gap, however large, the
  exhibited project passes the par test and fails financeability.
  Recognised revenue alone, at any scale, does not make a project
  financeable: financeability is a property of settled cash timing, not
  of the ledger's recognised stock.
* `haircut_cannot_be_waived` (NEGATIVE): financeability implies the
  full test including the haircut; any project passing the par test and
  failing financeability has a strictly positive haircut and a signed
  shortfall; exhibited parameters pass at par and fail with haircut
  exactly two; and the haircut is non-negative, vanishing only when the
  par test is already the whole test. No accounting convention removes
  the buffer term: waiving it admits exactly the
  insolvent-at-settlement projects of `par_accounting_overstates`.

**Built on.** Stage B2 (`EscFinancedProject.financeable_from_activity`,
`receivables_overstate`, `unrecognised_cannot_fund`,
`recognition_lag_costs_buffer`, `bufferNeeded_antitone`,
`bufferNeeded_ge_of_losses`, `competitive_receipts`), Stage B1
(`RecognisedReceipts.receivables`, `owed_increment_eq`), Stage B3
(`EscReplacementAndDistribution.distributions_only_free`), Stage 1140
(`ComputeProjectFinanceability.financeable_iff`,
`start_loss_needs_buffer`, `overpay_unsafe`, `no_reserve_forever`,
`losses_unbounded`), `FinanceabilityFrontier` (`exact_frontier`,
`reserve_frontier`, `above_frontier_no_formation`,
`safe_reserve_window`), `FormationLedgerCore` (`bufferNeeded`,
`CashSafe`, `safe_iff_buffer`, `formation_funding_iff`,
`all_states_funding_iff`), Stage 1207
(`EndogenousComputeSubscriptions.financeable_iff_subscribed`,
`subscriptions_cannot_exceed_saving`, `supplied_S_overstates`), Stage
1208 (`ComputeEquityIssueClearing.issue_price_not_funding`), Stage 1209
(`ComputeInvestmentFundingClearing.frontier_form`,
`insolvency_boundary`), Stage 1213
(`ComputeSecondaryOwnershipMarket.secondary_creates_no_funding`), Stage
1217 (`ComputeEventRevenueLedger.ledger_telescope`), Stage 1218
(`EndogenousComputeEvidenceQuality.quality_buffer_tradeoff`), Stage
1219 (`DynamicComputeRecognitionAppeals.appeal_delay_buffer`), Stage
1220 (`ComputeAuditBudgetEquilibrium.deterrence_budget_exact`,
`underfunded_audit_theatre`, `audit_not_self_financing`), Stage 1221
(`ComputeCommonModeAttestationEquilibrium.more_attesters_not_more_safety`),
Stage 1222 (`ContingentComputePaymentRights.contingent_right_not_cash`).

**Status: PARTIAL.** The bridge equivalence, overstatement amount,
haircut monotonicities and frontier shift are proved for supplied
subscriptions, costs, settled flow process and friction parameters.
Endogenous subscriptions are Stage 1207's, joined here not re-proved;
the multi-project joint form is named open; recognition rules
themselves are supplied (governance is Wave 9); and no stage proves the
underlying metering honest — a falsely recognised job settles into the
same flows and the same buffer arithmetic as a true one.

**Not claimed.** That recognised revenue is worthless — it is the
receivables stock the haircut prices; that the friction components are
additive — they are proved separately and exhibited non-additive; any
number about a real economy.
-/

namespace ComputeClaimsFinanceabilityBridge

/-- A claims-financed compute project at the bridge: subscriptions
raised, construction cost, reserve held outside the dated flows, the
dated net flows on settled receipts, and the recognised-minus-settled
receivables gap at the horizon. The gap is carried so that its
irrelevance to the financeability test, except through settled timing,
is a theorem rather than a convention. -/
structure ClaimsFinanceability where
  subscriptions : ℝ
  construction : ℝ
  reserve : ℝ
  netFlows : List ℝ
  receivablesGap : ℝ

/-- Financeable exactly when opening cash — subscriptions less
construction and reserve — keeps the settled net flow path cash-safe at
every date (Stage 1140 form). Recognised amounts do not appear. -/
def financeable (f : ClaimsFinanceability) : Prop :=
  FormationLedgerCore.CashSafe
    (f.subscriptions - (f.construction + f.reserve)) f.netFlows

/-- The haircut: the buffer that settled-receipt timing forces
subscriptions to carry beyond construction and reserve. -/
def haircut (f : ClaimsFinanceability) : ℝ :=
  FormationLedgerCore.bufferNeeded f.netFlows

/-- **Financeability from settled claims, with the haircut explicit.**
The bridge test is construction plus reserve plus buffer on settled net
flows inside subscriptions; the Stage 1217 ledger telescope splits owed
increments into settled receipts and receivables change; one book
recovers Stage B2 `financeable_from_activity`; financeability in every
recognition state is the buffer covering the worst state; and the safe
reserve window joins formation to per-state cash safety. -/
theorem claims_financeable_iff (f : ClaimsFinanceability) :
    (financeable f
      ↔ f.construction + f.reserve + haircut f ≤ f.subscriptions) ∧
    (∀ {P K : Type*} [DecidableEq K]
        (L : ComputeEventRevenueLedger.RevenueLedger P K) (T : ℕ),
      Finset.sum (Finset.range T)
          (fun t => ComputeEventRevenueLedger.ledgerReceipts L t)
        = (ComputeEventRevenueLedger.settledAt L T : ℝ)
          - ComputeEventRevenueLedger.settledAt L 0 ∧
      ∀ t, (ComputeEventRevenueLedger.owedAt L (t + 1) : ℝ)
            - ComputeEventRevenueLedger.owedAt L t
          = ComputeEventRevenueLedger.ledgerReceipts L t
            + (ComputeEventRevenueLedger.ledgerReceivables L (t + 1)
              - ComputeEventRevenueLedger.ledgerReceivables L t)) ∧
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget) (S K R : ℝ) (T : ℕ),
      lines.cash0 = S - (K + R) →
      (∀ t, lines.financeIn t = 0) →
      ((EscFinancedProject.escBudget b lines).Solvent T
        ↔ K + R + FormationLedgerCore.bufferNeeded
            ((List.range T).map
              (EscFinancedProject.escBudget b lines).net) ≤ S)) ∧
    (∀ {S : Type*} (flows : S → List ℝ),
      (∀ s, FormationLedgerCore.CashSafe
          (f.subscriptions - (f.construction + f.reserve)) (flows s))
        ↔ ∀ s, f.construction + f.reserve
            + FormationLedgerCore.bufferNeeded (flows s)
            ≤ f.subscriptions) ∧
    (∀ {I S T : Type*} [Fintype I] [Fintype S]
        (P Q : VoluntaryPrimaryMarket.Plan)
        (E : PrimaryCRRAFormation.Economy I S)
        {q : ℝ} {a : I → ℝ},
      PrimaryCRRAFormation.Equilibrium P E q a →
      P.cap = Q.cap →
      ∀ flows : T → List ℝ,
        (FinanceabilityFrontier.Formed Q E
            ∧ ∀ t, FormationLedgerCore.CashSafe Q.buffer (flows t))
          ↔ ((∀ t, FormationLedgerCore.bufferNeeded (flows t)
                ≤ Q.buffer)
              ∧ Q.buffer ≤ q * VoluntaryPrimaryMarket.supply P
                  - Q.physicalCost - Q.outside)) := by
  refine ⟨?_, fun L T => ComputeEventRevenueLedger.ledger_telescope L T,
    fun b lines S K R T hcash hfin =>
      EscFinancedProject.financeable_from_activity (b := b)
        (lines := lines) S K R T hcash hfin, ?_, ?_⟩
  · exact ComputeProjectFinanceability.financeable_iff f.subscriptions
      f.construction f.reserve f.netFlows
  · intro _ flows
    have h := FormationLedgerCore.all_states_funding_iff f.subscriptions
      (f.construction + f.reserve) flows
    constructor
    · intro hall s
      have hs := (h.mp hall) s
      linarith
    · intro hall
      apply h.mpr
      intro s
      have hs := hall s
      linarith
  · intro I S T _ _ P Q E q a he hn flows
    exact FinanceabilityFrontier.safe_reserve_window (I := I) (S := S)
      (T := T) (q := q) (a := a) P Q E he hn flows

/-- **Par accounting overstates by exactly the receivables change.**
Booking owed increments as cash overstates terminal cash by the growth
in receivables, and owed-basis cash below that growth is settled
insolvency (Stage B2 `receivables_overstate` on Stage B1
`owed_increment_eq`); exhibited parameters pass the par test, fail
financeability, and carry a signed shortfall of exactly the haircut;
distributions are bounded by free cash after the buffer (Stage B3), so
the stored loss is recognised before distribution or not at all. -/
theorem par_accounting_overstates :
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget) (T : ℕ),
      ({ lines with
          receipts := EscFinancedProject.owedReceipts b } :
          ComputeFirmBudgetPath.Budget).cash T
          - (EscFinancedProject.escBudget b lines).cash T
        = RecognisedReceipts.receivables b T
          - RecognisedReceipts.receivables b 0 ∧
      (({ lines with
            receipts := EscFinancedProject.owedReceipts b } :
            ComputeFirmBudgetPath.Budget).cash T
          < RecognisedReceipts.receivables b T
            - RecognisedReceipts.receivables b 0 →
        ¬ (EscFinancedProject.escBudget b lines).Solvent T)) ∧
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P) (t : ℕ),
      (((RecognisedReceipts.owedDone b (t + 1) : ℤ)
          - RecognisedReceipts.owedDone b t)
        - ((RecognisedReceipts.owedOutage b (t + 1) : ℤ)
          - RecognisedReceipts.owedOutage b t) : ℝ)
        = RecognisedReceipts.receipts b t
          + (RecognisedReceipts.receivables b (t + 1)
            - RecognisedReceipts.receivables b t)) ∧
    (∃ f : ClaimsFinanceability,
      f.construction + f.reserve ≤ f.subscriptions ∧
      ¬ financeable f ∧
      haircut f = 2 ∧
      f.receivablesGap = 2 ∧
      f.construction + f.reserve + haircut f - f.subscriptions = 1) ∧
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget)
        {H : Type*} [Fintype H] (α : H → ℝ)
        (hα : ∀ i, 0 ≤ α i)
        (hsum : Finset.sum Finset.univ α = 1) (t : ℕ) (xs : List ℝ),
      0 ≤ lines.distributions t →
      lines.distributions t
          ≤ (EscFinancedProject.escBudget b lines).freeCash t
            - FormationLedgerCore.bufferNeeded xs →
      lines.distributions t
          ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧
      FormationLedgerCore.CashSafe
          ((EscFinancedProject.escBudget b lines).freeCash t
            - lines.distributions t) xs ∧
      Finset.sum Finset.univ (fun i => α i * lines.distributions t)
        = lines.distributions t ∧
      ∀ i, 0 ≤ α i * lines.distributions t) := by
  refine ⟨fun b lines T =>
      EscFinancedProject.receivables_overstate (b := b) (lines := lines) T,
    fun b t => RecognisedReceipts.owed_increment_eq b t, ?_,
    fun {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget) {H : Type*}
        [_inst : Fintype H] (α : H → ℝ)
        (hα : ∀ i, 0 ≤ α i)
        (hsum : Finset.sum Finset.univ α = 1) (t : ℕ)
        (xs : List ℝ) (hd0 : 0 ≤ lines.distributions t)
        (hd : lines.distributions t
          ≤ (EscFinancedProject.escBudget b lines).freeCash t
            - FormationLedgerCore.bufferNeeded xs) =>
      EscReplacementAndDistribution.distributions_only_free.{u_3, u_4}
        (P := P) (b := b) (lines := lines) (H := H)
        α hα hsum t xs hd0 hd⟩
  refine ⟨⟨1, 0, 0, [-2, 2], 2⟩, by norm_num, ?_,
    by norm_num [haircut, FormationLedgerCore.bufferNeeded], rfl,
    by norm_num [haircut, FormationLedgerCore.bufferNeeded]⟩
  intro hfin
  have hle := (ComputeProjectFinanceability.financeable_iff 1 0 0
    [-2, 2]).mp hfin
  norm_num [FormationLedgerCore.bufferNeeded] at hle

/-- **The haircut increases in each recognition friction separately.**
Admission lag weakly raises the buffer, strictly when the first date is
already in deficit and the tail needs none, with the maximal tolerable
delay cost derived at the dated budget (Stages B2 and 1219); the buffer
is antitone in the settled flow path, a first-date loss raises required
subscriptions by the loss, and the exhibited lag strictly raises the
buffer (Stage 1218); the attestation error floor is positive at every
count and a per-date loss floor forces a buffer at least linear in the
horizon (Stages 1221 and B2). Components are not additive: the joint
increase is exhibited strictly below the sum of the separate increases,
so no leg of this theorem may be summed with another. -/
theorem haircut_components :
    (∀ {x y d : ℝ}, 0 ≤ d → ∀ xs : List ℝ,
      FormationLedgerCore.bufferNeeded (x :: y :: xs)
        ≤ FormationLedgerCore.bufferNeeded ((x - d) :: (y + d) :: xs)) ∧
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget) (S K R : ℝ) (T : ℕ),
      lines.cash0 = S - (K + R) →
      (∀ t, lines.financeIn t = 0) →
      (∀ (x y d : ℝ) (xs : List ℝ), 0 ≤ d →
          FormationLedgerCore.bufferNeeded (x :: y :: xs)
            ≤ FormationLedgerCore.bufferNeeded
                ((x - d) :: (y + d) :: xs)) ∧
      (∀ (x y d : ℝ) (xs : List ℝ), 0 < d → x < 0 →
          FormationLedgerCore.bufferNeeded (y :: xs) = 0 →
          FormationLedgerCore.bufferNeeded ((x - d) :: (y + d) :: xs)
            = FormationLedgerCore.bufferNeeded (x :: y :: xs) + d) ∧
      ((EscFinancedProject.escBudget b lines).Solvent T
          ↔ K + R + FormationLedgerCore.bufferNeeded
              ((List.range T).map
                (EscFinancedProject.escBudget b lines).net) ≤ S) ∧
      (∀ Δ : ℝ, Δ ≤ S - (K + R + FormationLedgerCore.bufferNeeded
              ((List.range T).map
                (EscFinancedProject.escBudget b lines).net)) →
            K + R + (FormationLedgerCore.bufferNeeded
              ((List.range T).map
                (EscFinancedProject.escBudget b lines).net) + Δ) ≤ S) ∧
      (∀ Δ : ℝ, S - (K + R + FormationLedgerCore.bufferNeeded
              ((List.range T).map
                (EscFinancedProject.escBudget b lines).net)) < Δ →
            ¬ K + R + (FormationLedgerCore.bufferNeeded
              ((List.range T).map
                (EscFinancedProject.escBudget b lines).net) + Δ)
              ≤ S)) ∧
    ((∀ xs ys : List ℝ, List.Forall₂ (· ≤ ·) xs ys →
        FormationLedgerCore.bufferNeeded ys
          ≤ FormationLedgerCore.bufferNeeded xs) ∧
      (∀ {L : ℝ}, 0 ≤ L → ∀ xs : List ℝ, (∀ x ∈ xs, 0 ≤ x) →
        ∀ S K R : ℝ,
          FormationLedgerCore.CashSafe (S - (K + R)) (-L :: xs)
            ↔ K + R + L ≤ S) ∧
      FormationLedgerCore.bufferNeeded [0, 0]
        < FormationLedgerCore.bufferNeeded [-2, 2]) ∧
    (∀ {A : Type*} [Fintype A]
        (r : ComputeCommonModeAttestationEquilibrium.AttestationRegime A),
      0 < r.commonMode → r.commonMode ≤ 1 →
      0 ≤ r.indepErr → r.indepErr < 1 →
      (∀ n : ℕ, r.commonMode
          ≤ ComputeCommonModeAttestationEquilibrium.jointError r n) ∧
      ∀ n : ℕ,
        ComputeCommonModeAttestationEquilibrium.jointError r n
            - r.commonMode
          = (1 - r.commonMode) * r.indepErr ^ n) ∧
    (∀ (n : ℕ) (xs : List ℝ) (s : ℝ), 0 ≤ s → xs.length = n →
      (∀ x ∈ xs, x ≤ -s) →
      (n : ℝ) * s ≤ FormationLedgerCore.bufferNeeded xs) ∧
    (FormationLedgerCore.bufferNeeded [-2, 0] = 2 ∧
      FormationLedgerCore.bufferNeeded [-2, 2] = 2 ∧
      FormationLedgerCore.bufferNeeded [0, -2] = 2 ∧
      FormationLedgerCore.bufferNeeded [0, 0] = 0 ∧
      FormationLedgerCore.bufferNeeded [-2, 0]
          - FormationLedgerCore.bufferNeeded [0, 0]
        < (FormationLedgerCore.bufferNeeded [-2, 2]
            - FormationLedgerCore.bufferNeeded [0, 0])
          + (FormationLedgerCore.bufferNeeded [0, -2]
            - FormationLedgerCore.bufferNeeded [0, 0])) := by
  obtain ⟨hanti, -, -, hstart, hexhibit, -⟩ :=
    EndogenousComputeEvidenceQuality.quality_buffer_tradeoff.{0}
  refine ⟨fun hd xs =>
      EscFinancedProject.recognition_lag_costs_buffer hd xs,
    fun b lines S K R T hcash hfin =>
      DynamicComputeRecognitionAppeals.appeal_delay_buffer b lines S K R T
        hcash hfin,
    ⟨hanti, hstart, hexhibit.2.2⟩, ?_,
    fun n xs s hs hlen hloss =>
      EscFinancedProject.bufferNeeded_ge_of_losses (s := s) hs n xs hlen
        hloss,
    by norm_num [FormationLedgerCore.bufferNeeded]⟩
  intro A _ r hcpos hc1 he0 he1
  obtain ⟨hfloor, -, -, hgap⟩ :=
    ComputeCommonModeAttestationEquilibrium.more_attesters_not_more_safety
      r hcpos hc1 he0 he1
  exact ⟨hfloor, hgap⟩

/-- **Institutional spend shifts the frontier by exactly the spend.**
Formation is the exact frontier inequality and its reserve form
separates physical cost, buffer and outside option; adding spend to the
required total shifts the test by exactly that spend, in the frontier
inequality and in the bridge test with construction augmented alike.
The Stage 1220 deterrence budget is exact and its spend is the
threshold amount; underfunding it leaves a job cheating profitably at
scale with a signed shortfall — the frontier does not shift back, the
false-job channel reopens. Stage 1209's frontier and insolvency joins
are stated at the bridge. -/
theorem audit_budget_in_frontier :
    (∀ {I S : Type*} [Fintype I] [Fintype S]
        (P Q : VoluntaryPrimaryMarket.Plan)
        (E : PrimaryCRRAFormation.Economy I S)
        {q : ℝ} {a : I → ℝ},
      PrimaryCRRAFormation.Equilibrium P E q a →
      P.cap = Q.cap →
      (FinanceabilityFrontier.Formed Q E
          ↔ FinanceabilityFrontier.cost Q
            ≤ q * VoluntaryPrimaryMarket.supply P) ∧
      (FinanceabilityFrontier.Formed Q E
          ↔ Q.buffer ≤ q * VoluntaryPrimaryMarket.supply P
              - Q.physicalCost - Q.outside) ∧
      (∀ spend : ℝ,
        (FinanceabilityFrontier.cost Q + spend
            ≤ q * VoluntaryPrimaryMarket.supply P
          ↔ FinanceabilityFrontier.cost Q
            ≤ q * VoluntaryPrimaryMarket.supply P - spend)) ∧
      (q * VoluntaryPrimaryMarket.supply P
          < FinanceabilityFrontier.cost Q →
        ¬ FinanceabilityFrontier.Formed Q E)) ∧
    (∀ (f : ClaimsFinanceability) (spend : ℝ),
      financeable ⟨f.subscriptions, f.construction + spend, f.reserve,
          f.netFlows, f.receivablesGap⟩
        ↔ f.construction + spend + f.reserve + haircut f
          ≤ f.subscriptions) ∧
    (∀ {ι : Type*} [Fintype ι]
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι),
      0 < m.penalty → (∀ i, 0 ≤ m.gain i) → 0 ≤ m.unitCost →
      (ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m) ≤ m.budget
        ↔ m.unitCost * Finset.sum Finset.univ m.gain / m.penalty
          ≤ m.budget)) ∧
    (∀ {ι : Type*} [Fintype ι]
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι),
      0 < m.penalty → (∀ i, 0 ≤ m.gain i) → 0 < m.unitCost →
      (∃ i, 0 < m.gain i) →
      0 < ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m) ∧
      ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m)
        = m.unitCost * Finset.sum Finset.univ m.gain / m.penalty) ∧
    (∀ {ι : Type*} [Fintype ι]
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι),
      0 < m.penalty → 0 < m.unitCost →
      ∀ a : ι → ℝ,
        ComputeAuditBudgetEquilibrium.auditSpend m a ≤ m.budget →
        m.budget
          < m.unitCost * Finset.sum Finset.univ m.gain / m.penalty →
        (∃ i, a i < ComputeAuditBudgetEquilibrium.requiredAudit m i ∧
          0 < m.gain i - a i * m.penalty ∧
          ∀ bound : ℝ, ∃ n : ℕ,
            bound < n * (m.gain i - a i * m.penalty)) ∧
        ComputeAuditBudgetEquilibrium.auditSpend m a ≤ m.budget ∧
        0 < m.unitCost * Finset.sum Finset.univ m.gain / m.penalty
          - m.budget) ∧
    (∀ {I S : Type*} [Fintype I] [Fintype S]
        (P Q : VoluntaryPrimaryMarket.Plan)
        (E : PrimaryCRRAFormation.Economy I S)
        {q : ℝ} {a : I → ℝ},
      PrimaryCRRAFormation.Equilibrium P E q a →
      P.cap = Q.cap →
      ∀ f : ComputeInvestmentFundingClearing.FundingClearing,
        FinanceabilityFrontier.cost Q = f.savings + f.retained →
        (FinanceabilityFrontier.Formed Q E
            ↔ FinanceabilityFrontier.cost Q
              ≤ q * VoluntaryPrimaryMarket.supply P) ∧
        (FinanceabilityFrontier.Formed Q E
            ↔ f.savings + f.retained
              ≤ q * VoluntaryPrimaryMarket.supply P) ∧
        (q * VoluntaryPrimaryMarket.supply P
            < FinanceabilityFrontier.cost Q →
          ¬ FinanceabilityFrontier.Formed Q E)) ∧
    (∀ (f : ComputeInvestmentFundingClearing.FundingClearing)
        (g c : ℝ), f.savings + f.retained < g + c →
      ∀ (b : ComputeFirmBudgetPath.Budget) (t : ℕ),
        b.cash t + b.receipts t + b.resaleProceeds t + b.financeIn t
            < b.inputCost t + b.wages t + b.maintenance t + b.capex t
              + b.distributions t →
        f.invGoods + f.invComputeCash = f.savings + f.retained ∧
        ¬ FirmComputeInvestmentFunding.Funding f.savings f.retained g c ∧
        ¬ b.Solvent (t + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    fun f g c hgt b t hcapex =>
      ComputeInvestmentFundingClearing.insolvency_boundary f g c hgt b t
        hcapex⟩
  · intro I S _ _ P Q E q a he hn
    refine ⟨FinanceabilityFrontier.exact_frontier (I := I) (S := S)
        (q := q) (a := a) P Q E he hn,
      FinanceabilityFrontier.reserve_frontier (I := I) (S := S)
        (q := q) (a := a) P Q E he hn,
      fun spend => ⟨fun h => by linarith, fun h => by linarith⟩,
      fun hgt => FinanceabilityFrontier.above_frontier_no_formation
        (I := I) (S := S) (q := q) (a := a) P Q E he hn hgt⟩
  · intro f spend
    refine (ComputeProjectFinanceability.financeable_iff f.subscriptions
      (f.construction + spend) f.reserve f.netFlows).trans
      ⟨fun h => ?_, fun h => ?_⟩
    · show f.construction + spend + f.reserve
          + FormationLedgerCore.bufferNeeded f.netFlows ≤ f.subscriptions
      linarith
    · have h' : f.construction + spend + f.reserve
          + FormationLedgerCore.bufferNeeded f.netFlows
          ≤ f.subscriptions := h
      linarith
  · intro ι _ m hF hg hc
    exact (ComputeAuditBudgetEquilibrium.deterrence_budget_exact
      (ι := ι) m hF hg hc).1
  · intro ι _ m hF hg hc hex
    obtain ⟨hpos, hspend, -, -, -⟩ :=
      ComputeAuditBudgetEquilibrium.audit_not_self_financing (ι := ι) m hF
        hg hc hex
    exact ⟨hpos, hspend⟩
  · intro ι _ m hF hc a hplan hshort
    exact ComputeAuditBudgetEquilibrium.underfunded_audit_theatre
      (ι := ι) m hF hc a hplan hshort
  · intro I S _ _ P Q E q a he hn f hcost
    exact ComputeInvestmentFundingClearing.frontier_form (I := I) (S := S)
      (q := q) (a := a) P Q E he hn f hcost

/-- **Selling rights funds at most buyer cash.** A contingent right
prices strictly positively while settled receipts are zero and no
positive spend is funded from them (Stage 1222); subscriptions are
bounded by saving plus retained cash and a supplied total overstates
exactly at the shortfall (Stage 1207); issue proceeds equal subscriber
cash in the cash-short regime however high the value mark rises (Stage
1208); secondary trade nets to zero and funds no top-up (Stage 1213);
and testing financeability at right prices instead of sale proceeds
overstates by the signed price–cash gap. -/
theorem rights_sale_bounded :
    (∀ {P S : Type*} [Fintype S] (ψ : S → ℝ) (hψ : ∀ s, 0 < ψ s)
        (r : ContingentComputePaymentRights.PaymentRight P S),
      0 < r.share → (∀ s, 0 ≤ r.payoff s) →
      ∀ (s₀ : S), 0 < r.payoff s₀ →
      ∀ (b : RecognisedReceipts.DatedBook P) (t : ℕ),
        RecognisedReceipts.settledDone b (t + 1)
            = RecognisedReceipts.settledDone b t →
        RecognisedReceipts.settledOutage b (t + 1)
            = RecognisedReceipts.settledOutage b t →
        0 < ContingentComputePaymentRights.rightPrice ψ r ∧
        RecognisedReceipts.receipts b t = 0 ∧
        ∀ spend : ℝ, spend ≤ 0 → ¬ 0 < spend) ∧
    (∀ {ι : Type*} [Fintype ι]
        (m : EndogenousComputeSubscriptions.SubscriptionMarket ι),
      (∀ i, 0 ≤ m.saving i) → (∀ i, m.alloc i ≤ 1) →
      ∀ α : ι → ℝ, Finset.sum Finset.univ α = 1 →
        EndogenousComputeSubscriptions.subscribed m
            ≤ Finset.sum Finset.univ m.saving + m.retained ∧
        (Finset.sum Finset.univ m.saving + m.retained < m.sought →
          ¬ EndogenousComputeSubscriptions.Clears m)) ∧
    (∀ {ι : Type*} [Fintype ι]
        (m : EndogenousComputeSubscriptions.SubscriptionMarket ι)
        (S K R : ℝ) (xs : List ℝ),
      K + R + FormationLedgerCore.bufferNeeded xs ≤ S →
      EndogenousComputeSubscriptions.subscribed m
          < K + R + FormationLedgerCore.bufferNeeded xs →
      FormationLedgerCore.CashSafe (S - (K + R)) xs ∧
      ¬ FormationLedgerCore.CashSafe
          (EndogenousComputeSubscriptions.subscribed m - (K + R)) xs ∧
      0 < (K + R + FormationLedgerCore.bufferNeeded xs)
          - EndogenousComputeSubscriptions.subscribed m) ∧
    (∀ (e e' : ComputeEquityIssueClearing.EquityIssue),
      0 < e.gi → 0 < e.lam → e.lam ≤ 1 →
      e'.gi = e.gi → e'.lam = e.lam → e'.cash = e.cash →
      e.V0 < e'.V0 →
      e.cash < e.lam * e.gi
          * NoArbitrageIssue.pstar e.V0 e.gi e.lam →
      e'.cash < e'.lam * e'.gi
          * NoArbitrageIssue.pstar e'.V0 e'.gi e'.lam →
      ComputeEquityIssueClearing.proceeds e = e.cash ∧
      ComputeEquityIssueClearing.proceeds e' = e.cash ∧
      ComputeEquityIssueClearing.proceeds e'
        = ComputeEquityIssueClearing.proceeds e ∧
      ComputeEquityIssueClearing.proceeds e ≤ e.cash) ∧
    (∀ {ι : Type*} [Fintype ι]
        (mk : ComputeSecondaryOwnershipMarket.SecondaryMarket ι),
      Finset.sum Finset.univ mk.trade = 0 →
      ∀ savings retained invGoods invComputeCash : ℝ,
        FirmComputeInvestmentFunding.Funding savings retained invGoods
            invComputeCash →
        Finset.sum Finset.univ (fun i => mk.price * mk.trade i) = 0 ∧
        ∀ Δ : ℝ, 0 < Δ →
          ¬ FirmComputeInvestmentFunding.Funding savings retained
            invGoods (invComputeCash + Δ)) ∧
    (∀ price cash req : ℝ, cash < req → req ≤ price →
      ¬ req ≤ cash ∧
      price - cash = (price - req) + (req - cash) ∧
      0 < req - cash) := by
  refine ⟨?_, ?_, ?_,
    fun e e' hgi hlam hlam1 hgi' hlam' hcash' hV hshort hshort' =>
      ComputeEquityIssueClearing.issue_price_not_funding e e' hgi hlam
        hlam1 hgi' hlam' hcash' hV hshort hshort',
    ?_, fun price cash req hcash hreq =>
      ⟨by linarith, by ring, by linarith⟩⟩
  · intro P S _ ψ hψ r hshare hpay s₀ hs₀ b t hdone hout
    obtain ⟨hprice, hrec, hspend, -, -⟩ :=
      ContingentComputePaymentRights.contingent_right_not_cash.{_, _, 0}
        (P := P)
        (S := S) ψ hψ r hshare hpay s₀ hs₀ b t hdone hout
    exact ⟨hprice, hrec, hspend⟩
  · intro ι _ m hsav halloc α hα
    obtain ⟨hbound, hclear, -⟩ :=
      EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving
        (ι := ι) m hsav halloc α hα
    exact ⟨hbound, hclear⟩
  · intro ι _ m S K R xs hreq hshort
    obtain ⟨hsafe, hunsafe, hgap, -, -⟩ :=
      EndogenousComputeSubscriptions.supplied_S_overstates (ι := ι) m S K R
        xs hreq hshort
    exact ⟨hsafe, hunsafe, hgap⟩
  · intro ι _ mk htrade savings retained invGoods invComputeCash hfund
    obtain ⟨hzero, -, htopup, -⟩ :=
      ComputeSecondaryOwnershipMarket.secondary_creates_no_funding
        (ι := ι) mk htrade hfund
    exact ⟨hzero, htopup⟩

/-- **Regressions.** A settled path with no loss date needs no haircut
and the bridge test collapses to the par test; Stage 1140's
`financeable_iff` and `start_loss_needs_buffer` are recovered verbatim;
Stage B2's competitive form has vanishing buffer and solvency exactly
at construction plus outside option inside subscriptions; one project
at the escrow budget's net path recovers Stage B2 exactly, bridge
financeability equivalent to dated solvency; and at derived
subscriptions the Stage 1207 form holds with its gap decomposition. -/
theorem regressions :
    (∀ f : ClaimsFinanceability, (∀ x ∈ f.netFlows, 0 ≤ x) →
      haircut f = 0 ∧
      (financeable f
        ↔ f.construction + f.reserve ≤ f.subscriptions)) ∧
    (∀ S K R : ℝ, ∀ xs : List ℝ,
      FormationLedgerCore.CashSafe (S - (K + R)) xs
        ↔ K + R + FormationLedgerCore.bufferNeeded xs ≤ S) ∧
    (∀ {L : ℝ}, 0 ≤ L → ∀ xs : List ℝ, (∀ x ∈ xs, 0 ≤ x) →
      ∀ S K R : ℝ,
        FormationLedgerCore.CashSafe (S - (K + R)) (-L :: xs)
          ↔ K + R + L ≤ S) ∧
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget)
        {p q δh ρ c B S K R : ℝ},
      0 ≤ q → 0 ≤ ρ → 0 ≤ B →
      (∀ t, RecognisedReceipts.receipts b t = p * B) →
      (∀ t, lines.resaleProceeds t = 0) →
      (∀ t, lines.financeIn t = 0) →
      (∀ t, lines.inputCost t + lines.wages t + lines.maintenance t
          = c) →
      (∀ t, lines.capex t = q * δh * B) →
      (∀ t, lines.distributions t = 0) →
      lines.cash0 = S - (K + R) →
      ∀ T : ℕ,
        (∀ t, (EscFinancedProject.escBudget b lines).net t
            = ComputeClaims.cashFlow p q δh c B) ∧
        (p = q * (δh + ρ) → c = 0 →
          (∀ t, (EscFinancedProject.escBudget b lines).net t
              = q * ρ * B) ∧
          ((EscFinancedProject.escBudget b lines).Solvent T
            ↔ K + R ≤ S))) ∧
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget) (S K R : ℝ) (T : ℕ),
      lines.cash0 = S - (K + R) →
      (∀ t, lines.financeIn t = 0) →
      (financeable ⟨S, K, R,
          (List.range T).map
            (EscFinancedProject.escBudget b lines).net,
          RecognisedReceipts.receivables b T
            - RecognisedReceipts.receivables b 0⟩
        ↔ (EscFinancedProject.escBudget b lines).Solvent T)) ∧
    (∀ {ι : Type*} [Fintype ι]
        (m : EndogenousComputeSubscriptions.SubscriptionMarket ι)
        (K R : ℝ) (xs : List ℝ),
      (FormationLedgerCore.CashSafe
          (EndogenousComputeSubscriptions.subscribed m - (K + R)) xs
        ↔ K + R + FormationLedgerCore.bufferNeeded xs
          ≤ EndogenousComputeSubscriptions.subscribed m) ∧
      ((K + R + FormationLedgerCore.bufferNeeded xs)
          - EndogenousComputeSubscriptions.subscribed m
        = ((K + R + FormationLedgerCore.bufferNeeded xs) - m.sought)
          + (m.sought
            - EndogenousComputeSubscriptions.subscribed m))) := by
  refine ⟨?_,
    fun S K R xs =>
      ComputeProjectFinanceability.financeable_iff S K R xs,
    fun hL xs hxs S K R =>
      ComputeProjectFinanceability.start_loss_needs_buffer hL xs hxs S K R,
    ?_, ?_, ?_⟩
  · intro f hnonneg
    have hzero : haircut f = 0 :=
      ComputeProjectFinanceability.buffer_nonneg_path f.netFlows hnonneg
    refine ⟨hzero, ?_⟩
    have hiff := ComputeProjectFinanceability.financeable_iff
      f.subscriptions f.construction f.reserve f.netFlows
    have hbuf : FormationLedgerCore.bufferNeeded f.netFlows = 0 := hzero
    constructor
    · intro hfin
      have hle := hiff.mp hfin
      rw [hbuf] at hle
      linarith
    · intro hpar
      apply hiff.mpr
      rw [hbuf]
      linarith
  · intro P b lines p q δh ρ c B S K R hq hρ hB hrec hresale hfin hop
      hcapex hdist hcash T
    exact EscFinancedProject.competitive_receipts (b := b) (lines := lines)
      (p := p) (q := q) (δh := δh) (ρ := ρ) (c := c) (B := B) (S := S)
      (K := K) (R := R) hq hρ hB hrec hresale hfin hop hcapex hdist hcash T
  · intro P b lines S K R T hcash hfin
    exact (ComputeProjectFinanceability.financeable_iff S K R
      ((List.range T).map
        (EscFinancedProject.escBudget b lines).net)).trans
      (EscFinancedProject.financeable_from_activity (b := b)
        (lines := lines) S K R T hcash hfin).symm
  · intro ι _ m K R xs
    obtain ⟨hiff, hgap, -, -⟩ :=
      EndogenousComputeSubscriptions.financeable_iff_subscribed.{_, 0}
        (ι := ι) m
        K R xs
    exact ⟨hiff, hgap⟩

/-- **NEGATIVE: recognised revenue alone does not finance.** With empty
recognition and positive upkeep the buffer grows at least linearly in
the horizon and solvency breaks in finite time (Stage B2
`unrecognised_cannot_fund`); a constant loss date needs a buffer
growing without bound, no finite reserve survives it, and overpaying
past the buffer breaks cash safety (Stage 1140); and at every
receivables gap, however large, the exhibited project passes the par
test and fails financeability with the same settled flows. The
recognised stock is not an argument of the financeability test. -/
theorem recognised_not_financeable :
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget)
        {adm upholds closed : ℕ → Prop} {s : ℝ}, 0 < s →
      (∀ t, DisputeFinality.Reach adm upholds closed (b.state t)) →
      (∀ t, (b.state t).recog = ∅) →
      (∀ t, lines.resaleProceeds t = 0) →
      (∀ t, lines.financeIn t = 0) →
      (∀ t, s ≤ lines.inputCost t + lines.wages t + lines.maintenance t
          + lines.capex t + lines.distributions t) →
      (∀ T : ℕ, (EscFinancedProject.escBudget b lines).cash T
          ≤ lines.cash0 - T * s) ∧
      ∃ T : ℕ, ¬ (EscFinancedProject.escBudget b lines).Solvent T ∧
        ∀ n : ℕ, (n : ℝ) * s
          ≤ FormationLedgerCore.bufferNeeded
              ((List.range n).map
                (EscFinancedProject.escBudget b lines).net)) ∧
    (∀ {x : ℝ}, x ≤ 0 → ∀ n : ℕ,
      FormationLedgerCore.bufferNeeded (List.replicate n x)
        = (n : ℝ) * (-x)) ∧
    (∀ {x : ℝ}, x < 0 → ∀ b : ℝ,
      ∃ n : ℕ, ¬ FormationLedgerCore.CashSafe b (List.replicate n x)) ∧
    (∀ {b d : ℝ} (xs : List ℝ),
      b - FormationLedgerCore.bufferNeeded xs < d →
      ¬ FormationLedgerCore.CashSafe (b - d) xs) ∧
    (∀ gap : ℝ, ∃ f : ClaimsFinanceability,
      f.receivablesGap = gap ∧
      f.construction + f.reserve ≤ f.subscriptions ∧
      ¬ financeable f ∧
      haircut f = 2) := by
  refine ⟨?_,
    fun hx n => ComputeProjectFinanceability.losses_unbounded hx n,
    fun hx b => ComputeProjectFinanceability.no_reserve_forever hx b,
    fun xs hd => ComputeProjectFinanceability.overpay_unsafe xs hd, ?_⟩
  · intro P b lines adm upholds closed s hs hreach hrecog hresale hfin
      hout
    exact EscFinancedProject.unrecognised_cannot_fund (b := b)
      (lines := lines) (adm := adm) (upholds := upholds)
      (closed := closed) (s := s) hs hreach hrecog hresale hfin hout
  · intro gap
    refine ⟨⟨1, 0, 0, [-2, 2], gap⟩, rfl, by norm_num, ?_,
      by norm_num [haircut, FormationLedgerCore.bufferNeeded]⟩
    intro hfin
    have hle := (ComputeProjectFinanceability.financeable_iff 1 0 0
      [-2, 2]).mp hfin
    norm_num [FormationLedgerCore.bufferNeeded] at hle

/-- **NEGATIVE: the haircut cannot be waived.** Financeability implies
the full test with the haircut included; every project passing the par
test and failing financeability has a strictly positive haircut and a
signed shortfall against subscriptions; exhibited parameters pass at
par, fail financeability, and carry haircut exactly two; the haircut is
non-negative and vanishes only when the par test is already the whole
test. Waiving the buffer term admits exactly the
insolvent-at-settlement projects. -/
theorem haircut_cannot_be_waived :
    (∀ f : ClaimsFinanceability, financeable f →
      f.construction + f.reserve + haircut f ≤ f.subscriptions) ∧
    (∀ f : ClaimsFinanceability,
      f.construction + f.reserve ≤ f.subscriptions →
      ¬ financeable f →
      0 < haircut f ∧
      f.subscriptions < f.construction + f.reserve + haircut f) ∧
    (∃ f : ClaimsFinanceability,
      f.construction + f.reserve ≤ f.subscriptions ∧
      ¬ financeable f ∧
      haircut f = 2 ∧
      f.construction + f.reserve + haircut f - f.subscriptions = 1) ∧
    (∀ f : ClaimsFinanceability, 0 ≤ haircut f ∧
      (haircut f = 0 →
        (financeable f
          ↔ f.construction + f.reserve ≤ f.subscriptions))) ∧
    (∀ S K R : ℝ, ∀ xs : List ℝ,
      K + R ≤ S →
      ¬ FormationLedgerCore.CashSafe (S - (K + R)) xs →
      0 < FormationLedgerCore.bufferNeeded xs ∧
      S < K + R + FormationLedgerCore.bufferNeeded xs) := by
  refine ⟨fun f hfin =>
      (ComputeProjectFinanceability.financeable_iff f.subscriptions
        f.construction f.reserve f.netFlows).mp hfin, ?_, ?_, ?_, ?_⟩
  · intro f hpar hnf
    have hiff := ComputeProjectFinanceability.financeable_iff
      f.subscriptions f.construction f.reserve f.netFlows
    have hnn : 0 ≤ haircut f :=
      FormationLedgerCore.buffer_nonnegative f.netFlows
    have hbuf : FormationLedgerCore.bufferNeeded f.netFlows
        = haircut f := rfl
    constructor
    · by_contra hle
      have hle' := not_lt.mp hle
      apply hnf
      apply hiff.mpr
      rw [hbuf]
      linarith
    · by_contra hle
      have hle' := not_lt.mp hle
      exact hnf (hiff.mpr hle')
  · refine ⟨⟨3, 1, 1, [-2, 2], 2⟩, by norm_num, ?_,
      by norm_num [haircut, FormationLedgerCore.bufferNeeded],
      by norm_num [haircut, FormationLedgerCore.bufferNeeded]⟩
    intro hfin
    have hle := (ComputeProjectFinanceability.financeable_iff 3 1 1
      [-2, 2]).mp hfin
    norm_num [FormationLedgerCore.bufferNeeded] at hle
  · intro f
    refine ⟨FormationLedgerCore.buffer_nonnegative f.netFlows,
      fun hzero => ?_⟩
    have hiff := ComputeProjectFinanceability.financeable_iff
      f.subscriptions f.construction f.reserve f.netFlows
    have hbuf : FormationLedgerCore.bufferNeeded f.netFlows = 0 := hzero
    constructor
    · intro hfin
      have hle := hiff.mp hfin
      rw [hbuf] at hle
      linarith
    · intro hpar
      apply hiff.mpr
      rw [hbuf]
      linarith
  · intro S K R xs hpar hnf
    have hiff := ComputeProjectFinanceability.financeable_iff S K R xs
    have hnn : 0 ≤ FormationLedgerCore.bufferNeeded xs :=
      FormationLedgerCore.buffer_nonnegative xs
    constructor
    · by_contra hle
      have hle' := not_lt.mp hle
      apply hnf
      apply hiff.mpr
      linarith
    · by_contra hle
      have hle' := not_lt.mp hle
      exact hnf (hiff.mpr hle')

end ComputeClaimsFinanceabilityBridge

#print axioms ComputeClaimsFinanceabilityBridge.ClaimsFinanceability
#print axioms ComputeClaimsFinanceabilityBridge.financeable
#print axioms ComputeClaimsFinanceabilityBridge.haircut
#print axioms ComputeClaimsFinanceabilityBridge.claims_financeable_iff
#print axioms ComputeClaimsFinanceabilityBridge.par_accounting_overstates
#print axioms ComputeClaimsFinanceabilityBridge.haircut_components
#print axioms ComputeClaimsFinanceabilityBridge.audit_budget_in_frontier
#print axioms ComputeClaimsFinanceabilityBridge.rights_sale_bounded
#print axioms ComputeClaimsFinanceabilityBridge.regressions
#print axioms ComputeClaimsFinanceabilityBridge.recognised_not_financeable
#print axioms ComputeClaimsFinanceabilityBridge.haircut_cannot_be_waived
