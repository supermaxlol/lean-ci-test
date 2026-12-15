/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import PrimaryEscrow
import EscrowFundingBridge
import ManyBuyerEscrow
import FormationEscrowConnection
import VoluntaryPrimaryMarket
import PrimaryLogDemand
import RecognisedReceipts
import EscFinancedProject
import EscReplacementAndDistribution
import ComputeLifecycleFinance
import ComputeSupplierOwnerLossPriority
import ComputeFirmBudgetPath
import OptimalComputeRetentionPayout
import ComputeLiquidityCapitalCallEquilibrium
import RiskAdjustedComputeEquityValuation
import FormationLedgerCore

/-!
# Escrow, reserve and waterfall joined (Stage 1223)

Three cash containers meet at the birth of a compute enterprise, and each
is routinely mistaken for another. Escrow holds subscription cash locked
until the release gates pass; it is refundable to subscribers and cannot
pay for anything. The replacement reserve is an earmarking inside
operating cash, not a second pile of money (Stage 1149). The waterfall
distributes one date's receipts across supplier, replacement and owner
legs under a supplied priority order (Stage 1214). This stage joins the
three into one accounting with no double counting: escrowed cash is not
reserve, reserve is not distributable, and waterfall payments exhaust
receipts exactly once. The join is at the release boundary — released
operating cash seeds the Stage 1149 budget, cash and reserve alike,
exactly once, and the ownership certificate ledger carries the units
with zero operating cash, so the same money is never booked in two
containers.

**Supplied:** the escrow terms (price, cap, construction, reserve
requirement, deadlines, role holders), the gate list and its holders,
consent and settled-transfer evidence predicates, the dated budget
lines, the reserve-first policy parameters, the waterfall dues and
priority order, and owner shares. **Derived:** lifecycle validity and
guard availability, the release join identity, reserve/waterfall
accounting after release, gate blocking, many-buyer and one-buyer
regressions, conservation across the release boundary, and the two
negative boundaries.

* `escrow_lifecycle_valid`: every reachable escrow state is valid
  (`PrimaryEscrow.reachable_valid`); funding close, release and timeout
  cancellation are available exactly under their guards
  (`funding_close_available`, `release_available`,
  `timeout_cancellation_available`); a refund is available and funded
  exactly from a cancelled state with units held, and is not repeatable
  (`refund_available_and_funded`, `refund_not_repeatable`).
* `release_join_identity`: at release the builder has been paid
  construction, escrow is empty, operating cash is
  `price * cap - construction` and covers the reserve requirement, all
  gates are in the release evidence before the deadline, and active
  units reconcile to the cap. The budget join equations
  `cash0 = operating` and `reserve0 = operating` seed the Stage 1149
  budget exactly once: free cash at date zero is zero, so nothing is
  distributable before receipts arrive, and the certificate ledger
  carries ownership with zero vault and zero received cash
  (`no_double_counted_operating_cash`, `released_ledger_valid`). In the
  formation-terms form the released operating cash is exactly the plan
  buffer (`FormationEscrowConnection.released_reserve_exact`).
* `reserve_waterfall_join`: after release, settled receipts enter the
  Stage 1214 waterfall with supplier due on Stage 1149's operating
  lines, replacement due equal to Stage B3's `replacementSpend`, and
  owner due the distribution line. Payments exhaust receipts and the
  shortfall exactly once (`waterfall_exhausts`); under `ReserveFirst`
  the replacement leg is the reserve earmarking and the capex line, paid
  in full when receipts cover supplier plus replacement dues, and junior
  legs are paid only after senior legs are whole
  (`absolute_priority_form`). The top-up rule earmarks the smaller of
  free cash and the uncovered obligation (`topUp_bounds`), distributions
  come only from free cash after the reserve, split by shares and
  leaving later bills affordable (`distributions_only_free`, Stage 1212
  `reserve_first_constrains`), and paying the whole operating surplus
  out while replacement capex recurs unfunds the path in finite time
  (`payout_before_reserve_unfunds`, carried by Stage 1212's bundle).
* `gates_block_release`: before release operating cash and builder-paid
  are zero and no ownership is active, whatever the escrow balance; a
  single missing or revoked gate falsifies the all-gates guard, a paused
  release falsifies the unpaused guard, and a passed deadline falsifies
  the time guard, while funds and validity are untouched by governance
  actions (`governance_valid`). Locked escrow with zero operating cash
  is solvent-but-illiquid in escrow form; Stage 1211's
  `solvent_but_illiquid` is the same shape on the operating budget.
* `many_buyer_regression`: constructed many-buyer histories reach
  release with exact accounting (`ManyBuyerEscrow.release_many`), the
  seeded budget starts with cash and reserve both equal to released
  operating cash and zero free cash, one buyer recovers the
  single-project release form, zero subscribers can neither release nor
  close funding, and formation issue proceeds are exactly construction
  quote plus buffer (`actual_issue_proceeds`).
* `conservation_across_containers`: wallets plus escrow plus operating
  plus builder-paid equals initial cash through the escrow phase
  (`total_cash_conservation`); closing budget cash plus cumulative
  outflows equals opening cash plus cumulative inflows, and closing
  reserve plus cumulative draws equals opening reserve plus cumulative
  earmarking, through the operating phase (Stage 1149
  `horizon_accounting`, `reserve_accounting`). The join equations make
  the two conservations one statement across the release boundary.
  Cash plus reserve is not itself a conserved quantity — that is the
  double count named below.
* `escrow_not_reserve` (NEGATIVE): before release the whole escrow
  balance is exactly the subscribers' refund entitlement,
  `price * totalUnits`, operating cash is zero, and the reserve seeded
  from operating cash is zero however large the escrow balance. The
  same cash cannot collateralise refunds and fund replacement: booking
  escrow as both budget cash and budget reserve and distributing
  against the sum drives closing cash to minus the escrow balance and
  breaks solvency (Stage 1149 `reserve_double_count` at the join).
* `gates_are_vetoes` (NEGATIVE): each gate holder holds a unilateral
  veto over release timing. One revocation falsifies the all-gates
  guard and one pause falsifies the unpaused guard, with funds, phase
  and validity unchanged; pausing a different action does not block
  release, and attestation can restore the guard. Escrow safety is
  bought with concentrated blocking power, named here and governed in
  Wave 9, not assumed benign.

**Built on.** `PrimaryEscrow` (`Terms`, `State`, `Valid`, `PhaseSound`,
`totalUnits`, `activeUnits`, `settle_valid`, `fund_valid`,
`release_valid`, `cancel_valid`, `refund_valid`, `refund_affordable`,
`governance_valid`, `no_active_ownership_before_release`,
`released_ownership_reconciles`, `total_cash_conservation`);
`EscrowFundingBridge` (`Step`, `Reachable`, `CanRefund`,
`certificateLedger`, `reachable_valid`, `refund_not_repeatable`,
`refund_available_and_funded`, `release_available`,
`funding_close_available`, `timeout_cancellation_available`,
`released_construction_and_buffer`, `released_ledger_valid`,
`no_double_counted_operating_cash`); `ManyBuyerEscrow`
(`collect_many`, `release_many`); `FormationEscrowConnection`
(`escrowTerms`, `released_reserve_exact`, `actual_issue_proceeds`);
Stage B3 `EscReplacementAndDistribution` (`ReserveFirst`, `topUp`,
`topUp_bounds`, `replacementSpend`, `operatingSurplus`,
`distributions_only_free`, `payout_before_reserve_unfunds`); Stage 1214
`ComputeSupplierOwnerLossPriority` (`Waterfall`, `operatingDue`,
`waterfall_exhausts`, `absolute_priority_form`); Stage 1149
`ComputeFirmBudgetPath` (`Budget`, `Budget.cash`, `Budget.reserve`,
`Budget.freeCash`, `horizon_accounting`, `reserve_accounting`,
`reserve_double_count`); Stage 1212 `OptimalComputeRetentionPayout`
(`reserve_first_constrains`); Stage 1211
`ComputeLiquidityCapitalCallEquilibrium` (`solvent_but_illiquid`).

**Status: PARTIAL.** The join is proved for the stated containers:
one enterprise, supplied terms, gate list, role holders, evidence
predicates, budget lines and priority order. Custody and authentication
of gate decisions are outside the model, as the escrow headers state;
who sets the gate list, quorum and deadlines, and how those rules are
amended, is Wave 9 governance. Receipts may be negative in Stage B1's
book (settled outage penalties can exceed settled job payments at a
date), so waterfall leg non-negativity is supplied where exhaustion is
stated, not derived.

**Not claimed.** That escrow gating is welfare-superior to the
alternatives, that any particular gate list is the right one, that
seeding the whole released operating cash as reserve is the optimal
retention policy (Stage 1212 prices that choice), or that a released
enterprise is solvent thereafter — solvency after release is the dated
budget's cumulative condition, not a consequence of release.
-/

namespace ComputeEscrowReserveWaterfall

open scoped BigOperators

/-- The joined state of the three containers: escrow terms and state,
initial subscriber cash, and the post-release operating budget. Validity
is the escrow invariant; the join equations seed budget opening cash and
opening reserve from released operating cash, each exactly once. Before
release operating cash is zero, so both seeds are zero however large the
locked escrow balance is. -/
structure EscrowReserveState (A : Type*) [Fintype A] where
  terms : PrimaryEscrow.Terms A
  cash : A → ℝ
  escrow : PrimaryEscrow.State A
  budget : ComputeFirmBudgetPath.Budget
  valid : PrimaryEscrow.Valid terms cash escrow
  join_cash : budget.cash0 = escrow.funds.operating
  join_reserve : budget.reserve0 = escrow.funds.operating

/-- Seed an operating budget from released operating cash: opening cash
and opening reserve are both the operating balance, the dated lines are
the supplied ones. Free cash at date zero is therefore zero; owners are
paid from receipts that arrive after release, not from the seed. -/
def seedBudget (operating : ℝ) (lines : ComputeFirmBudgetPath.Budget) :
    ComputeFirmBudgetPath.Budget :=
  { lines with cash0 := operating, reserve0 := operating }

/-- **Escrow lifecycle validity and guard availability.** Every reachable
state is valid; funding close, release and timeout cancellation are
available under their guards and preserve validity; a refund step with
funded entitlement and preserved validity exists exactly from a
cancelled state with units held, and cannot be repeated. -/
theorem escrow_lifecycle_valid {A : Type*} [Fintype A] [DecidableEq A]
    (T : PrimaryEscrow.Terms A) (consent settled : A → ℕ → ℕ → Prop)
    (cash : A → ℝ) (hc : ∀ a, 0 ≤ cash a) :
    (∀ s : PrimaryEscrow.State A,
      PrimaryEscrow.Reachable T consent settled cash s →
      PrimaryEscrow.Valid T cash s) ∧
    (∀ s : PrimaryEscrow.State A, PrimaryEscrow.Valid T cash s →
      s.phase = .collecting → PrimaryEscrow.totalUnits s.funds = T.cap →
      T.construction + T.reserve ≤ s.funds.escrow →
      s.now ≤ T.subscribeDeadline → .funding ∉ s.paused →
      PrimaryEscrow.Step T consent settled s (PrimaryEscrow.fund s) ∧
        PrimaryEscrow.Valid T cash (PrimaryEscrow.fund s)) ∧
    (∀ s : PrimaryEscrow.State A, PrimaryEscrow.Valid T cash s →
      s.phase = .funded → Finset.univ ⊆ s.approved →
      s.now ≤ T.releaseDeadline → .release ∉ s.paused →
      PrimaryEscrow.Step T consent settled s (PrimaryEscrow.release T s) ∧
        PrimaryEscrow.Valid T cash (PrimaryEscrow.release T s)) ∧
    (∀ s : PrimaryEscrow.State A,
      (s.phase = .collecting ∧ T.subscribeDeadline < s.now) ∨
        (s.phase = .funded ∧ T.releaseDeadline < s.now) →
      PrimaryEscrow.Step T consent settled s (PrimaryEscrow.cancel s)) ∧
    (∀ (s : PrimaryEscrow.State A) (a : A), PrimaryEscrow.Valid T cash s →
      PrimaryEscrow.CanRefund s a →
      PrimaryEscrow.Step T consent settled s (PrimaryEscrow.refund T s a) ∧
        T.price * (s.funds.units a : ℝ) ≤ s.funds.escrow ∧
        PrimaryEscrow.Valid T cash (PrimaryEscrow.refund T s a) ∧
        ¬ PrimaryEscrow.CanRefund (PrimaryEscrow.refund T s a) a) := by
  refine ⟨fun s hr =>
      PrimaryEscrow.reachable_valid T consent settled cash hc s hr,
    fun s hv hp hf hb ht hu =>
      PrimaryEscrow.funding_close_available T consent settled cash s hv hp hf
        hb ht hu,
    fun s hv hp he ht hu =>
      PrimaryEscrow.release_available T consent settled cash s hv hp he ht hu,
    fun s h =>
      PrimaryEscrow.timeout_cancellation_available T consent settled s h,
    fun s a hv h => ?_⟩
  obtain ⟨hstep, hfund, hvalid⟩ :=
    PrimaryEscrow.refund_available_and_funded T consent settled cash s a hv h
  exact ⟨hstep, hfund, hvalid, PrimaryEscrow.refund_not_repeatable T s a⟩

/-- **The release join identity.** At release: builder paid construction,
escrow empty, operating cash is price times cap less construction and
covers the reserve requirement, evidence complete before the deadline,
active units reconcile to the cap. The join equations seed the budget
exactly once — opening cash and opening reserve both equal operating
cash, free cash at date zero is zero — and the certificate ledger
carries ownership with zero operating cash, so released money is booked
in one container only. In formation-terms form, released operating cash
is exactly the plan buffer. -/
theorem release_join_identity {A : Type*} [Fintype A] [DecidableEq A]
    (X : EscrowReserveState A) (hp : X.escrow.phase = .released) (seed : A) :
    X.escrow.funds.builderPaid = X.terms.construction ∧
    X.terms.reserve ≤ X.escrow.funds.operating ∧
    X.escrow.funds.escrow = 0 ∧
    PrimaryEscrow.totalUnits X.escrow.funds = X.terms.cap ∧
    Finset.univ ⊆ X.escrow.releaseEvidence ∧
    X.escrow.releaseTime ≤ X.terms.releaseDeadline ∧
    X.escrow.funds.operating
      = X.terms.price * (X.terms.cap : ℝ) - X.terms.construction ∧
    X.budget.cash0 = X.escrow.funds.operating ∧
    X.budget.reserve0 = X.escrow.funds.operating ∧
    X.terms.reserve ≤ X.budget.reserve0 ∧
    X.budget.freeCash 0 = 0 ∧
    (∑ a, PrimaryEscrow.activeUnits X.escrow a) = X.terms.cap ∧
    FormationLedgerCore.Valid X.terms.cap
      (PrimaryEscrow.certificateLedger (R := Unit) X.terms X.escrow seed) ∧
    (PrimaryEscrow.certificateLedger (R := Unit) X.terms X.escrow seed).vault
      = 0 ∧
    (PrimaryEscrow.certificateLedger (R := Unit) X.terms X.escrow
      seed).received = 0 ∧
    (∀ (P : VoluntaryPrimaryMarket.Plan) (q : ℝ) (hq : 0 < q)
      (hf : VoluntaryPrimaryMarket.floorPrice P ≤ q)
      (issuer custodian verifier resolver : A) (cash' : A → ℝ)
      (s : PrimaryEscrow.State A),
      PrimaryEscrow.Valid
          (FormationEscrowConnection.escrowTerms P q hq hf issuer custodian
            verifier resolver) cash' s →
        s.phase = .released → s.funds.operating = P.buffer) := by
  obtain ⟨hbuilder, hreserve, hesc0, hcap, hevidence, htime⟩ :=
    PrimaryEscrow.released_construction_and_buffer X.terms X.cash X.escrow
      X.valid hp
  have hphase := X.valid.2
  simp only [PrimaryEscrow.PhaseSound, hp] at hphase
  have hc0 : X.budget.cash 0 = X.budget.cash0 := by
    simp [ComputeFirmBudgetPath.Budget.cash]
  have hr0 : X.budget.reserve 0 = X.budget.reserve0 := by
    simp [ComputeFirmBudgetPath.Budget.reserve]
  have hfree : X.budget.freeCash 0 = 0 := by
    unfold ComputeFirmBudgetPath.Budget.freeCash
    rw [hc0, hr0, X.join_cash, X.join_reserve, sub_self]
  obtain ⟨hvault, hreceived⟩ :=
    PrimaryEscrow.no_double_counted_operating_cash (R := Unit) X.terms
      X.escrow seed
  exact ⟨hbuilder, hreserve, hesc0, hcap, hevidence, htime,
    hphase.2.2.2.1, X.join_cash, X.join_reserve,
    by rw [X.join_reserve]; exact hreserve, hfree,
    PrimaryEscrow.released_ownership_reconciles X.terms X.cash X.escrow
      X.valid hp,
    PrimaryEscrow.released_ledger_valid (R := Unit) X.terms X.cash X.escrow
      seed X.valid hp,
    hvault, hreceived,
    fun P q hq hf issuer custodian verifier resolver cash' s hv hps =>
      FormationEscrowConnection.released_reserve_exact P q hq hf issuer
        custodian verifier resolver cash' s hv hps⟩

/-- **Reserve and waterfall joined after release.** Settled receipts
enter the Stage 1214 waterfall; the replacement leg is Stage B3's
required replacement spend, which under `ReserveFirst` is the reserve
earmarking and the capex line. Payments exhaust receipts and shortfall
exactly once, junior legs are paid only after senior legs are whole,
the top-up earmarks the smaller side, distributions come only from free
cash after the reserve, and paying the whole surplus out unfunds
replacement in finite time. Leg non-negativity is supplied: Stage B1
receipts may be negative at a date. -/
theorem reserve_waterfall_join {P H : Type*} [Fintype H]
    (b : RecognisedReceipts.DatedBook P)
    (lines : ComputeFirmBudgetPath.Budget)
    (q : ℝ) (Kc δw δr δo : ℕ → ℝ)
    (hpolicy : EscReplacementAndDistribution.ReserveFirst lines q Kc δw δr δo)
    (t : ℕ) (w : ComputeSupplierOwnerLossPriority.Waterfall)
    (hwR : w.receipts = RecognisedReceipts.receipts b t)
    (hwS : w.supplierDue
      = ComputeSupplierOwnerLossPriority.operatingDue lines t)
    (hwP : w.replacementDue
      = EscReplacementAndDistribution.replacementSpend q Kc δw δr δo t)
    (hwO : w.ownerDue = lines.distributions t)
    (hr : 0 ≤ w.receipts) (hs : 0 ≤ w.supplierDue)
    (hp : 0 ≤ w.replacementDue) (ho : 0 ≤ w.ownerDue)
    (α : H → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
    (xs : List ℝ) (hd0 : 0 ≤ lines.distributions t)
    (hd : lines.distributions t
      ≤ (EscFinancedProject.escBudget b lines).freeCash t
        - FormationLedgerCore.bufferNeeded xs) :
    w.receipts = RecognisedReceipts.receipts b t ∧
    w.supplierDue
      = ComputeSupplierOwnerLossPriority.operatingDue lines t ∧
    w.replacementDue
      = EscReplacementAndDistribution.replacementSpend q Kc δw δr δo t ∧
    w.ownerDue = lines.distributions t ∧
    ComputeSupplierOwnerLossPriority.paySupplier w
        + ComputeSupplierOwnerLossPriority.payReplacement w
        + ComputeSupplierOwnerLossPriority.payOwner w
      = min w.receipts (w.supplierDue + w.replacementDue + w.ownerDue) ∧
    (w.supplierDue - ComputeSupplierOwnerLossPriority.paySupplier w)
        + (w.replacementDue
          - ComputeSupplierOwnerLossPriority.payReplacement w)
        + (w.ownerDue - ComputeSupplierOwnerLossPriority.payOwner w)
      = max (w.supplierDue + w.replacementDue + w.ownerDue - w.receipts) 0 ∧
    w.replacementDue = lines.reserveIn t ∧
    w.replacementDue = lines.capex t ∧
    lines.reserveDraw t = lines.capex t ∧
    lines.financeIn t = 0 ∧
    ComputeSupplierOwnerLossPriority.payReplacement w ≤ w.replacementDue ∧
    (w.supplierDue + w.replacementDue ≤ w.receipts →
      ComputeSupplierOwnerLossPriority.payReplacement w = w.replacementDue) ∧
    (0 < ComputeSupplierOwnerLossPriority.payReplacement w →
      ComputeSupplierOwnerLossPriority.paySupplier w = w.supplierDue) ∧
    (0 < ComputeSupplierOwnerLossPriority.payOwner w →
      ComputeSupplierOwnerLossPriority.paySupplier w = w.supplierDue ∧
        ComputeSupplierOwnerLossPriority.payReplacement w
          = w.replacementDue) ∧
    (∀ freeCash obligation reserve : ℝ,
      0 ≤ EscReplacementAndDistribution.topUp freeCash obligation reserve ∧
        EscReplacementAndDistribution.topUp freeCash obligation reserve
          ≤ max freeCash 0 ∧
        EscReplacementAndDistribution.topUp freeCash obligation reserve
          ≤ max (obligation - reserve) 0 ∧
        (max freeCash 0 ≤ max (obligation - reserve) 0 →
          EscReplacementAndDistribution.topUp freeCash obligation reserve
            = max freeCash 0) ∧
        (max (obligation - reserve) 0 ≤ max freeCash 0 →
          EscReplacementAndDistribution.topUp freeCash obligation reserve
            = max (obligation - reserve) 0)) ∧
    lines.distributions t
        ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧
    FormationLedgerCore.CashSafe
        ((EscFinancedProject.escBudget b lines).freeCash t
          - lines.distributions t) xs ∧
    (∑ i, α i * lines.distributions t) = lines.distributions t ∧
    (∀ i, 0 ≤ α i * lines.distributions t) ∧
    (∀ {c Q : ℝ}, 0 < c → 0 ≤ Q → ∀ k n : ℕ,
      (∀ s, lines.distributions s
        = EscReplacementAndDistribution.operatingSurplus b lines s) →
      (∀ s, c ≤ lines.capex s) →
      (∀ s, lines.financeIn s = 0) →
      (∀ s, lines.resaleProceeds s = 0) →
      (∀ Th : ℕ, (EscFinancedProject.escBudget b lines).cash Th
          ≤ lines.cash0 - Th * c) ∧
        (∃ Th : ℕ, ¬ (EscFinancedProject.escBudget b lines).Solvent Th) ∧
        FormationLedgerCore.bufferNeeded
          (ComputeLifecycleFinance.life k 0 Q n) = n * Q) := by
  obtain ⟨hexhaust, hshort, -⟩ :=
    ComputeSupplierOwnerLossPriority.waterfall_exhausts.{0} w hr hs hp ho
  obtain ⟨hpri1, hpri2, -⟩ :=
    ComputeSupplierOwnerLossPriority.absolute_priority_form w hp ho
  obtain ⟨hfree, hsafe, hsplit, hnonneg⟩ :=
    EscReplacementAndDistribution.distributions_only_free (P := P)
      (H := H) (b := b) (lines := lines) α hα hsum t xs hd0 hd
  obtain ⟨-, -, -, -, -, -, hunfund⟩ :=
    OptimalComputeRetentionPayout.reserve_first_constrains (P := P)
      (H := H) (b := b) (lines := lines) α hα hsum t xs hd0 hd
  refine ⟨hwR, hwS, hwP, hwO, hexhaust, hshort, ?_, ?_,
    (hpolicy t).2.1, (hpolicy t).2.2.2, ?_, ?_, hpri1, hpri2,
    fun fc ob res => EscReplacementAndDistribution.topUp_bounds fc ob res,
    hfree, hsafe, hsplit, hnonneg, hunfund⟩
  · rw [hwP]; exact (hpolicy t).1.symm
  · rw [hwP]; exact (hpolicy t).2.2.1.symm
  · show min w.replacementDue (max (w.receipts - w.supplierDue) 0)
        ≤ w.replacementDue
    exact min_le_left _ _
  · intro hcover
    show min w.replacementDue (max (w.receipts - w.supplierDue) 0)
      = w.replacementDue
    exact min_eq_left (le_max_of_le_left (by linarith))

/-- **Gates block release.** Before release, operating cash and
builder-paid are zero and no ownership is active, whatever the escrow
balance: the enterprise is funded on paper and illiquid in fact. A
missing or revoked gate, a paused release, or a passed deadline each
falsify one release guard while governance actions leave funds and
validity untouched. Stage 1211's solvent-but-illiquid budget is the
same shape after release. -/
theorem gates_block_release {A : Type*} [Fintype A]
    (T : PrimaryEscrow.Terms A) (cash : A → ℝ)
    (s : PrimaryEscrow.State A) (hv : PrimaryEscrow.Valid T cash s)
    (hphase : s.phase = .collecting ∨ s.phase = .funded
      ∨ s.phase = .cancelled) :
    s.funds.operating = 0 ∧ s.funds.builderPaid = 0 ∧
    (∀ a, PrimaryEscrow.activeUnits s a = 0) ∧
    (∀ g : PrimaryEscrow.Gate, g ∉ s.approved →
      ¬ Finset.univ ⊆ s.approved) ∧
    (∀ g : PrimaryEscrow.Gate,
      ¬ Finset.univ ⊆ (PrimaryEscrow.revoke s g).approved ∧
        (PrimaryEscrow.revoke s g).funds = s.funds ∧
        PrimaryEscrow.Valid T cash (PrimaryEscrow.revoke s g)) ∧
    (.release ∈ (PrimaryEscrow.pause s .release).paused ∧
      (PrimaryEscrow.pause s .release).funds = s.funds ∧
      PrimaryEscrow.Valid T cash (PrimaryEscrow.pause s .release)) ∧
    (T.releaseDeadline < s.now → ¬ s.now ≤ T.releaseDeadline) ∧
    (∀ (gs : Finset PrimaryEscrow.Gate) (g : PrimaryEscrow.Gate)
      (a : PrimaryEscrow.Action) (t : ℕ),
      PrimaryEscrow.Valid T cash (PrimaryEscrow.attest s gs) ∧
        PrimaryEscrow.Valid T cash (PrimaryEscrow.revoke s g) ∧
        PrimaryEscrow.Valid T cash (PrimaryEscrow.pause s a) ∧
        PrimaryEscrow.Valid T cash (PrimaryEscrow.resolve s a) ∧
        PrimaryEscrow.Valid T cash (PrimaryEscrow.tick s t)) ∧
    (∀ {S : Type*} [Fintype S] (b : ComputeFirmBudgetPath.Budget)
      (Th t : ℕ) (need R P cap : ℝ) (ψ cf : S → ℝ),
      (∀ x, 0 < ψ x) → (∀ x, 0 ≤ cf x) → ∀ s₀ : S, 0 < cf s₀ →
      (∀ u ≤ Th, 0 ≤ b.cash0 + ∑ x ∈ Finset.range u, b.net x) →
      R + P + cap < need →
      b.Solvent Th ∧ ¬ need ≤ R + P + cap ∧
        0 < RiskAdjustedComputeEquityValuation.equityValue ψ cf ∧
        b.freeCash t = b.cash t - b.reserve t) := by
  have hzero : s.funds.operating = 0 ∧ s.funds.builderPaid = 0 := by
    rcases hphase with hp | hp | hp
    · have hh := hv.2
      simp only [PrimaryEscrow.PhaseSound, hp] at hh
      exact hh
    · have hh := hv.2
      simp only [PrimaryEscrow.PhaseSound, hp] at hh
      exact ⟨hh.1, hh.2.1⟩
    · have hh := hv.2
      simp only [PrimaryEscrow.PhaseSound, hp] at hh
      exact hh
  have hnotrel : s.phase ≠ .released := by
    rcases hphase with hp | hp | hp <;> rw [hp] <;> decide
  refine ⟨hzero.1, hzero.2,
    fun a => PrimaryEscrow.no_active_ownership_before_release s hnotrel a,
    fun g hg hsub => hg (hsub (Finset.mem_univ g)),
    fun g => ⟨fun h =>
        (Finset.mem_erase.mp (h (Finset.mem_univ g))).1 rfl, rfl,
      (PrimaryEscrow.governance_valid T cash s hv ∅ g .release 0).2.1⟩,
    ⟨Finset.mem_insert_self .release s.paused, rfl,
      (PrimaryEscrow.governance_valid T cash s hv ∅ .identity .release
        0).2.2.1⟩,
    fun h hle => by linarith,
    fun gs g a t => PrimaryEscrow.governance_valid T cash s hv gs g a t,
    fun {S} _ b Th t need R P cap ψ cf hψ hcf s₀ hs₀ hsolv hneed =>
      ComputeLiquidityCapitalCallEquilibrium.solvent_but_illiquid (S := S)
        b Th t need R P cap ψ cf hψ hcf s₀ hs₀ hsolv hneed⟩

/-- **Many-buyer regression.** Constructed subscription histories reach
release with exact accounting and seed the budget with zero free cash;
one buyer recovers the single-project release form; zero subscribers
can neither release nor close funding; formation issue proceeds are
exactly construction quote plus buffer, so the escrowed total is the
construction payment plus the reserve seed and nothing else. -/
theorem many_buyer_regression {A : Type*} [Fintype A] [DecidableEq A]
    (T : PrimaryEscrow.Terms A) (cash : A → ℝ) (n r : A → ℕ)
    (consent settled : A → ℕ → ℕ → Prop)
    (hc : ∀ a, 0 ≤ cash a) (hafford : ∀ a, T.price * (n a : ℝ) ≤ cash a)
    (htotal : (∑ a, n a) = T.cap) (hr : Function.Injective r)
    (hevidence : ∀ a, 0 < n a → consent a (n a) (r a) ∧ settled a (n a) (r a))
    (hbudget : T.construction + T.reserve ≤ T.price * (T.cap : ℝ))
    (lines : ComputeFirmBudgetPath.Budget) :
    (∃ s : PrimaryEscrow.State A,
      PrimaryEscrow.Reachable T consent settled cash s ∧
        PrimaryEscrow.Valid T cash s ∧ s.phase = .released ∧
        (∀ a, PrimaryEscrow.activeUnits s a = n a) ∧
        s.funds.builderPaid = T.construction ∧
        s.funds.operating = T.price * (T.cap : ℝ) - T.construction ∧
        s.funds.escrow = 0 ∧
        (seedBudget s.funds.operating lines).cash0 = s.funds.operating ∧
        (seedBudget s.funds.operating lines).reserve0 = s.funds.operating ∧
        (seedBudget s.funds.operating lines).freeCash 0 = 0) ∧
    (∀ (T₁ : PrimaryEscrow.Terms Unit) (cash₁ : Unit → ℝ)
      (n₁ r₁ : Unit → ℕ) (consent₁ settled₁ : Unit → ℕ → ℕ → Prop),
      (∀ a, 0 ≤ cash₁ a) →
      (∀ a, T₁.price * (n₁ a : ℝ) ≤ cash₁ a) →
      (∑ a, n₁ a) = T₁.cap → Function.Injective r₁ →
      (∀ a, 0 < n₁ a →
        consent₁ a (n₁ a) (r₁ a) ∧ settled₁ a (n₁ a) (r₁ a)) →
      T₁.construction + T₁.reserve ≤ T₁.price * (T₁.cap : ℝ) →
      ∃ s : PrimaryEscrow.State Unit,
        PrimaryEscrow.Reachable T₁ consent₁ settled₁ cash₁ s ∧
          PrimaryEscrow.Valid T₁ cash₁ s ∧ s.phase = .released ∧
          PrimaryEscrow.activeUnits s () = n₁ ()) ∧
    (∀ s : PrimaryEscrow.State A, PrimaryEscrow.Valid T cash s →
      PrimaryEscrow.totalUnits s.funds = 0 →
      s.phase ≠ .released ∧ ¬ PrimaryEscrow.totalUnits s.funds = T.cap) ∧
    (∀ {I : Type*} [Fintype I] (P : VoluntaryPrimaryMarket.Plan)
      (H : I → PrimaryLogDemand.Household) (q : ℝ) (a : I → ℝ),
      VoluntaryPrimaryMarket.Equilibrium P H q a →
      (∑ i, q * a i)
        = VoluntaryPrimaryMarket.constructionQuote P q + P.buffer) := by
  obtain ⟨s, hreach, hvalid, hphase, hactive, hbuilder, hoperating,
    hesc0⟩ :=
    ManyBuyerEscrow.release_many T cash n r consent settled hc hafford
      htotal hr hevidence hbudget
  refine ⟨⟨s, hreach, hvalid, hphase, hactive, hbuilder, hoperating, hesc0,
      rfl, rfl, ?_⟩, ?_, ?_,
    fun {I} _ P H q a he =>
      FormationEscrowConnection.actual_issue_proceeds (I := I) P H q a he⟩
  · simp [seedBudget, ComputeFirmBudgetPath.Budget.freeCash,
      ComputeFirmBudgetPath.Budget.cash, ComputeFirmBudgetPath.Budget.reserve]
  · intro T₁ cash₁ n₁ r₁ consent₁ settled₁ hc₁ hafford₁ htotal₁ hr₁
      hevidence₁ hbudget₁
    obtain ⟨s₁, hreach₁, hvalid₁, hphase₁, hactive₁, -, -, -⟩ :=
      ManyBuyerEscrow.release_many T₁ cash₁ n₁ r₁ consent₁ settled₁ hc₁
        hafford₁ htotal₁ hr₁ hevidence₁ hbudget₁
    exact ⟨s₁, hreach₁, hvalid₁, hphase₁, hactive₁ ()⟩
  · intro s₀ hv₀ hz
    constructor
    · intro hp
      have hh :=
        (PrimaryEscrow.released_construction_and_buffer T cash s₀ hv₀
          hp).2.2.2.1
      rw [hz] at hh
      have hcap := T.cap_pos
      omega
    · rw [hz]
      exact (Nat.pos_iff_ne_zero.mp T.cap_pos).symm

/-- **Conservation across containers.** Escrow-phase conservation and
operating-phase cash and reserve accounting are one statement across
the release boundary once the join equations identify opening budget
cash and reserve with released operating cash. The reserve is an
earmarking inside cash throughout; cash plus reserve is not a conserved
quantity and is never stated as one. -/
theorem conservation_across_containers {A : Type*} [Fintype A]
    (X : EscrowReserveState A) (hp : X.escrow.phase = .released)
    (Th : ℕ) :
    (∑ a, X.escrow.funds.wallet a) + X.escrow.funds.escrow
        + X.escrow.funds.operating + X.escrow.funds.builderPaid
      = ∑ a, X.cash a ∧
    X.budget.cash Th + ∑ t ∈ Finset.range Th,
        (X.budget.inputCost t + X.budget.wages t + X.budget.maintenance t
          + X.budget.capex t + X.budget.distributions t)
      = X.budget.cash0 + ∑ t ∈ Finset.range Th,
          (X.budget.receipts t + X.budget.resaleProceeds t
            + X.budget.financeIn t) ∧
    X.budget.reserve Th + ∑ t ∈ Finset.range Th, X.budget.reserveDraw t
      = X.budget.reserve0 + ∑ t ∈ Finset.range Th, X.budget.reserveIn t ∧
    (∑ a, X.cash a)
      = (∑ a, X.escrow.funds.wallet a) + X.escrow.funds.builderPaid
        + X.budget.cash Th
        + (∑ t ∈ Finset.range Th,
            (X.budget.inputCost t + X.budget.wages t + X.budget.maintenance t
              + X.budget.capex t + X.budget.distributions t))
        - (∑ t ∈ Finset.range Th,
            (X.budget.receipts t + X.budget.resaleProceeds t
              + X.budget.financeIn t)) ∧
    X.budget.reserve Th + ∑ t ∈ Finset.range Th, X.budget.reserveDraw t
      = X.escrow.funds.operating
        + ∑ t ∈ Finset.range Th, X.budget.reserveIn t := by
  have h1 := PrimaryEscrow.total_cash_conservation X.terms X.cash X.escrow
    X.valid
  have hesc0 :=
    (PrimaryEscrow.released_construction_and_buffer X.terms X.cash X.escrow
      X.valid hp).2.2.1
  have h2 := ComputeFirmBudgetPath.horizon_accounting (b := X.budget) Th
  have h3 := ComputeFirmBudgetPath.reserve_accounting (b := X.budget) Th
  exact ⟨h1, h2, h3, by linarith [h1, h2, hesc0, X.join_cash],
    by linarith [h3, X.join_reserve]⟩

/-- **NEGATIVE: escrow is not reserve.** Before release the escrow
balance is exactly the subscribers' refund entitlement and operating
cash is zero, so the reserve seeded from operating cash is zero however
large the locked balance. Counting the same escrow cash as both budget
cash and budget reserve, and distributing against the sum, drives
closing cash to minus the escrow balance and breaks solvency: the cash
that collateralises refunds cannot simultaneously fund replacement. -/
theorem escrow_not_reserve {A : Type*} [Fintype A]
    (T : PrimaryEscrow.Terms A) (cash : A → ℝ)
    (s : PrimaryEscrow.State A) (hv : PrimaryEscrow.Valid T cash s)
    (hphase : s.phase = .collecting ∨ s.phase = .funded)
    (hunits : 0 < PrimaryEscrow.totalUnits s.funds) (a : A)
    (ha : 0 < s.funds.units a) (lines : ComputeFirmBudgetPath.Budget) :
    s.funds.operating = 0 ∧ s.funds.builderPaid = 0 ∧
    0 < s.funds.escrow ∧
    s.funds.escrow = T.price * (PrimaryEscrow.totalUnits s.funds : ℝ) ∧
    0 < T.price * (s.funds.units a : ℝ) ∧
    T.price * (s.funds.units a : ℝ) ≤ s.funds.escrow ∧
    (seedBudget s.funds.operating lines).reserve0 = 0 ∧
    (∀ budget : ComputeFirmBudgetPath.Budget,
      budget.cash0 = s.funds.escrow → budget.reserve0 = s.funds.escrow →
      budget.distributions 0
        = budget.cash 0 + budget.reserve 0 + budget.receipts 0
          + budget.resaleProceeds 0 + budget.financeIn 0
          - budget.inputCost 0 - budget.wages 0 - budget.maintenance 0
          - budget.capex 0 →
      budget.cash 0 = s.funds.escrow ∧
        budget.cash 1 = -s.funds.escrow ∧ ¬ budget.Solvent 1) := by
  have hzero : s.funds.operating = 0 ∧ s.funds.builderPaid = 0 := by
    rcases hphase with hp | hp
    · have hh := hv.2
      simp only [PrimaryEscrow.PhaseSound, hp] at hh
      exact hh
    · have hh := hv.2
      simp only [PrimaryEscrow.PhaseSound, hp] at hh
      exact ⟨hh.1, hh.2.1⟩
  have hesc : s.funds.escrow
      = T.price * (PrimaryEscrow.totalUnits s.funds : ℝ) := by
    have h := hv.1.cash_conserved
    rw [hzero.1, hzero.2] at h
    linarith
  have hpos : 0 < s.funds.escrow := by
    rw [hesc]
    exact mul_pos T.price_pos (by exact_mod_cast hunits)
  have hle : s.funds.units a ≤ PrimaryEscrow.totalUnits s.funds :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (s.funds.units i))
      (Finset.mem_univ a)
  have hrefund : T.price * (s.funds.units a : ℝ) ≤ s.funds.escrow := by
    rw [hesc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle)
      (le_of_lt T.price_pos)
  refine ⟨hzero.1, hzero.2, hpos, hesc,
    mul_pos T.price_pos (by exact_mod_cast ha), hrefund, hzero.1, ?_⟩
  intro budget hcash0 hreserve0 hdist
  have hr0 : budget.reserve 0 = s.funds.escrow := by
    simp [ComputeFirmBudgetPath.Budget.reserve, hreserve0]
  obtain ⟨-, hclose, hsolv⟩ :=
    ComputeFirmBudgetPath.reserve_double_count (b := budget) 0
      (by rw [hr0]; exact hpos) hdist
  rw [hr0] at hclose
  exact ⟨by simp [ComputeFirmBudgetPath.Budget.cash, hcash0], hclose, hsolv⟩

/-- **NEGATIVE: gates are vetoes.** One revocation falsifies the
all-gates release guard and one pause falsifies the unpaused guard,
with funds, phase and validity unchanged; pausing a different action
does not block release, and attestation restores the guard. The
verifier and resolver roles in the escrow step rules therefore hold
unilateral blocking power over release timing: escrow safety is bought
with concentrated veto power, governed in Wave 9, not assumed benign. -/
theorem gates_are_vetoes {A : Type*} [Fintype A]
    (T : PrimaryEscrow.Terms A) (cash : A → ℝ)
    (s : PrimaryEscrow.State A) (hv : PrimaryEscrow.Valid T cash s) :
    (∀ g : PrimaryEscrow.Gate,
      ¬ Finset.univ ⊆ (PrimaryEscrow.revoke s g).approved ∧
        (PrimaryEscrow.revoke s g).funds = s.funds ∧
        (PrimaryEscrow.revoke s g).phase = s.phase ∧
        PrimaryEscrow.Valid T cash (PrimaryEscrow.revoke s g)) ∧
    (.release ∈ (PrimaryEscrow.pause s .release).paused ∧
      (PrimaryEscrow.pause s .release).funds = s.funds ∧
      (PrimaryEscrow.pause s .release).phase = s.phase ∧
      PrimaryEscrow.Valid T cash (PrimaryEscrow.pause s .release)) ∧
    (∀ a : PrimaryEscrow.Action, a ≠ .release →
      (.release ∈ (PrimaryEscrow.pause s a).paused
        ↔ .release ∈ s.paused)) ∧
    Finset.univ ⊆ (PrimaryEscrow.attest s Finset.univ).approved ∧
    (PrimaryEscrow.attest s Finset.univ).funds = s.funds := by
  refine ⟨fun g => ⟨?_, rfl, rfl, ?_⟩, ⟨?_, rfl, rfl, ?_⟩,
    fun a ha =>
      PrimaryEscrow.pause_only_named_action s a .release (Ne.symm ha),
    ?_, rfl⟩
  · intro h
    exact (Finset.mem_erase.mp (h (Finset.mem_univ g))).1 rfl
  · exact (PrimaryEscrow.governance_valid T cash s hv ∅ g .release 0).2.1
  · exact Finset.mem_insert_self .release s.paused
  · exact (PrimaryEscrow.governance_valid T cash s hv ∅ .identity .release
      0).2.2.1
  · exact Finset.subset_union_right

#print axioms ComputeEscrowReserveWaterfall.EscrowReserveState
#print axioms ComputeEscrowReserveWaterfall.seedBudget
#print axioms ComputeEscrowReserveWaterfall.escrow_lifecycle_valid
#print axioms ComputeEscrowReserveWaterfall.release_join_identity
#print axioms ComputeEscrowReserveWaterfall.reserve_waterfall_join
#print axioms ComputeEscrowReserveWaterfall.gates_block_release
#print axioms ComputeEscrowReserveWaterfall.many_buyer_regression
#print axioms ComputeEscrowReserveWaterfall.conservation_across_containers
#print axioms ComputeEscrowReserveWaterfall.escrow_not_reserve
#print axioms ComputeEscrowReserveWaterfall.gates_are_vetoes

end ComputeEscrowReserveWaterfall
