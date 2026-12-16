/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeEventRevenueLedger
import EndogenousComputeEvidenceQuality
import DynamicComputeRecognitionAppeals
import ComputeAuditBudgetEquilibrium
import ComputeCommonModeAttestationEquilibrium
import ContingentComputePaymentRights
import ComputeEscrowReserveWaterfall
import ComputeSettlementReplayConsistency
import ComputeClaimsFinanceabilityBridge
import EscReplacementAndDistribution
import EndogenousComputeSubscriptions
import ComputeEquityIssueClearing
import ComputeInvestmentFundingClearing
import RiskAdjustedComputeEquityValuation
import RecognisedReceipts
import EscFinancedProject
import ComputeFirmBudgetPath
import FormationLedgerCore
import EscPrimitives
import ComputeEventStateContracts
import RightsObligations
import EventHistory
import EvidenceMechanism
import EvidenceAdmission
import EvidenceGate
import CanonicalState
import AtomicEscrow
import EscrowSnapshot
import DisputeFinality
import EventEconomy
import ShockIncidence
import PrimaryEscrow
import AdversarialEvidenceGE
import ChallengeRound
import CoalitionChallenge
import ComputeReplacementPolicy
import NoArbitrageIssue

/-!
# ESC-derived compute finance equilibrium (Stage 1226)

Stages 1217–1225 built and priced the conversion layer: a dated revenue
ledger over many contracts (1217), evidence quality chosen at a cost
(1218), appeals with delay priced into funding (1219), an audit budget
that must itself be financed (1220), attestation under common-mode
correlation (1221), contingent payment rights (1222), escrow, reserve
and waterfall joined without double counting (1223), replayable
settlement separated from truth (1224), and recognised claims bridged
to financeability with a friction-priced haircut (1225). This stage
assembles those legs into a restricted equilibrium statement: given
supplied rules (quorum, window, appeal rule, gate list, priority),
chosen evidence quality and audit budget, an attestation regime,
escrow terms and state prices, there are subscription, issue, funding
and settlement allocations under which recognised work settles into
receipts that fund replacement and distribution. Assembly, not new
machinery; no complete-economy claim.

Recognised, settled and cash remain three different stocks. The
equilibrium bundle below carries settled receipts and primary issue
proceeds on the funding side only: recognised-but-unsettled claims,
secondary trade and right prices never appear as funding. Every
institutional gate is costed in the bundle — evidence cost, audit
budget, delay buffer and attestation buffer sum to the institutional
cost, and its share of settled receipts is the price of conversion
made explicit. Who bears that cost is the supplied incidence
assignment, restated in the accounting, not derived.

**Results.**

* `esc_equilibrium_exists_restricted`: under the stage conditions —
  optimal evidence quality exists (Stage 1218), the deterrence budget
  is financed (Stage 1220), the subscription clearing range is
  nonempty (Stage 1207), subscriber cash clears the issue at the
  no-arbitrage price (Stage 1208), the project is financeable at the
  Stage 1225 bridge test, and escrow has released with free cash zero
  at date zero (Stage 1223) — an equilibrium bundle exists, with
  quality at the Stage 1218 optimum, audit budget at the deterrence
  spend, subscriptions, proceeds and buffer at their stage values,
  and the aggregate funding identity holding. Constructive assembly;
  no new fixed-point argument.
* `equilibrium_accounting`: at equilibrium, operating cost,
  replacement, distribution and institutional cost exhaust settled
  receipts plus primary proceeds exactly; distribution is the
  residual after operating cost, replacement and institutional cost,
  so replacement is funded before distribution in the identity;
  proceeds do not exceed subscriptions; the buffer splits into delay
  and attestation parts; distributions come only from free cash after
  the buffer with shares exhausting them (Stage B3
  `distributions_only_free`); contingent rights exhaust receipt value
  at state prices (Stage 1210 `value_state_price`); and replacement
  holds the compute stock exactly when investment meets the required
  rate (Stage 1209 `replacement_funded_at_clearing`).
* `institutional_cost_share`: total conversion cost is evidence plus
  audit plus delay buffer plus attestation buffer; its share of
  settled receipts is derived, weakly increasing in the cost at fixed
  receipts, below one when cost is below receipts, and zero at zero
  friction; each component is bounded by the total at non-negative
  other components, so the incidence assignment is a decomposition of
  a proved total. The zero-friction boundary is Stage B3
  `esc_project_milestone` for one project: solvency, stock held at
  replacement, and construction plus reserve plus buffer inside
  subscriptions.
* `acceptance_tests_wave8`: the wave's headline legs in one statement
  — ledger telescope (1217), optimal quality (1218), appeal decay and
  finality (1219), deterrence budget exact (1220), attestation floor
  and bribery bound (1221), contingent rights default-free (1222),
  escrow release join (1223), replay determinism and retry
  idempotence (1224), financeability haircut (1225) — with
  regressions: one project recovers Stage B3, zero initial error
  stays zero, zero common-mode correlation recovers vanishing joint
  error, and one book recovers Stage B2 `financeable_from_activity`.
* `worked_example_esc_finance`: explicit parameters continuing the
  Stage B1–B3 lineage. Quality `3 / 4`; audit spend at the deterrence
  threshold is exactly `1` (gain `2`, penalty `2`, unit cost `1`);
  one appeal round takes residual error from `1 / 2` to `1 / 4`; two
  contracts of `5` and `3` settle `8` at date one, and the `5`
  contract is a certified false job whose receipts are exactly `5`,
  priced in the example rather than assumed away; subscriptions `10`
  finance construction `5`, reserve `3` and haircut `2` on settled
  flows `[-2, 2]`; escrow at price `2`, cap `5`, construction `6`
  releases with operating cash `4` and escrow empty; the bundle has
  settled receipts `16`, proceeds `4`, operating cost `6`,
  replacement `4`, distribution `6`, institutional cost `4` and cost
  share `1 / 4`, buffer `2` split evenly between delay and
  attestation.
* `boundaries_wave8` (NEGATIVE, bundled): ledger not cash, duplicate
  events double count, quality not truth, perfect evidence not free,
  appeals delay funding, late truth unpaid, underfunded audit
  theatre, audit not self-financing, more attesters not more safety,
  quorum not truth, contingent right not cash, fixed right
  reintroduces default, escrow not reserve, gates are vetoes, replay
  not truth, consistency not liveness, recognised not financeable,
  haircut cannot be waived. Retained opens: governance of the
  recognition, audit and appeal rules themselves (Wave 9), general
  equilibrium existence with production (Stage 1244), metering truth,
  and almost-sure ruin. No complete-ESC-economy claim; the
  equilibrium is restricted-form given supplied rules and prices.

**Built on.** Stage 1217 (`ComputeEventRevenueLedger.ledger_telescope`,
`ledger_not_cash`, `duplicate_event_double_counts`), Stage 1218
(`EndogenousComputeEvidenceQuality.optimal_quality_exists`,
`quality_not_truth`, `perfect_evidence_not_free`), Stage 1219
(`DynamicComputeRecognitionAppeals.appeal_error_decay`,
`finality_bounds_correction`, `appeals_delay_funding`,
`late_truth_unpaid`), Stage 1220
(`ComputeAuditBudgetEquilibrium.deterrence_budget_exact`,
`underfunded_audit_theatre`, `audit_not_self_financing`), Stage 1221
(`ComputeCommonModeAttestationEquilibrium.attestation_floor`,
`bribery_bound`, `more_attesters_not_more_safety`, `quorum_not_truth`),
Stage 1222 (`ContingentComputePaymentRights.contingent_never_defaults`,
`contingent_right_not_cash`, `fixed_right_reintroduces_default`),
Stage 1223 (`ComputeEscrowReserveWaterfall.release_join_identity`,
`many_buyer_regression`, `escrow_not_reserve`, `gates_are_vetoes`),
Stage 1224 (`ComputeSettlementReplayConsistency.replay_deterministic`,
`retry_idempotent`, `replay_not_truth`, `consistency_not_liveness`),
Stage 1225 (`ComputeClaimsFinanceabilityBridge.claims_financeable_iff`,
`recognised_not_financeable`, `haircut_cannot_be_waived`), Stage B3
(`EscReplacementAndDistribution.esc_project_milestone`,
`distributions_only_free`), Stage B2
(`EscFinancedProject.financeable_from_activity`), Stage 1207
(`EndogenousComputeSubscriptions.subscription_clearing_exists`),
Stage 1208 (`ComputeEquityIssueClearing.issue_clears_at_pstar`),
Stage 1209 (`ComputeInvestmentFundingClearing.replacement_funded_at_clearing`),
Stage 1210 (`RiskAdjustedComputeEquityValuation.value_state_price`).

**Status: PARTIAL.** The assembly, accounting, cost share, acceptance
legs and worked example are proved for supplied rules, prices,
parameters and incidence assignments. Existence is restricted-form:
the hypotheses are exactly the stage clearing conditions, and no new
fixed-point argument is made. Rule governance is Wave 9, general
existence with production is Stage 1244, and no stage proves the
underlying metering honest — the worked example prices a false job
inside the equilibrium rather than excluding it.

**Not claimed.** That the supplied rules are the right rules, that the
incidence assignment is fair, that conversion cost can be driven to
zero at positive receipts, or any number about a real economy.
-/

namespace ESCDerivedComputeFinanceEquilibrium

open scoped BigOperators

/-- The equilibrium bundle: chosen evidence quality, financed audit
budget, subscriptions raised, primary issue proceeds, the buffer
settled timing forces, settled receipts, and the uses those receipts
and proceeds fund — operating cost, replacement, distribution — with
the institutional cost components carried separately so their total
and incidence are theorems. Each field on its own line with its own
type. -/
structure EscFinanceEquilibrium where
  quality : ℝ
  auditBudget : ℝ
  subscriptions : ℝ
  proceeds : ℝ
  buffer : ℝ
  receipts : ℝ
  operatingCost : ℝ
  replacement : ℝ
  distribution : ℝ
  evidenceCost : ℝ
  delayBuffer : ℝ
  attestationBuffer : ℝ

/-- Total conversion cost: evidence, audit, delay buffer and
attestation buffer. Every gate between work and settled cash is
booked exactly once. -/
def institutionalCost (e : EscFinanceEquilibrium) : ℝ :=
  e.evidenceCost + e.auditBudget + e.delayBuffer + e.attestationBuffer

/-- The institutional cost share of settled receipts: the price of
conversion as a fraction of what conversion delivers. -/
noncomputable def costShare (e : EscFinanceEquilibrium) : ℝ :=
  institutionalCost e / e.receipts

/-- Equilibrium, restricted form: quality in range, audit budget
non-negative, primary proceeds inside subscriptions, buffer split
into delay and attestation parts, and the aggregate funding identity
— operating cost, replacement, distribution and institutional cost
exhaust settled receipts plus primary proceeds, with replacement
inside settled receipts and distribution non-negative, so
distribution is the residual after replacement. Recognised claims,
secondary trade and right prices do not appear on the funding side. -/
def IsEscEquilibrium (e : EscFinanceEquilibrium) : Prop :=
  (0 ≤ e.quality ∧ e.quality ≤ 1) ∧
  0 ≤ e.auditBudget ∧
  e.proceeds ≤ e.subscriptions ∧
  e.buffer = e.delayBuffer + e.attestationBuffer ∧
  e.operatingCost + e.replacement + e.distribution + institutionalCost e
    = e.receipts + e.proceeds ∧
  e.replacement ≤ e.receipts ∧
  0 ≤ e.distribution

/-- **Restricted equilibrium existence by assembly.** Given optimal
evidence quality (Stage 1218), a financed deterrence budget (Stage
1220), a nonempty subscription clearing range (Stage 1207), an issue
clearing at the no-arbitrage price (Stage 1208), financeability at
the bridge test (Stage 1225), released escrow (Stage 1223), and the
aggregate funding identity at the supplied uses, an equilibrium
bundle exists at exactly those stage values. The hypotheses are the
stage conditions, listed; no new fixed-point argument is made. -/
theorem esc_equilibrium_exists_restricted
    (ev : EndogenousComputeEvidenceQuality.EvidenceChoice)
    (ha : 0 < ev.a) (hcost : Continuous ev.cost)
    {ι J A : Type*} [Fintype ι] [Fintype J] [Fintype A] [DecidableEq A]
    (m : ComputeAuditBudgetEquilibrium.AuditMarket ι)
    (hF : 0 < m.penalty) (hg : ∀ i, 0 ≤ m.gain i) (hc : 0 ≤ m.unitCost)
    (hbudget : m.unitCost * (∑ i, m.gain i) / m.penalty ≤ m.budget)
    (mk : EndogenousComputeSubscriptions.SubscriptionMarket J)
    (hagg : 0 < ∑ i, mk.saving i)
    (hrange : mk.retained ≤ mk.sought
      ∧ mk.sought ≤ mk.retained + ∑ i, mk.saving i)
    (issue : ComputeEquityIssueClearing.EquityIssue)
    (hgi : 0 < issue.gi) (hlam : 0 < issue.lam) (hlam1 : issue.lam ≤ 1)
    (hcash : issue.lam * issue.gi
        * NoArbitrageIssue.pstar issue.V0 issue.gi issue.lam
      ≤ issue.cash)
    (f : ComputeClaimsFinanceabilityBridge.ClaimsFinanceability)
    (hfin : ComputeClaimsFinanceabilityBridge.financeable f)
    (hproc : ComputeEquityIssueClearing.proceeds issue ≤ f.subscriptions)
    (X : ComputeEscrowReserveWaterfall.EscrowReserveState A)
    (hp : X.escrow.phase = .released) (seed : A)
    (receipts operating replacement distribution evidenceCost
      delayBuffer attestationBuffer : ℝ)
    (hbuffer : ComputeClaimsFinanceabilityBridge.haircut f
      = delayBuffer + attestationBuffer)
    (hidentity : operating + replacement + distribution
        + (evidenceCost
          + ComputeAuditBudgetEquilibrium.auditSpend m
              (ComputeAuditBudgetEquilibrium.requiredAudit m)
          + delayBuffer + attestationBuffer)
      = receipts + ComputeEquityIssueClearing.proceeds issue)
    (hrepl : replacement ≤ receipts) (hdist : 0 ≤ distribution) :
    ∃ e : EscFinanceEquilibrium, IsEscEquilibrium e ∧
      (∀ σ ∈ Set.Icc (0 : ℝ) 1,
        EndogenousComputeEvidenceQuality.netEvidenceValue ev σ
          ≤ EndogenousComputeEvidenceQuality.netEvidenceValue ev e.quality) ∧
      e.auditBudget = ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m) ∧
      e.auditBudget ≤ m.budget ∧
      e.subscriptions = f.subscriptions ∧
      e.proceeds = ComputeEquityIssueClearing.proceeds issue ∧
      e.buffer = ComputeClaimsFinanceabilityBridge.haircut f ∧
      f.construction + f.reserve + e.buffer ≤ e.subscriptions ∧
      ComputeEquityIssueClearing.issuePrice issue
        = NoArbitrageIssue.pstar issue.V0 issue.gi issue.lam ∧
      (∃ b, 0 ≤ b ∧ b ≤ 1 ∧
        EndogenousComputeSubscriptions.Clears (ι := J)
          ⟨mk.saving, fun _ => b, mk.retained, mk.sought⟩) ∧
      X.budget.freeCash 0 = 0 ∧ X.terms.reserve ≤ X.budget.reserve0 := by
  obtain ⟨σs, hσs, hmax⟩ :=
    (EndogenousComputeEvidenceQuality.optimal_quality_exists
      (π := 0) (d := 0) (w := 0) (B := 0) (k := 1)
      ev ha (le_refl 0) one_pos hcost).2.1
  have hspend : ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m) ≤ m.budget :=
    (ComputeAuditBudgetEquilibrium.deterrence_budget_exact (ι := ι)
      m hF hg hc).1.mpr hbudget
  have hspend0 : 0 ≤ ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m) := by
    unfold ComputeAuditBudgetEquilibrium.auditSpend
      ComputeAuditBudgetEquilibrium.requiredAudit
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg hc (div_nonneg (hg i) hF.le)
  have hfin' := (ComputeClaimsFinanceabilityBridge.claims_financeable_iff.{0, 0, 0, 0, 0, 0, 0}
    f).1.mp hfin
  have hprice := (ComputeEquityIssueClearing.issue_clears_at_pstar
    issue hgi hlam hlam1 hcash).1
  have hclear : ∃ b, 0 ≤ b ∧ b ≤ 1 ∧
        EndogenousComputeSubscriptions.Clears (ι := J)
          ⟨mk.saving, fun _ => b, mk.retained, mk.sought⟩ :=
    (EndogenousComputeSubscriptions.subscription_clearing_exists
      (ι := J) mk hagg).1.mpr hrange
  obtain ⟨-, -, -, -, -, -, -, -, -, hreserve, hfree, -, -, -, -, -⟩ :=
    ComputeEscrowReserveWaterfall.release_join_identity (A := A) X hp seed
  refine ⟨⟨σs,
      ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m),
      f.subscriptions, ComputeEquityIssueClearing.proceeds issue,
      ComputeClaimsFinanceabilityBridge.haircut f, receipts, operating,
      replacement, distribution, evidenceCost, delayBuffer,
      attestationBuffer⟩,
    ⟨hσs, hspend0, hproc, hbuffer, ?_, hrepl, hdist⟩,
    hmax, rfl, hspend, rfl, rfl, rfl, ?_, hprice, hclear, hfree,
    hreserve⟩
  · show operating + replacement + distribution
        + (evidenceCost
          + ComputeAuditBudgetEquilibrium.auditSpend m
              (ComputeAuditBudgetEquilibrium.requiredAudit m)
          + delayBuffer + attestationBuffer)
      = receipts + ComputeEquityIssueClearing.proceeds issue
    exact hidentity
  · exact hfin'

/-- **Equilibrium accounting.** Uses exhaust settled receipts plus
primary proceeds; distribution is the residual after operating cost,
replacement and institutional cost; distributions come only from
free cash after the buffer (Stage B3); contingent rights exhaust
receipt value at state prices (Stage 1210); replacement holds the
stock exactly at the required investment rate (Stage 1209). -/
theorem equilibrium_accounting (e : EscFinanceEquilibrium)
    (he : IsEscEquilibrium e) :
    e.operatingCost + e.replacement + e.distribution
        + institutionalCost e = e.receipts + e.proceeds ∧
    e.distribution = e.receipts + e.proceeds - e.operatingCost
      - e.replacement - institutionalCost e ∧
    e.operatingCost + e.replacement + institutionalCost e
      ≤ e.receipts + e.proceeds ∧
    e.replacement ≤ e.receipts ∧
    e.proceeds ≤ e.subscriptions ∧
    e.buffer = e.delayBuffer + e.attestationBuffer ∧
    (∀ {P H : Type*} [Fintype H] (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget) (α : H → ℝ),
        (∀ i, 0 ≤ α i) → ∑ i, α i = 1 → ∀ (t : ℕ) (xs : List ℝ),
        0 ≤ lines.distributions t →
        lines.distributions t
          ≤ (EscFinancedProject.escBudget b lines).freeCash t
            - FormationLedgerCore.bufferNeeded xs →
        lines.distributions t
            ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧
          ∑ i, α i * lines.distributions t = lines.distributions t) ∧
    (∀ {S H : Type*} [Fintype S] [Fintype H] (ψ p : S → ℝ)
        (q δh c B : ℝ) (α : H → ℝ), ∑ i, α i = 1 →
        ∑ i, α i * RiskAdjustedComputeEquityValuation.equityValue ψ
            (RiskAdjustedComputeEquityValuation.ownerClaim p q δh c B)
          = RiskAdjustedComputeEquityValuation.equityValue ψ
              (RiskAdjustedComputeEquityValuation.ownerClaim p q δh c B)) ∧
    (∀ (f : ComputeInvestmentFundingClearing.FundingClearing)
        (Kc I δw δr δo : ℕ → ℝ) (q : ℝ) (t : ℕ),
        f.invComputeCash = q * I t →
        (∀ s, Kc (s + 1)
          = (1 - (δw s + δr s + δo s)) * Kc s + I s) →
        (Kc (t + 1) = Kc t
          ↔ I t = ComputeReplacementPolicy.required Kc δw δr δo t)) := by
  obtain ⟨-, -, hproc, hbuf, hident, hrepl, hdist⟩ := he
  refine ⟨hident, by linarith, by linarith, hrepl, hproc, hbuf, ?_, ?_,
    ?_⟩
  · intro P H _ b lines α hα hsum t xs hd0 hd
    obtain ⟨h1, -, h3, -⟩ :=
      EscReplacementAndDistribution.distributions_only_free
        (P := P) (b := b) (lines := lines) (H := H)
        α hα hsum t xs hd0 hd
    exact ⟨h1, h3⟩
  · intro S H _ _ ψ p q δh c B α hα
    exact (RiskAdjustedComputeEquityValuation.value_state_price
      (S := S) (H := H) ψ p q δh c B α hα
      (fun _ => B) (fun _ => le_refl B)).2.1
  · intro f Kc I δw δr δo q t hcompute hpath
    exact (ComputeInvestmentFundingClearing.replacement_funded_at_clearing
      f Kc I δw δr δo q t hcompute hpath).2.2.1

/-- **The institutional cost share.** Conversion cost decomposes into
its four booked components, each bounded by the total; the share of
settled receipts rises with cost at fixed receipts, is below one
when cost is below receipts, and vanishes at zero friction, where
one project recovers Stage B3 `esc_project_milestone` exactly. The
incidence assignment is a decomposition of this total, supplied, not
derived. -/
theorem institutional_cost_share (e : EscFinanceEquilibrium)
    (_he : IsEscEquilibrium e) :
    institutionalCost e = e.evidenceCost + e.auditBudget
      + e.delayBuffer + e.attestationBuffer ∧
    costShare e = institutionalCost e / e.receipts ∧
    (0 ≤ e.evidenceCost → 0 ≤ e.delayBuffer → 0 ≤ e.attestationBuffer
      → e.auditBudget ≤ institutionalCost e) ∧
    (∀ c c' r : ℝ, 0 < r → c ≤ c' → c / r ≤ c' / r) ∧
    (institutionalCost e < e.receipts → 0 < e.receipts
      → costShare e < 1) ∧
    (institutionalCost e = 0 → costShare e = 0) ∧
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget)
        {Kc I δw δr δo : ℕ → ℝ} {q S K R : ℝ} (T : ℕ)
        {H : Type*} [Fintype H] (α : H → ℝ),
        (∀ i, 0 ≤ α i) → ∑ i, α i = 1 → ∀ (t : ℕ) (xs : List ℝ),
        (∀ t, Kc (t + 1)
          = (1 - (δw t + δr t + δo t)) * Kc t + I t) →
        (∀ t, I t = ComputeReplacementPolicy.required Kc δw δr δo t) →
        EscReplacementAndDistribution.ReserveFirst lines q Kc δw δr δo →
        (∀ t, lines.resaleProceeds t = 0) → 0 ≤ lines.reserve0 →
        lines.cash0 = S - (K + R) →
        (∀ t ≤ T,
          (∑ s ∈ Finset.range t, lines.capex s)
              + (∑ s ∈ Finset.range t, lines.distributions s)
            ≤ lines.cash0
              + ∑ s ∈ Finset.range t,
                  EscReplacementAndDistribution.operatingSurplus
                    b lines s) →
        0 ≤ lines.distributions t →
        lines.distributions t
          ≤ (EscFinancedProject.escBudget b lines).freeCash t
            - FormationLedgerCore.bufferNeeded xs →
        (EscFinancedProject.escBudget b lines).Solvent T ∧
          (∀ t, Kc (t + 1) = Kc t) ∧
          K + R + FormationLedgerCore.bufferNeeded
              ((List.range T).map
                (EscFinancedProject.escBudget b lines).net) ≤ S) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2 h3
    unfold institutionalCost
    linarith
  · intro c c' r hr hcc
    exact div_le_div_of_nonneg_right hcc hr.le
  · intro hlt hr
    unfold costShare
    rw [div_lt_one hr]
    exact hlt
  · intro h
    unfold costShare
    rw [h]
    exact zero_div _
  · intro P b lines Kc I δw δr δo q S K R T H _ α hα hsum t xs hKc hI
      hpolicy hresale hreserve0 hcash hcum hd0 hd
    obtain ⟨h1, h2, -, -, -, h6⟩ :=
      EscReplacementAndDistribution.esc_project_milestone
        (P := P) (b := b) (lines := lines) (Kc := Kc) (I := I)
        (δw := δw) (δr := δr) (δo := δo) (q := q) (S := S) (K := K)
        (R := R) (H := H) T α hα hsum t xs hKc hI hpolicy hresale
        hreserve0 hcash hcum hd0 hd
    exact ⟨h1, h2, h6⟩

/-- **Wave 8 acceptance tests.** Each stage's headline leg in
quantified form, with the one-project, zero-error, zero-correlation
and one-book regressions. Full statements live in the cited modules;
these are the legs the assembly consumes. -/
theorem acceptance_tests_wave8 :
    (∀ {P K : Type*} [DecidableEq K]
        (L : ComputeEventRevenueLedger.RevenueLedger P K) (T : ℕ),
      (∑ t ∈ Finset.range T,
          ComputeEventRevenueLedger.ledgerReceipts L t)
        = (ComputeEventRevenueLedger.settledAt L T : ℝ)
          - ComputeEventRevenueLedger.settledAt L 0 ∧
      ∀ t, (ComputeEventRevenueLedger.owedAt L (t + 1) : ℝ)
            - ComputeEventRevenueLedger.owedAt L t
          = ComputeEventRevenueLedger.ledgerReceipts L t
            + (ComputeEventRevenueLedger.ledgerReceivables L (t + 1)
              - ComputeEventRevenueLedger.ledgerReceivables L t)) ∧
    (∀ (ev : EndogenousComputeEvidenceQuality.EvidenceChoice),
        0 < ev.a → Continuous ev.cost →
        ∃ σs ∈ Set.Icc (0 : ℝ) 1, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
          EndogenousComputeEvidenceQuality.netEvidenceValue ev σ
            ≤ EndogenousComputeEvidenceQuality.netEvidenceValue ev σs) ∧
    ((∀ (p : DynamicComputeRecognitionAppeals.AppealProcess),
        0 ≤ p.e₁ → 0 ≤ p.e₂ → p.e₂ ≤ 1 →
        Antitone (DynamicComputeRecognitionAppeals.residualError p) ∧
        (p.e₂ < 1 → Filter.Tendsto
          (DynamicComputeRecognitionAppeals.residualError p)
          Filter.atTop (nhds 0)) ∧
        (p.e₂ = 1 → ∀ r : ℕ,
          DynamicComputeRecognitionAppeals.residualError p r = p.e₁)) ∧
     (∀ {adm upholds closed : ℕ → Prop} {P K : Type*} [DecidableEq K]
        (L : ComputeEventRevenueLedger.RevenueLedger P K) (t : ℕ),
        DisputeFinality.Reach adm upholds closed (L.state t) →
        ComputeEventRevenueLedger.settledAt L t
            ≤ EventEconomy.payable L.contracts (L.hist t) (L.state t).fin ∧
          EventEconomy.payable L.contracts (L.hist t) (L.state t).fin
            ≤ ComputeEventRevenueLedger.owedAt L t ∧
          0 ≤ ComputeEventRevenueLedger.ledgerReceivables L t)) ∧
    (∀ {ι : Type*} [Fintype ι]
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι),
        0 < m.penalty → (∀ i, 0 ≤ m.gain i) → 0 ≤ m.unitCost →
        (ComputeAuditBudgetEquilibrium.auditSpend m
              (ComputeAuditBudgetEquilibrium.requiredAudit m) ≤ m.budget
          ↔ m.unitCost * (∑ i, m.gain i) / m.penalty ≤ m.budget)) ∧
    ((∀ {A : Type*} [Fintype A]
        (r : ComputeCommonModeAttestationEquilibrium.AttestationRegime A),
        r.commonMode ≤ 1 → 0 ≤ r.indepErr → r.indepErr < 1 →
        (∀ n : ℕ, r.commonMode
          ≤ ComputeCommonModeAttestationEquilibrium.jointError r n) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            ComputeCommonModeAttestationEquilibrium.jointError r n)
          Filter.atTop (nhds r.commonMode)) ∧
     (∀ {A : Type*} [Fintype A]
        (r : ComputeCommonModeAttestationEquilibrium.AttestationRegime A),
        -r.slash < r.reward → ∀ (θ : Bool) (prof : A → Bool),
        (AdversarialEvidenceGE.liars prof θ).card = r.k →
        1 ≤ r.k → 2 ≤ r.k → r.k + 1 ≤ Fintype.card A →
        ∀ (ρ D_b cst : ℝ) (m : ℕ), ρ * r.slash * m ≤ D_b + cst →
        ∀ B : ℝ, (r.k : ℝ) * (r.reward + r.slash) < B →
        ∃ b : A → ℝ, (∀ a, 0 ≤ b a) ∧
          (∑ a ∈ AdversarialEvidenceGE.liars prof θ, b a) < B ∧
          ∀ a ∈ AdversarialEvidenceGE.liars prof θ,
            ChallengeRound.pay' r.reward r.slash r.gain
                (CoalitionChallenge.fin r.k (fun _ : A => θ) θ)
                (fun _ : A => θ) a
              < ChallengeRound.pay' r.reward r.slash r.gain
                  (CoalitionChallenge.fin r.k prof θ) prof a + b a)) ∧
    (∀ {P S : Type*} [Fintype S]
        (r : ContingentComputePaymentRights.PaymentRight P S),
        0 ≤ r.share → r.share ≤ 1 → (∀ s, 0 ≤ r.payoff s) →
        (∀ s, ContingentComputePaymentRights.rightClaim r s
          ≤ r.payoff s) ∧
        ∀ s, ShockIncidence.shortfall
          (ContingentComputePaymentRights.rightClaim r s)
          (r.payoff s) = 0) ∧
    (∀ {A : Type*} [Fintype A] [DecidableEq A]
        (X : ComputeEscrowReserveWaterfall.EscrowReserveState A),
        X.escrow.phase = .released → ∀ _seed : A,
        X.escrow.funds.builderPaid = X.terms.construction ∧
        X.escrow.funds.escrow = 0 ∧ X.budget.freeCash 0 = 0 ∧
        X.terms.reserve ≤ X.budget.reserve0) ∧
    ((∀ {H J S A : Type*} [Fintype H] [Fintype J] [Fintype S]
        [Nonempty H] {N : J → ℝ} (hN : ∀ j, 0 < N j)
        (G : EvidenceGate.Gate A J)
        (x : ℕ → CanonicalState.Inputs H J S)
        (s0 : CanonicalState.State H J N) (t : ℕ),
        EvidenceGate.replay hN s0 (EvidenceGate.log G x t)
          = EvidenceGate.gatedRun hN G x s0 t) ∧
     (∀ {n : ℕ} (expected : EscrowSnapshot.Wire)
        (cc sc : Fin n → ℕ → ℕ → Bool) (s : AtomicEscrow.Store n)
        (r : AtomicEscrow.Request n),
        (AtomicEscrow.submit expected cc sc s r).mode ≠ .committed →
        (AtomicEscrow.submit expected cc sc s r).store = s)) ∧
    (∀ f : ComputeClaimsFinanceabilityBridge.ClaimsFinanceability,
        ComputeClaimsFinanceabilityBridge.financeable f
          ↔ f.construction + f.reserve
              + ComputeClaimsFinanceabilityBridge.haircut f
            ≤ f.subscriptions) ∧
    ((∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget)
        {Kc I δw δr δo : ℕ → ℝ} {q S K R : ℝ} (T : ℕ)
        {H : Type*} [Fintype H] (α : H → ℝ),
        (∀ i, 0 ≤ α i) → ∑ i, α i = 1 → ∀ (t : ℕ) (xs : List ℝ),
        (∀ t, Kc (t + 1)
          = (1 - (δw t + δr t + δo t)) * Kc t + I t) →
        (∀ t, I t = ComputeReplacementPolicy.required Kc δw δr δo t) →
        EscReplacementAndDistribution.ReserveFirst lines q Kc δw δr δo →
        (∀ t, lines.resaleProceeds t = 0) → 0 ≤ lines.reserve0 →
        lines.cash0 = S - (K + R) →
        (∀ t ≤ T,
          (∑ s ∈ Finset.range t, lines.capex s)
              + (∑ s ∈ Finset.range t, lines.distributions s)
            ≤ lines.cash0
              + ∑ s ∈ Finset.range t,
                  EscReplacementAndDistribution.operatingSurplus
                    b lines s) →
        0 ≤ lines.distributions t →
        lines.distributions t
          ≤ (EscFinancedProject.escBudget b lines).freeCash t
            - FormationLedgerCore.bufferNeeded xs →
        (EscFinancedProject.escBudget b lines).Solvent T ∧
          (∀ t, Kc (t + 1) = Kc t) ∧
          K + R + FormationLedgerCore.bufferNeeded
              ((List.range T).map
                (EscFinancedProject.escBudget b lines).net) ≤ S) ∧
     (∀ (p : DynamicComputeRecognitionAppeals.AppealProcess),
        p.e₁ = 0 → ∀ r : ℕ,
        DynamicComputeRecognitionAppeals.residualError p r = 0) ∧
     (∀ {A : Type*} [Fintype A]
        (r : ComputeCommonModeAttestationEquilibrium.AttestationRegime A),
        r.commonMode = 0 → r.commonMode ≤ 1 → 0 ≤ r.indepErr →
        r.indepErr < 1 →
        Filter.Tendsto
          (fun n : ℕ =>
            ComputeCommonModeAttestationEquilibrium.jointError r n)
          Filter.atTop (nhds 0)) ∧
     (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget) (S K R : ℝ) (T : ℕ),
        lines.cash0 = S - (K + R) → (∀ t, lines.financeIn t = 0) →
        ((EscFinancedProject.escBudget b lines).Solvent T
          ↔ K + R + FormationLedgerCore.bufferNeeded
              ((List.range T).map
                (EscFinancedProject.escBudget b lines).net) ≤ S))) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_,
    ⟨?_, ?_, ?_, ?_⟩⟩
  · intro P K _ L T
    exact ComputeEventRevenueLedger.ledger_telescope (P := P) (K := K) L T
  · intro ev ha hcost
    exact (EndogenousComputeEvidenceQuality.optimal_quality_exists
      (π := 0) (d := 0) (w := 0) (B := 0) (k := 1)
      ev ha (le_refl 0) one_pos hcost).2.1
  · intro p h1 h0 h2
    obtain ⟨-, hanti, htend, hconst⟩ :=
      DynamicComputeRecognitionAppeals.appeal_error_decay p h1 h0 h2
    exact ⟨hanti, htend, hconst⟩
  · intro adm upholds closed P K _ L t ht
    obtain ⟨-, -, h1, h2, -, h3⟩ :=
      DynamicComputeRecognitionAppeals.finality_bounds_correction
        (adm := adm) (upholds := upholds) (closed := closed)
        (P := P) (K := K) L t ht
    exact ⟨h1, h2, h3⟩
  · intro ι _ m hF hg hc
    exact (ComputeAuditBudgetEquilibrium.deterrence_budget_exact
      (ι := ι) m hF hg hc).1
  · intro A _ r hc1 he0 he1
    obtain ⟨hfloor, hlim, -, -, -⟩ :=
      ComputeCommonModeAttestationEquilibrium.attestation_floor
        (A := A) (Ω := Fin 1) r hc1 he0 he1 (fun _ => 0)
        (fun _ => le_refl 0) (shock := ∅) (wrong := ∅)
        (Finset.empty_subset ∅)
    exact ⟨hfloor, hlim⟩
  · intro A _ r hRS θ prof hcard hk1 hk2 hkn ρ D_b cst m hnoch B hB
    exact (ComputeCommonModeAttestationEquilibrium.bribery_bound
      (A := A) r hRS θ prof hcard hk1 hk2 hkn ρ D_b cst m hnoch).2.1
      B hB
  · intro P S _ r h0 h1 hpay
    obtain ⟨h1', -, h2, -⟩ :=
      ContingentComputePaymentRights.contingent_never_defaults
        (P := P) (S := S) r h0 h1 hpay
    exact ⟨h1', h2⟩
  · intro A _ _ X hp seed
    obtain ⟨h1, -, h3, -, -, -, -, -, -, h10, h11, -, -, -, -, -⟩ :=
      ComputeEscrowReserveWaterfall.release_join_identity
        (A := A) X hp seed
    exact ⟨h1, h3, h11, h10⟩
  · intro H J S A _ _ _ _ N hN G x s0 t
    exact (ComputeSettlementReplayConsistency.replay_deterministic
      (H := H) (J := J) (S := S) (A := A) (N := N) hN G x s0).1 t
  · intro n expected cc sc s r hmode
    exact (ComputeSettlementReplayConsistency.retry_idempotent
      expected cc sc s r).2.1 hmode
  · intro f
    exact (ComputeClaimsFinanceabilityBridge.claims_financeable_iff.{0, 0, 0, 0, 0, 0, 0}
      f).1
  · intro P b lines Kc I δw δr δo q S K R T H _ α hα hsum t xs hKc hI
      hpolicy hresale hreserve0 hcash hcum hd0 hd
    obtain ⟨h1, h2, -, -, -, h6⟩ :=
      EscReplacementAndDistribution.esc_project_milestone
        (P := P) (b := b) (lines := lines) (Kc := Kc) (I := I)
        (δw := δw) (δr := δr) (δo := δo) (q := q) (S := S) (K := K)
        (R := R) (H := H) T α hα hsum t xs hKc hI hpolicy hresale
        hreserve0 hcash hcum hd0 hd
    exact ⟨h1, h2, h6⟩
  · intro p h r
    simp [DynamicComputeRecognitionAppeals.residualError, h]
  · intro A _ r hc0 hc1 he0 he1
    obtain ⟨-, -, h, -, -⟩ :=
      ComputeCommonModeAttestationEquilibrium.attestation_floor
        (A := A) (Ω := Fin 1) r hc1 he0 he1 (fun _ => 0)
        (fun _ => le_refl 0) (shock := ∅) (wrong := ∅)
        (Finset.empty_subset ∅)
    exact h hc0
  · intro P b lines S K R T hcash hfin
    exact EscFinancedProject.financeable_from_activity
      (b := b) (lines := lines) S K R T hcash hfin

/-- **Worked example, with the false job priced in.** Quality `3 / 4`,
audit spend at the deterrence threshold exactly `1`, one appeal round
halving residual error to `1 / 4`, two contracts settling `8` of
which `5` is a certified false job paid into receipts, financeability
at subscriptions `10` against construction `5`, reserve `3` and
haircut `2`, escrow releasing operating cash `4`, and a bundle with
institutional cost `4` on settled receipts `16`: cost share `1 / 4`.
The residual recognition channel is inside the numbers, not assumed
away. -/
theorem worked_example_esc_finance :
    ∃ e : EscFinanceEquilibrium, IsEscEquilibrium e ∧
      e.quality = 3 / 4 ∧ e.auditBudget = 1 ∧ e.buffer = 2 ∧
      institutionalCost e = 4 ∧ costShare e = 1 / 4 ∧
      e.receipts = 16 ∧
      (∃ (b : RecognisedReceipts.DatedBook Unit)
          (ev : EscPrimitives.Event ComputeEventStateContracts.JobKind),
          ev.kind = .done ∧ 0 < b.price ∧
          EvidenceAdmission.Admits {()} 1 0 (fun _ => true) ev.time ev ∧
          RecognisedReceipts.receipts b 0 = 5) ∧
      ComputeEventRevenueLedger.settledAt
          (⟨[ComputeEventStateContracts.useContract () () 5,
              ComputeEventStateContracts.useContract () () 3],
            fun _ => [⟨0, 0, .done⟩],
            fun t => if t = 0 then ⟨∅, ∅, ∅, ∅⟩
              else ⟨{0}, {0}, ∅, {0}⟩⟩ :
            ComputeEventRevenueLedger.RevenueLedger Unit
              ComputeEventStateContracts.JobKind) 1 = 8 ∧
      ComputeAuditBudgetEquilibrium.auditSpend
          (⟨fun _ => 2, 2, 1, 1⟩ :
            ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1))
          (ComputeAuditBudgetEquilibrium.requiredAudit
            (⟨fun _ => 2, 2, 1, 1⟩ :
              ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1))) = 1 ∧
      DynamicComputeRecognitionAppeals.residualError
          ⟨1 / 2, 1 / 2, 1, fun _ => 1⟩ 1 = 1 / 4 ∧
      ComputeClaimsFinanceabilityBridge.financeable
          ⟨10, 5, 3, [-2, 2], 2⟩ ∧
      ComputeClaimsFinanceabilityBridge.haircut
          ⟨10, 5, 3, [-2, 2], 2⟩ = 2 ∧
      ∃ s : PrimaryEscrow.State Unit, s.phase = .released ∧
        s.funds.builderPaid = 6 ∧ s.funds.operating = 4 ∧
        s.funds.escrow = 0 := by
  refine ⟨⟨3 / 4, 1, 10, 4, 2, 16, 6, 4, 6, 1, 1, 1⟩, ?_, rfl, rfl,
    rfl, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
      by norm_num, by norm_num [institutionalCost], by norm_num,
      by norm_num⟩
  · norm_num [institutionalCost]
  · norm_num [costShare, institutionalCost]
  · refine ⟨⟨(), (), 5, 0, fun _ => [⟨0, 0, .done⟩],
        fun t => if t = 0 then ⟨∅, ∅, ∅, ∅⟩
          else ⟨{0}, {0}, ∅, {0}⟩⟩,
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
      have h := (RecognisedReceipts.false_job_funds
        (auth := ({()} : Finset Unit)) (k := 1) (w := 0) (t := 0)
        (r := fun _ => true)
        ⟨(), (), 5, 0, fun _ => [⟨0, 0, .done⟩],
          fun t => if t = 0 then ⟨∅, ∅, ∅, ∅⟩
            else ⟨{0}, {0}, ∅, {0}⟩⟩
        ⟨0, 0, .done⟩ rfl hk le_rfl (by simp) rfl rfl rfl rfl hout).2
      simpa using h
  · simp [ComputeEventRevenueLedger.settledAt, EventEconomy.payable,
      RightsObligations.book, RightsObligations.total,
      EscPrimitives.triggered, EscPrimitives.Fires,
      ComputeEventStateContracts.useContract, EscPrimitives.oblig]
  · norm_num [ComputeAuditBudgetEquilibrium.auditSpend,
      ComputeAuditBudgetEquilibrium.requiredAudit, Fin.sum_univ_one]
  · norm_num [DynamicComputeRecognitionAppeals.residualError]
  · exact (ComputeClaimsFinanceabilityBridge.claims_financeable_iff.{0, 0, 0, 0, 0, 0, 0}
      ⟨10, 5, 3, [-2, 2], 2⟩).1.mpr
      (by norm_num [ComputeClaimsFinanceabilityBridge.haircut,
        FormationLedgerCore.bufferNeeded])
  · norm_num [ComputeClaimsFinanceabilityBridge.haircut,
      FormationLedgerCore.bufferNeeded]
  · have hesc := (ComputeEscrowReserveWaterfall.many_buyer_regression.{_, 0}
        (A := Unit)
        ⟨2, by norm_num, 5, by norm_num, 6, by norm_num, 3, by norm_num,
          0, 1, by norm_num, (), (), (), ()⟩
        (fun _ => 10) (fun _ => 5) (fun _ => 0)
        (fun _ _ _ => True) (fun _ _ _ => True)
        (fun _ => by norm_num) (fun _ => by norm_num) (by simp)
        (fun a b _ => Subsingleton.elim a b)
        (fun _ _ => ⟨trivial, trivial⟩) (by norm_num)
        ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
          fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
          0, 0⟩).1
    obtain ⟨s, -, -, hphase, -, hbuilder, hoperating, hesc0, -, -, -⟩ :=
      hesc
    refine ⟨s, hphase, hbuilder, ?_, hesc0⟩
    norm_num at hoperating
    exact hoperating

/-- **NEGATIVE: the Wave 8 boundaries, bundled.** Ledger not cash,
duplicate events double count, quality not truth, perfect evidence
not free, appeals delay funding, late truth unpaid, underfunded audit
theatre, audit not self-financing, more attesters not more safety,
quorum not truth, contingent right not cash, fixed right
reintroduces default, escrow not reserve, gates are vetoes, replay
not truth, consistency not liveness, recognised not financeable,
haircut cannot be waived. Rule governance (Wave 9), general
existence (Stage 1244), metering truth and almost-sure ruin remain
open; no complete-ESC-economy claim is made. -/
theorem boundaries_wave8 :
    (∀ {P K : Type*} [DecidableEq K]
        {_adm _upholds _closed : ℕ → Prop}
        (L : ComputeEventRevenueLedger.RevenueLedger P K),
        (∀ t, (L.state t).paid = ∅) → ∀ t : ℕ,
        ComputeEventRevenueLedger.settledAt L t = 0 ∧
        ComputeEventRevenueLedger.ledgerReceipts L t = 0) ∧
    (∀ {P K : Type*} [DecidableEq K] (c : EscPrimitives.Contract P K)
        (e : EscPrimitives.Event K), e.kind = c.trigger →
        RightsObligations.total
            (EscPrimitives.triggered c [e, e] {e.id}) = 2 * c.amount ∧
        ¬ EventHistory.WF [e, e]) ∧
    (∀ (ev : EndogenousComputeEvidenceQuality.EvidenceChoice)
        {σq : ℝ}, 0 < ev.a → σq < 1 →
        0 < EvidenceMechanism.al ev.a σq ∧
        ∃ (sig : Unit → Finset Unit) (reported truth : Unit → ℝ),
          EvidenceGate.QuorumOK (fun _ => True) 1 sig ∧
          reported () ≠ truth ()) ∧
    (∀ (ev : EndogenousComputeEvidenceQuality.EvidenceChoice)
        {σq : ℝ}, 0 < ev.a → 0 < ev.b → 0 < ev.m → σq < 1 →
        ev.cost σq ≤ ev.cost 1 →
        ¬ (EvidenceMechanism.al ev.a σq = 0
          ∧ EvidenceMechanism.be ev.b σq = 0) ∧
        EndogenousComputeEvidenceQuality.netEvidenceValue ev 1
          < EndogenousComputeEvidenceQuality.netEvidenceValue ev σq) ∧
    (FormationLedgerCore.bufferNeeded ([-1, 2] : List ℝ) = 1 ∧
      FormationLedgerCore.bufferNeeded ([-2, 3] : List ℝ) = 2 ∧
      ¬ 0 + 0 + FormationLedgerCore.bufferNeeded ([-2, 3] : List ℝ)
        ≤ 1) ∧
    (∀ {P A : Type*} {auth : Finset A} {k w t : ℕ} {r : A → Bool}
        (b : RecognisedReceipts.DatedBook P)
        (e : EscPrimitives.Event ComputeEventStateContracts.JobKind),
        e.kind = .done → k ≤ EvidenceAdmission.authYes auth r →
        e.time ≤ t → t ≤ e.time + w → b.hist 0 = [e] →
        b.hist 1 = [e] → (b.state 0).paid = ∅ →
        (b.state 1).paid = {e.id} →
        RecognisedReceipts.settledOutage b 1
          = RecognisedReceipts.settledOutage b 0 →
        RecognisedReceipts.receipts b 0 = b.price ∧
        ∀ adm upholds closed : ℕ → Prop,
          DisputeFinality.Reach adm upholds closed (b.state 1) →
          e.id ∉ (b.state 1).rev) ∧
    (∀ {ι : Type*} [Fintype ι]
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι),
        0 < m.penalty → 0 < m.unitCost → ∀ a : ι → ℝ,
        ComputeAuditBudgetEquilibrium.auditSpend m a ≤ m.budget →
        m.budget < m.unitCost * (∑ i, m.gain i) / m.penalty →
        (∃ i, a i < ComputeAuditBudgetEquilibrium.requiredAudit m i ∧
          0 < m.gain i - a i * m.penalty) ∧
        0 < m.unitCost * (∑ i, m.gain i) / m.penalty - m.budget) ∧
    (∀ {ι : Type*} [Fintype ι]
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι),
        0 < m.penalty → (∀ i, 0 ≤ m.gain i) → 0 < m.unitCost →
        (∃ i, 0 < m.gain i) →
        0 < ComputeAuditBudgetEquilibrium.auditSpend m
              (ComputeAuditBudgetEquilibrium.requiredAudit m) ∧
        ComputeAuditBudgetEquilibrium.auditSpend m
            (ComputeAuditBudgetEquilibrium.requiredAudit m)
          = m.unitCost * (∑ i, m.gain i) / m.penalty ∧
        ∀ receipts : ℝ, receipts
          - ComputeAuditBudgetEquilibrium.auditSpend m
              (ComputeAuditBudgetEquilibrium.requiredAudit m)
          < receipts) ∧
    (∀ {A : Type*} [Fintype A]
        (r : ComputeCommonModeAttestationEquilibrium.AttestationRegime A),
        0 < r.commonMode → r.commonMode ≤ 1 → 0 ≤ r.indepErr →
        r.indepErr < 1 →
        (∀ n : ℕ, r.commonMode
          ≤ ComputeCommonModeAttestationEquilibrium.jointError r n) ∧
        ¬ Filter.Tendsto
          (fun n : ℕ =>
            ComputeCommonModeAttestationEquilibrium.jointError r n)
          Filter.atTop (nhds 0)) ∧
    (∀ {P A : Type*} [Fintype A]
        (r : ComputeCommonModeAttestationEquilibrium.AttestationRegime A)
        (b : RecognisedReceipts.DatedBook P)
        (e : EscPrimitives.Event ComputeEventStateContracts.JobKind),
        e.kind = .done → ∀ (w t : ℕ) (prof : A → Bool),
        r.k ≤ EvidenceAdmission.authYes r.auth prof →
        e.time ≤ t → t ≤ e.time + w → b.hist 0 = [e] →
        b.hist 1 = [e] → (b.state 0).paid = ∅ →
        (b.state 1).paid = {e.id} →
        RecognisedReceipts.settledOutage b 1
          = RecognisedReceipts.settledOutage b 0 →
        RecognisedReceipts.receipts b 0 = (b.price : ℝ) ∧
        ∃ (sig : Unit → Finset Unit) (reported truth : Unit → ℝ),
          EvidenceGate.QuorumOK (fun _ => True) 1 sig ∧
          reported () ≠ truth ()) ∧
    (∀ {P S : Type*} [Fintype S] (ψ : S → ℝ), (∀ s, 0 < ψ s) →
        ∀ (r : ContingentComputePaymentRights.PaymentRight P S),
        0 < r.share → (∀ s, 0 ≤ r.payoff s) → ∀ s₀ : S,
        0 < r.payoff s₀ → ∀ (b : RecognisedReceipts.DatedBook P)
        (t : ℕ),
        RecognisedReceipts.settledDone b (t + 1)
          = RecognisedReceipts.settledDone b t →
        RecognisedReceipts.settledOutage b (t + 1)
          = RecognisedReceipts.settledOutage b t →
        0 < ContingentComputePaymentRights.rightPrice ψ r ∧
        RecognisedReceipts.receipts b t = 0) ∧
    (∀ {P S : Type*} [Fintype S]
        (r : ContingentComputePaymentRights.PaymentRight P S),
        0 ≤ r.share → r.share ≤ 1 → (∀ s, 0 ≤ r.payoff s) →
        ∀ (D : ℝ) (s : S), r.payoff s < D →
        ∀ {ι : Type*} [Fintype ι] (b : ι → ℝ),
        r.payoff s < ∑ i, b i → ∀ pay : ι → ℝ,
        (∑ i, pay i) ≤ r.payoff s →
        0 < ShockIncidence.shortfall D (r.payoff s) ∧
        ShockIncidence.shortfall
          (ContingentComputePaymentRights.rightClaim r s)
          (r.payoff s) = 0) ∧
    (∀ {A : Type*} [Fintype A] (T : PrimaryEscrow.Terms A)
        (cash : A → ℝ) (s : PrimaryEscrow.State A),
        PrimaryEscrow.Valid T cash s →
        (s.phase = .collecting ∨ s.phase = .funded) →
        0 < PrimaryEscrow.totalUnits s.funds → ∀ a : A,
        0 < s.funds.units a →
        ∀ lines : ComputeFirmBudgetPath.Budget,
        s.funds.operating = 0 ∧ 0 < s.funds.escrow ∧
        s.funds.escrow
          = T.price * (PrimaryEscrow.totalUnits s.funds : ℝ) ∧
        (ComputeEscrowReserveWaterfall.seedBudget
          s.funds.operating lines).reserve0 = 0) ∧
    (∀ {A : Type*} [Fintype A] (T : PrimaryEscrow.Terms A)
        (cash : A → ℝ) (s : PrimaryEscrow.State A),
        PrimaryEscrow.Valid T cash s →
        (∀ g : PrimaryEscrow.Gate,
          ¬ Finset.univ ⊆ (PrimaryEscrow.revoke s g).approved ∧
          (PrimaryEscrow.revoke s g).funds = s.funds) ∧
        .release ∈ (PrimaryEscrow.pause s .release).paused) ∧
    ((∃ (sig : Unit → Finset Unit) (reported truth : Unit → ℝ),
        EvidenceGate.QuorumOK (fun _ => True) 1 sig ∧
        reported () ≠ truth ()) ∧
     (∃ (b : RecognisedReceipts.DatedBook Unit)
        (e : EscPrimitives.Event ComputeEventStateContracts.JobKind),
        e.kind = .done ∧ 0 < b.price ∧
        EvidenceAdmission.Admits {()} 1 0 (fun _ => true) e.time e ∧
        RecognisedReceipts.receipts b 0 = b.price)) ∧
    (∀ {H J S A : Type*} [Fintype H] [Fintype J] [Fintype S]
        [Nonempty H] {N : J → ℝ} (hN : ∀ j, 0 < N j)
        (G : EvidenceGate.Gate A J)
        (x : ℕ → CanonicalState.Inputs H J S)
        (s0 : CanonicalState.State H J N),
        (∀ t, ¬ EvidenceGate.Cert G t) →
        (∀ t, EvidenceGate.gatedRun hN G x s0 t = s0) ∧
        ∀ t, EvidenceGate.log G x t = []) ∧
    (∀ gap : ℝ,
        ∃ f : ComputeClaimsFinanceabilityBridge.ClaimsFinanceability,
          f.receivablesGap = gap ∧
          f.construction + f.reserve ≤ f.subscriptions ∧
          ¬ ComputeClaimsFinanceabilityBridge.financeable f ∧
          ComputeClaimsFinanceabilityBridge.haircut f = 2) ∧
    (∃ f : ComputeClaimsFinanceabilityBridge.ClaimsFinanceability,
        f.construction + f.reserve ≤ f.subscriptions ∧
        ¬ ComputeClaimsFinanceabilityBridge.financeable f ∧
        ComputeClaimsFinanceabilityBridge.haircut f = 2 ∧
        f.construction + f.reserve
            + ComputeClaimsFinanceabilityBridge.haircut f
          - f.subscriptions = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro P K _ adm upholds closed L hpaid t
    obtain ⟨h1, h2, -, -⟩ :=
      ComputeEventRevenueLedger.ledger_not_cash
        (P := P) (K := K) (adm := adm) (upholds := upholds)
        (closed := closed) L hpaid t
    exact ⟨h1, h2⟩
  · intro P K _ c e hkind
    obtain ⟨h1, -, -, h4⟩ :=
      ComputeEventRevenueLedger.duplicate_event_double_counts
        (P := P) (K := K) c e hkind
    exact ⟨h1, h4⟩
  · intro ev σq ha hσ
    obtain ⟨h1, -, h3⟩ :=
      EndogenousComputeEvidenceQuality.quality_not_truth.{0, 0}
        (σq := σq) ev ha hσ
    exact ⟨h1, h3⟩
  · intro ev σq ha hb hm hσ hcost
    obtain ⟨-, -, h3, -, -, h6⟩ :=
      EndogenousComputeEvidenceQuality.perfect_evidence_not_free
        (σq := σq) ev ha hb hm hσ hcost
    exact ⟨h3, h6⟩
  · obtain ⟨h1, h2, -, h4⟩ :=
      DynamicComputeRecognitionAppeals.appeals_delay_funding
    exact ⟨h1, h2, h4⟩
  · intro P A auth k w t r b e hdone hk h1 h2 hhist0 hhist1 hpaid0
      hpaid1 hout
    obtain ⟨-, h2', h3⟩ :=
      DynamicComputeRecognitionAppeals.late_truth_unpaid
        (P := P) (A := A) (auth := auth) (k := k) (w := w) (t := t)
        (r := r) b e hdone hk h1 h2 hhist0 hhist1 hpaid0 hpaid1 hout
    exact ⟨h2', h3⟩
  · intro ι _ m hF hc a hplan hshort
    obtain ⟨⟨i, hi1, hi2, -⟩, -, h3⟩ :=
      ComputeAuditBudgetEquilibrium.underfunded_audit_theatre
        (ι := ι) m hF hc a hplan hshort
    exact ⟨⟨i, hi1, hi2⟩, h3⟩
  · intro ι _ m hF hg hc hex
    obtain ⟨h1, h2, -, -, h5⟩ :=
      ComputeAuditBudgetEquilibrium.audit_not_self_financing
        (ι := ι) m hF hg hc hex
    exact ⟨h1, h2, h5⟩
  · intro A _ r hcpos hc1 he0 he1
    obtain ⟨h1, -, h3, -⟩ :=
      ComputeCommonModeAttestationEquilibrium.more_attesters_not_more_safety
        (A := A) r hcpos hc1 he0 he1
    exact ⟨h1, h3⟩
  · intro P A _ r b e hdone w t prof hk h1 h2 hhist0 hhist1 hpaid0
      hpaid1 hout
    obtain ⟨-, -, h3, h4⟩ :=
      ComputeCommonModeAttestationEquilibrium.quorum_not_truth
        (P := P) (A := A) r b e hdone w t prof hk h1 h2 hhist0
        hhist1 hpaid0 hpaid1 hout
    exact ⟨h3, h4⟩
  · intro P S _ ψ hψ r hshare hpay s₀ hs₀ b t hdone hout
    obtain ⟨h1, h2, -, -, -⟩ :=
      ContingentComputePaymentRights.contingent_right_not_cash.{_, _, 0}
        (P := P) (S := S) ψ hψ r hshare hpay s₀ hs₀ b t hdone hout
    exact ⟨h1, h2⟩
  · intro P S _ r h0 h1 hpay D s hD ι _ b hB pay hfeas
    obtain ⟨h1', -, -, h4, -⟩ :=
      ContingentComputePaymentRights.fixed_right_reintroduces_default
        (P := P) (S := S) (ι := ι) r h0 h1 hpay D s hD b hB pay hfeas
    exact ⟨h1', h4⟩
  · intro A _ T cash s hv hphase hunits a ha lines
    obtain ⟨h1, -, h3, h4, -, -, h7, -⟩ :=
      ComputeEscrowReserveWaterfall.escrow_not_reserve
        (A := A) T cash s hv hphase hunits a ha lines
    exact ⟨h1, h3, h4, h7⟩
  · intro A _ T cash s hv
    obtain ⟨h1, h2, -, -, -⟩ :=
      ComputeEscrowReserveWaterfall.gates_are_vetoes
        (A := A) T cash s hv
    exact ⟨fun g => ⟨(h1 g).1, (h1 g).2.1⟩, h2.1⟩
  · exact (ComputeSettlementReplayConsistency.replay_not_truth.{0, 0, 0, 0}).1
  · exact (ComputeSettlementReplayConsistency.replay_not_truth.{0, 0, 0, 0}).2.1
  · intro H J S A _ _ _ _ N hN G x s0 hnever
    obtain ⟨h1, h2, -, -, -⟩ :=
      ComputeSettlementReplayConsistency.consistency_not_liveness
        (H := H) (J := J) (S := S) (A := A) (N := N)
        hN G x s0 hnever
    exact ⟨h1, h2⟩
  · exact
      ComputeClaimsFinanceabilityBridge.recognised_not_financeable.{0}.2.2.2.2
  · exact
      ComputeClaimsFinanceabilityBridge.haircut_cannot_be_waived.2.2.1

#print axioms ESCDerivedComputeFinanceEquilibrium.EscFinanceEquilibrium
#print axioms ESCDerivedComputeFinanceEquilibrium.institutionalCost
#print axioms ESCDerivedComputeFinanceEquilibrium.costShare
#print axioms ESCDerivedComputeFinanceEquilibrium.IsEscEquilibrium
#print axioms ESCDerivedComputeFinanceEquilibrium.esc_equilibrium_exists_restricted
#print axioms ESCDerivedComputeFinanceEquilibrium.equilibrium_accounting
#print axioms ESCDerivedComputeFinanceEquilibrium.institutional_cost_share
#print axioms ESCDerivedComputeFinanceEquilibrium.acceptance_tests_wave8
#print axioms ESCDerivedComputeFinanceEquilibrium.worked_example_esc_finance
#print axioms ESCDerivedComputeFinanceEquilibrium.boundaries_wave8

end ESCDerivedComputeFinanceEquilibrium
