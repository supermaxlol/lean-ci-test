/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AdversarialComputeEvidence
import EvidenceCost
import EvidenceMechanism
import EvidenceFinancing
import EscReplacementAndDistribution
import ComputeFirmBudgetPath
import EndogenousComputeSubscriptions

/-!
# Compute audit budget equilibrium (Stage 1220)

Stage 1143 priced deterrence for one false job and Stage 1053 priced
deterring every claim, but neither allocated an audit budget across many
jobs nor financed it. This stage joins the two: the budget that deters
false jobs across operators is exact, a short budget leaves someone
undeterred at scale, the least-cost deterring allocation is the per-job
required-audit profile, the auditor's own incentives depend on payment
form, and the budget is a real claim on the same saving that funds
capacity (Stages 1149, 1207). Recognition is not truth: even at the
deterrence boundary the residual channel is jobs whose gain was
understated when the gains were supplied, and that channel is named
open, not closed.

**Supplied:** per-job false-job gains, the common penalty `penalty`
(slash), the unit cost of audit probability, the budget actually
financed, and the auditor payment form. **Derived:** the exact
deterrence budget, the least-cost allocation, short-budget incidence,
and the financing identity.

* `deterrence_budget_exact`: deterring every job fits the budget exactly
  when `unitCost * (∑ i, gain i) / penalty ≤ budget` (Stage 1143
  `audit_budget_sum_form`, Stage 1053 `deter_all_iff`); per job the least
  deterring audit probability is `gain i / penalty` (Stage 1051
  `least_audit`), its cost falls as the penalty rises
  (`least_audit_cost`, Stage 313 `need_anti`), and stake and audit
  substitute at the exact rate `minAudit B S = B / S` (Stage 418
  `stake_audit_tradeoff`).
* `short_budget_someone_cheats` (NEGATIVE): any allocation inside a
  short budget leaves some job below its deterring rate (Stage 1053
  `budget_short`, Stage 1143 `budget_short_someone_cheats`), and that
  job's false-job profit is positive and scalable without bound
  (Stage 1143 `underaudit_profits`). Zero audit deters nothing
  (`no_audit_no_deterrence`), and at zero penalty only certain audit
  deters (Stage 313 `need_zero_fine`).
* `audit_allocation_equilibrium`: the per-job `requiredAudit` profile
  deters every job, costs exactly the deterrence budget, is least-cost
  among deterring allocations, and is the unique least-cost deterring
  allocation at positive unit cost. Randomised audit strictly dominates
  deterministic audit at equal deterrence where Stage 308 applies: the
  least IC profile `astar` is incentive compatible, below certainty,
  nowhere above a deterministic IC profile, and strictly cheaper in
  expectation (`astar_ic`, `astar_lt_one`, `astar_le_det`,
  `cost_saving`).
* `auditor_incentives`: a flat-fee auditor with zero penalty exposure
  is corruptible by any positive side payment (Stage 418
  `flat_fee_corruptible`); honesty is weakly optimal exactly when the
  bribe is at most audit probability times slash (`honest_iff`), the
  least deterring audit of the auditor is `minAudit B S`
  (`minAudit_deters`, `minAudit_least`), and a contingent fee biases
  the arbiter exactly like a side payment of the fee's size
  (`contingent_fee_bias`). Payment form is a supplied design parameter
  with signed incidence, not derived.
* `audit_budget_financed`: booking the deterrence spend on the Stage
  1149 budget lines reduces closing cash one-for-one (`budget_identity`
  with the spend added to the maintenance line); financed from
  subscriptions it respects Stage 1207's saving bound
  (`subscriptions_cannot_exceed_saving`), so deterrence is bought out
  of the same saving that funds capacity. The Stage 1059
  `financing_feasible` form and the Stage 821 `ic_of_strict` quality
  leg are stated alongside: evidence quality and audit are substitutes
  along the `s0` exchange rate (Stage 1218's margin).
* `regressions`: one job recovers the single-job budget identity and
  the ESC bridge deterrence legs (Stage B3
  `deterrence_condition_for_truth`); required audit tends to zero as
  the penalty grows without bound (Stage 313 `need_tendsto` form);
  zero gains recover zero budget.
* `underfunded_audit_theatre` (NEGATIVE): a budget below the deterrence
  threshold does not partially deter in aggregate. Some job cheats
  profitably at scale while the budget is still spent; reporting the
  spend as assurance overstates recognition quality by the undeterred
  gain.
* `audit_not_self_financing` (NEGATIVE): at the deterrence boundary
  each job's net false-job gain is exactly zero, so there are no
  deterred gains to collect, and the deterrence spend is strictly
  positive whenever some gain is. The budget is a real claim on
  receipts or subscriptions; it cannot be covered by the false jobs
  it deters.

* `zero_unit_cost_no_unique_audit_NEGATIVE` (NEGATIVE): dropping
  positive unit cost breaks unique least-cost audit. A larger
  deterring allocation then spends the same.

**Built on.** Stage 1143 (`audit_budget_sum_form`,
`budget_short_someone_cheats`, `false_job_unprofitable`,
`underaudit_profits`), Stage 1053 (`deter_all_iff`, `budget_short`),
Stage 1051 (`deters_iff`, `least_audit`, `least_audit_cost`,
`no_audit_no_deterrence`), Stage 418 (`minAudit`, `minAudit_deters`,
`minAudit_least`, `stake_audit_tradeoff`, `flat_fee_corruptible`,
`honest_iff`, `contingent_fee_bias`), Stage 308 (`astar`, `astar_ic`,
`astar_lt_one`, `astar_le_det`, `cost_saving`), Stage 313 (`need`,
`ic_of_need` form via `need_anti`, `need_zero_fine`, `need_tendsto`),
Stage 821 (`s0`, `ic_of_strict`), Stage 1059 (`financing_feasible`),
Stage B3 (`deterrence_condition_for_truth`), Stage 1149
(`budget_identity`), Stage 1207 (`subscriptions_cannot_exceed_saving`).

**Status: PARTIAL.** Gains, penalty, unit cost, budget and auditor
payment form are supplied. Endogenous gain from Stage 1217 prices, a
per-job penalty schedule, auditor market structure, and collectability
of the slash against reachable assets are named open. Deterrence is
proved for risk-neutral operators with known audit rates; recognition
at the boundary is still not truth.

**Not claimed.** That real fines can be collected, that supplied gains
bound real false-job gains, which jobs to leave undeterred when the
budget is short, or any number about a real audit market. Governance
choice of penalty, fee form and budget is Wave 9.
-/

namespace ComputeAuditBudgetEquilibrium

open Finset Filter Topology

variable {ι : Type*} [Fintype ι]

/-- One audit market: false-job gain per operator or job class, the
common slash, the cost per unit of audit probability, and the audit
budget actually financed. All four are supplied institutional
parameters; the stage derives what deterrence costs given them. -/
structure AuditMarket (ι : Type*) [Fintype ι] where
  gain : ι → ℝ
  penalty : ℝ
  unitCost : ℝ
  budget : ℝ

/-- The least audit probability that deters job `i`: gain over slash
(Stage 1051 `least_audit`). -/
noncomputable def requiredAudit (m : AuditMarket ι) (i : ι) : ℝ :=
  m.gain i / m.penalty

/-- Total spend of an audit allocation `a` at the unit cost. -/
def auditSpend (m : AuditMarket ι) (a : ι → ℝ) : ℝ :=
  ∑ i, m.unitCost * a i

/-- **The deterrence budget is exact.** Deterring every job at the
least per-job rates fits the financed budget exactly when
`unitCost * (∑ i, gain i) / penalty ≤ budget`; each job's least
deterring rate is `gain i / penalty`; that rate's cost falls as the
penalty rises; and stake substitutes for audit at the exact rate
`B / S`. -/
theorem deterrence_budget_exact (m : AuditMarket ι) (hF : 0 < m.penalty)
    (hg : ∀ i, 0 ≤ m.gain i) (hc : 0 ≤ m.unitCost) :
    (auditSpend m (requiredAudit m) ≤ m.budget ↔
      m.unitCost * (∑ i, m.gain i) / m.penalty ≤ m.budget) ∧
    (∀ i, m.gain i ≤ requiredAudit m i * m.penalty ∧
      ∀ a, m.gain i ≤ a * m.penalty → requiredAudit m i ≤ a) ∧
    (∀ F', m.penalty ≤ F' → ∀ i,
      m.unitCost * (m.gain i / F') ≤ m.unitCost * requiredAudit m i) ∧
    (∀ D F F', 0 ≤ D → 0 < F → F ≤ F' →
      BoundedPenalty.need D F' ≤ BoundedPenalty.need D F) ∧
    (∀ B S₁ S₂, 0 ≤ B → 0 < S₁ → S₁ ≤ S₂ →
      ArbiterIncentives.minAudit B S₂ ≤ ArbiterIncentives.minAudit B S₁) := by
  refine ⟨?_, fun i => EvidenceCost.least_audit (G := m.gain i) (F := m.penalty) hF,
    fun F' hF' i => EvidenceCost.least_audit_cost (G := m.gain i) (F := m.penalty)
      (F' := F') (c := m.unitCost) (hg i) hc hF hF',
    fun D F F' hD hF0 hFF => BoundedPenalty.need_anti D F F' hD hF0 hFF,
    fun B S₁ S₂ hB h1 h12 => ArbiterIncentives.stake_audit_tradeoff hB h1 h12⟩
  show (∑ i, m.unitCost * (m.gain i / m.penalty)) ≤ m.budget ↔ _
  exact AdversarialComputeEvidence.audit_budget_sum_form Finset.univ m.gain
    (F := m.penalty) (c := m.unitCost) (B := m.budget)

/-- **NEGATIVE: a short budget leaves someone cheating.** Any allocation
inside a budget below the deterrence threshold leaves some job below
its deterring rate, with positive false-job profit scalable without
bound. Zero audit deters nothing, and at zero penalty only certain
audit deters. -/
theorem short_budget_someone_cheats (m : AuditMarket ι) (hF : 0 < m.penalty)
    (hc : 0 < m.unitCost) (a : ι → ℝ)
    (hplan : auditSpend m a ≤ m.budget)
    (hshort : m.budget < m.unitCost * (∑ i, m.gain i) / m.penalty) :
    (∃ i, a i < requiredAudit m i ∧ 0 < m.gain i - a i * m.penalty ∧
      ∀ bound : ℝ, ∃ n : ℕ, bound < n * (m.gain i - a i * m.penalty)) ∧
    (∀ i, 0 < m.gain i → ¬ m.gain i ≤ 0 * m.penalty) ∧
    (∀ (a' D : ℝ), 0 < D → (1 - a') * D ≤ a' * 0 → 1 ≤ a') := by
  have hsum : m.budget < ∑ i, m.unitCost * (m.gain i / m.penalty) := by
    by_contra h
    have hle : (∑ i, m.unitCost * (m.gain i / m.penalty)) ≤ m.budget :=
      le_of_not_gt h
    have := (AdversarialComputeEvidence.audit_budget_sum_form Finset.univ m.gain
      (F := m.penalty) (c := m.unitCost) (B := m.budget)).mp hle
    linarith
  obtain ⟨i, -, hi⟩ := AdversarialComputeEvidence.budget_short_someone_cheats
    Finset.univ m.gain a (F := m.penalty) (c := m.unitCost) (B := m.budget)
    hc hplan hsum
  have hlt : a i * m.penalty < m.gain i := (lt_div_iff₀ hF).mp hi
  have hpos : 0 < m.gain i - a i * m.penalty := by linarith
  have hscale : ∀ bound : ℝ,
      ∃ n : ℕ, bound < n * (m.gain i - a i * m.penalty) :=
    fun bound => (AdversarialComputeEvidence.underaudit_profits
      (price := m.gain i) (a := a i) (F := m.penalty) hlt bound).2
  exact ⟨⟨i, hi, hpos, hscale⟩,
    fun i hi => EvidenceCost.no_audit_no_deterrence (G := m.gain i)
      (F := m.penalty) hi,
    fun a' D hD h => BoundedPenalty.need_zero_fine a' D hD h⟩

/-- **The least-cost deterring allocation.** The per-job required-audit
profile deters every job, spends exactly the deterrence budget, is
least-cost among deterring allocations, and is the unique least-cost
one at positive unit cost. Randomised audit strictly dominates
deterministic audit at equal deterrence where Stage 308 applies. -/
theorem audit_allocation_equilibrium (m : AuditMarket ι) (hF : 0 < m.penalty)
    (hc : 0 < m.unitCost) :
    (∀ i, m.gain i ≤ requiredAudit m i * m.penalty) ∧
    auditSpend m (requiredAudit m)
      = m.unitCost * (∑ i, m.gain i) / m.penalty ∧
    (∀ a, (∀ i, m.gain i ≤ a i * m.penalty) →
      auditSpend m (requiredAudit m) ≤ auditSpend m a) ∧
    (∀ a, (∀ i, m.gain i ≤ a i * m.penalty) →
      auditSpend m a ≤ auditSpend m (requiredAudit m) →
      ∀ i, a i = requiredAudit m i) ∧
    (∀ (S : Type*) [Fintype S] [Nonempty S] (y R ad π : S → ℝ) (c : ℝ),
      0 < c → (∀ s, 0 ≤ π s) → (∀ s, R s < y s) →
      RandomAudit.IC y R ad → (∀ s, ad s = 0 ∨ ad s = 1) →
      (∃ s, 0 < π s ∧ ad s = 1) →
      RandomAudit.IC y R (RandomAudit.astar y R) ∧
      (∀ s, RandomAudit.astar y R s < 1) ∧
      (∀ s, RandomAudit.astar y R s ≤ ad s) ∧
      c * ∑ s, π s * RandomAudit.astar y R s < c * ∑ s, π s * ad s) := by
  have hdet : ∀ i, m.gain i ≤ requiredAudit m i * m.penalty :=
    fun i => (EvidenceCost.least_audit (G := m.gain i) (F := m.penalty) hF).1
  have hleast : ∀ a : ι → ℝ, (∀ i, m.gain i ≤ a i * m.penalty) →
      ∀ i, requiredAudit m i ≤ a i :=
    fun a ha i =>
      (EvidenceCost.least_audit (G := m.gain i) (F := m.penalty) hF).2 (a i) (ha i)
  refine ⟨hdet, ?_, ?_, ?_, ?_⟩
  · have h1 : m.unitCost * (∑ i, m.gain i) / m.penalty
        ≤ ∑ i, m.unitCost * (m.gain i / m.penalty) :=
      (AdversarialComputeEvidence.audit_budget_sum_form Finset.univ m.gain
        (F := m.penalty) (c := m.unitCost)
        (B := ∑ i, m.unitCost * (m.gain i / m.penalty))).mp le_rfl
    have h2 : (∑ i, m.unitCost * (m.gain i / m.penalty))
        ≤ m.unitCost * (∑ i, m.gain i) / m.penalty :=
      (AdversarialComputeEvidence.audit_budget_sum_form Finset.univ m.gain
        (F := m.penalty) (c := m.unitCost)
        (B := m.unitCost * (∑ i, m.gain i) / m.penalty)).mpr le_rfl
    show (∑ i, m.unitCost * (m.gain i / m.penalty)) = _
    exact le_antisymm h2 h1
  · intro a ha
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hleast a ha i) hc.le
  · intro a ha hspend i
    have hterm : ∀ j ∈ Finset.univ,
        0 ≤ m.unitCost * a j - m.unitCost * requiredAudit m j := by
      intro j _
      have := mul_le_mul_of_nonneg_left (hleast a ha j) hc.le
      linarith
    have hsum : (∑ j, (m.unitCost * a j - m.unitCost * requiredAudit m j)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : auditSpend m (requiredAudit m) ≤ auditSpend m a :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hleast a ha j) hc.le
      unfold auditSpend at h1 hspend
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum i (Finset.mem_univ i)
    have : m.unitCost * a i = m.unitCost * requiredAudit m i := by linarith
    exact mul_left_cancel₀ hc.ne' this
  · intro S _ _ y R ad π c hc0 hπ hres hd h01 hex
    exact ⟨RandomAudit.astar_ic y R (fun s => (hres s).le),
      fun s => RandomAudit.astar_lt_one y R hres s,
      fun s => RandomAudit.astar_le_det y R ad hres hd h01 s,
      RandomAudit.cost_saving y R ad π c hc0 hπ hres hd h01 hex⟩

/-- **The auditor's incentives.** Flat fee with zero penalty exposure
is corruptible; honesty holds exactly when the bribe is at most audit
probability times slash; the least audit of the auditor is `B / S`;
a contingent fee biases exactly like a side payment of the fee. -/
theorem auditor_incentives (f b q S : ℝ) :
    (q * S = 0 → 0 < b →
      ArbiterIncentives.honest f < ArbiterIncentives.wrong f b q S) ∧
    (ArbiterIncentives.wrong f b q S ≤ ArbiterIncentives.honest f ↔
      b ≤ q * S) ∧
    (ArbiterIncentives.contingentWrong f q S
      ≤ ArbiterIncentives.contingentHonest ↔ f ≤ q * S) ∧
    (∀ B, 0 < S → b ≤ B →
      ArbiterIncentives.wrong f b (ArbiterIncentives.minAudit B S) S
        ≤ ArbiterIncentives.honest f) ∧
    (∀ B, 0 < S →
      (∀ f', ArbiterIncentives.wrong f' B q S ≤ ArbiterIncentives.honest f') →
      ArbiterIncentives.minAudit B S ≤ q) :=
  ⟨fun hpen hb => ArbiterIncentives.flat_fee_corruptible hpen hb,
    ArbiterIncentives.honest_iff f b q S,
    ArbiterIncentives.contingent_fee_bias f q S,
    fun _B hS hb => ArbiterIncentives.minAudit_deters hS hb f,
    fun _B hS h => ArbiterIncentives.minAudit_least hS h⟩

/-- **The audit budget is financed, not conjured.** Booking the
deterrence spend on the Stage 1149 lines reduces closing cash
one-for-one; financed from subscriptions it is bounded by aggregate
saving plus retained (Stage 1207), the same saving that funds
capacity. The Stage 1059 feasibility form and the Stage 821 quality
substitute are stated alongside. -/
theorem audit_budget_financed (m : AuditMarket ι)
    (lines : ComputeFirmBudgetPath.Budget) (t : ℕ)
    (sm : EndogenousComputeSubscriptions.SubscriptionMarket ι)
    (hsav : ∀ i, 0 ≤ sm.saving i) (halloc : ∀ i, sm.alloc i ≤ 1)
    (α : ι → ℝ) (hα : ∑ i, α i = 1)
    (hfin : auditSpend m (requiredAudit m)
      ≤ EndogenousComputeSubscriptions.subscribed sm) :
    (lines.cash (t + 1) - auditSpend m (requiredAudit m)
      = lines.cash t + lines.receipts t + lines.resaleProceeds t
        + lines.financeIn t - lines.inputCost t - lines.wages t
        - (lines.maintenance t + auditSpend m (requiredAudit m))
        - lines.capex t - lines.distributions t) ∧
    auditSpend m (requiredAudit m)
      ≤ (∑ i, sm.saving i) + sm.retained ∧
    ((∑ i, sm.saving i) + sm.retained < sm.sought →
      ¬ EndogenousComputeSubscriptions.Clears sm) ∧
    (∀ n mm a c funds : ℝ, n * (mm + a * c) ≤ funds →
      n * mm + n * (a * c) ≤ funds) ∧
    (∀ a B k σ : ℝ, 0 < a → 0 ≤ B → 0 < k →
      EvidenceMechanism.s0 a B k ≤ σ →
      ClaimsIncentive.gain (1 - EvidenceMechanism.al a σ) B k ≤ 0) := by
  have hbound := EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving
    (ι := ι) sm hsav halloc α hα
  have hbudget := ComputeFirmBudgetPath.budget_identity (b := lines) t
  refine ⟨by linarith, hfin.trans hbound.1, hbound.2.1,
    fun n mm a c funds h => EvidenceFinancing.financing_feasible h,
    fun a B k σ ha hB hk hσ =>
      EvidenceMechanism.ic_of_strict (a := a) (B := B) (k := k) (σ := σ)
        ha hB hk hσ⟩

/-- **Regressions.** One job recovers the single-job budget identity
and the ESC bridge deterrence legs; required audit tends to zero as
the penalty grows; zero gains recover zero budget. -/
theorem regressions (m : AuditMarket ι) :
    (∀ g F c B : ℝ, (c * (g / F) ≤ B ↔ c * g / F ≤ B)) ∧
    (∀ (P : Type*) (b : RecognisedReceipts.DatedBook P)
      (_lines : ComputeFirmBudgetPath.Budget) (price a F : ℝ)
      (A : Type*) (auth : Finset A) (k w t : ℕ) (r : A → Bool)
      (e : EscPrimitives.Event ComputeEventStateContracts.JobKind),
      e.kind = .done →
      k ≤ EvidenceAdmission.authYes auth r →
      e.time ≤ t → t ≤ e.time + w →
      b.hist 0 = [e] → b.hist 1 = [e] →
      (b.state 0).paid = ∅ → (b.state 1).paid = {e.id} →
      RecognisedReceipts.settledOutage b 1
        = RecognisedReceipts.settledOutage b 0 →
      (price ≤ a * F → price - a * F ≤ 0) ∧
      (a * F < price → ∀ bound : ℝ, ∃ n : ℕ, bound < n * (price - a * F)) ∧
      EvidenceAdmission.Admits auth k w r t e ∧
      RecognisedReceipts.receipts b 0 = b.price) ∧
    (∀ D : ℝ, Tendsto (fun F => BoundedPenalty.need D F) atTop (𝓝 0)) ∧
    (∀ i, Tendsto (fun F => m.gain i / F) atTop (𝓝 0)) ∧
    ((∀ i, m.gain i = 0) → auditSpend m (requiredAudit m) = 0) := by
  refine ⟨?_, ?_, fun D => BoundedPenalty.need_tendsto D, ?_, ?_⟩
  · intro g F c B
    have h := AdversarialComputeEvidence.audit_budget_sum_form
      (Finset.univ : Finset (Fin 1)) (fun _ => g) (F := F) (c := c) (B := B)
    simpa [Fin.sum_univ_one] using h
  · intro P b lines price a F A auth k w t r e hdone hk h1 h2
      hhist0 hhist1 hpaid0 hpaid1 hout
    exact EscReplacementAndDistribution.deterrence_condition_for_truth
      (P := P) (b := b) (price := price) (a := a) (F := F)
      (A := A) (auth := auth) (k := k) (w := w) (t := t) (r := r)
      e hdone hk h1 h2 hhist0 hhist1 hpaid0 hpaid1 hout
  · intro i
    exact tendsto_const_nhds.div_atTop tendsto_id
  · intro hg
    simp [auditSpend, requiredAudit, hg]

/-- **NEGATIVE: underfunded audit is theatre.** A budget below the
deterrence threshold does not partially deter in aggregate: some job
cheats profitably at scale while the budget is still spent, and the
shortfall against the exact threshold is positive. Reporting the
spend as assurance overstates recognition quality by the undeterred
gain. -/
theorem underfunded_audit_theatre (m : AuditMarket ι) (hF : 0 < m.penalty)
    (hc : 0 < m.unitCost) (a : ι → ℝ)
    (hplan : auditSpend m a ≤ m.budget)
    (hshort : m.budget < m.unitCost * (∑ i, m.gain i) / m.penalty) :
    (∃ i, a i < requiredAudit m i ∧ 0 < m.gain i - a i * m.penalty ∧
      ∀ bound : ℝ, ∃ n : ℕ, bound < n * (m.gain i - a i * m.penalty)) ∧
    auditSpend m a ≤ m.budget ∧
    0 < m.unitCost * (∑ i, m.gain i) / m.penalty - m.budget :=
  ⟨(short_budget_someone_cheats m hF hc a hplan hshort).1, hplan, by linarith⟩

/-- **NEGATIVE: audit does not pay for itself.** At the deterrence
boundary every job's net false-job gain is exactly zero, so no
deterred gain is ever collected, while the deterrence spend is
strictly positive whenever some gain is, and every deterring
allocation spends at least that much. The budget is a real claim on
receipts or subscriptions. -/
theorem audit_not_self_financing (m : AuditMarket ι) (hF : 0 < m.penalty)
    (hg : ∀ i, 0 ≤ m.gain i) (hc : 0 < m.unitCost)
    (hex : ∃ i, 0 < m.gain i) :
    0 < auditSpend m (requiredAudit m) ∧
    auditSpend m (requiredAudit m)
      = m.unitCost * (∑ i, m.gain i) / m.penalty ∧
    (∀ a, (∀ i, m.gain i ≤ a i * m.penalty) →
      auditSpend m (requiredAudit m) ≤ auditSpend m a) ∧
    (∀ i, m.gain i - requiredAudit m i * m.penalty = 0) ∧
    (∀ receipts : ℝ,
      receipts - auditSpend m (requiredAudit m) < receipts) := by
  obtain ⟨-, hspend, hleast, -, -⟩ := audit_allocation_equilibrium.{_, 0} m hF hc
  have hsumpos : 0 < ∑ i, m.gain i := by
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => hg j)
      ⟨i, Finset.mem_univ i, hi⟩
  have hpos : 0 < auditSpend m (requiredAudit m) := by
    rw [hspend]
    exact div_pos (mul_pos hc hsumpos) hF
  refine ⟨hpos, hspend, hleast, ?_, fun receipts => by linarith⟩
  intro i
  show m.gain i - m.gain i / m.penalty * m.penalty = 0
  rw [div_mul_cancel₀ _ hF.ne', sub_self]

/-- **NEGATIVE: zero unit cost breaks audit uniqueness.**
`audit_allocation_equilibrium` needs the positive-cost hypothesis
`hc : 0 < m.unitCost` for its unique least-cost leg. The positive
penalty and a positive gain are retained. At zero unit cost a
strictly larger deterring allocation spends the same. Uniqueness
fails. -/
theorem zero_unit_cost_no_unique_audit_NEGATIVE (m : AuditMarket ι)
    (hF : 0 < m.penalty) (hc : m.unitCost = 0)
    (hex : ∃ i, 0 < m.gain i) :
    ∃ a : ι → ℝ, (∀ i, m.gain i ≤ a i * m.penalty) ∧
      auditSpend m a ≤ auditSpend m (requiredAudit m) ∧
      ∃ i, a i ≠ requiredAudit m i := by
  classical
  obtain ⟨i, -⟩ := hex
  refine ⟨Function.update (requiredAudit m) i
      (requiredAudit m i + 2), ?_, ?_, i, ?_⟩
  · intro j
    have hreq : requiredAudit m j * m.penalty = m.gain j := by
      unfold requiredAudit
      exact div_mul_cancel₀ _ hF.ne'
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      nlinarith [hreq, hF]
    · rw [Function.update_of_ne hj]
      exact le_of_eq hreq.symm
  · unfold auditSpend
    simp [hc]
  · rw [Function.update_self]
    exact ne_of_gt (by linarith)

#print axioms ComputeAuditBudgetEquilibrium.AuditMarket
#print axioms ComputeAuditBudgetEquilibrium.requiredAudit
#print axioms ComputeAuditBudgetEquilibrium.auditSpend
#print axioms ComputeAuditBudgetEquilibrium.deterrence_budget_exact
#print axioms ComputeAuditBudgetEquilibrium.short_budget_someone_cheats
#print axioms ComputeAuditBudgetEquilibrium.audit_allocation_equilibrium
#print axioms ComputeAuditBudgetEquilibrium.auditor_incentives
#print axioms ComputeAuditBudgetEquilibrium.audit_budget_financed
#print axioms ComputeAuditBudgetEquilibrium.regressions
#print axioms ComputeAuditBudgetEquilibrium.underfunded_audit_theatre
#print axioms ComputeAuditBudgetEquilibrium.audit_not_self_financing
#print axioms ComputeAuditBudgetEquilibrium.zero_unit_cost_no_unique_audit_NEGATIVE

end ComputeAuditBudgetEquilibrium
