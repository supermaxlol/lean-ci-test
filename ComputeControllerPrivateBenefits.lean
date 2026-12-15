/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ControlRights
import ControlledProduction
import ComputeGovernance
import ComputeOwnershipDistribution
import ComputeAuditBudgetEquilibrium
import DynamicOwnershipVoteCaps
import UnequalPatienceComputeVoting
import ComputeGovernanceCoalitions
import ComputeFirmBudgetPath
import ComputeSupplierOwnerLossPriority
import ComputeEventRevenueLedger
import VotingPower
import RepeatedComputeIssuanceVoting
import UnilateralControl
import NoArbitrageIssue

/-!
# Controller private benefits (Stage 1232)

Stage 1080 proved the static wedge: a controller with cash-flow
stake `s` and private benefit `b` approves an action changing
enterprise value by `dV` exactly when `b + s * dV > 0`, so a
value-destroying action is taken whenever `s * (-dV) < b`
(`ControlRights.wedge_destroys`), and Stage 1145 read a platform
fee paid to the controller as such a benefit (`fee_capture`). This
stage makes the controller a dated actor: a holder with a stake, a
private-benefit path and a fee rate on receipts, chosen under the
vote weights of Stages 1227–1231, extracting through budget lines,
facing audit (Stage 1220), caps (Stage 1231) and replacement by a
decisive coalition (Stage 1229). Private benefit is a transfer with
incidence, never interest: every unit extracted is booked on a
budget line or borne by outside holders in proportion to their
shares.

**Supplied:** the controller selection rule (largest capped weight,
a decisive coalition's nominee — deriving selection from bargaining
is named open, cf. Stage 1082), the benefit technology behind the
benefit path, the audit technology, and the menu of actions.
**Derived:** the alignment threshold stake, the extraction
equilibrium at the audit deterrence boundary, dated fee incidence,
selection dynamics under capture and under caps, the perk-menu
regression at dated weights, and the replacement bound.

**Results.**

* `alignment_threshold`: at each date the controller approves
  exactly when `stake * (-dV) < benefit t`; for a destroying
  action (`dV < 0`) this is `stake < benefit t / (-dV)`, so the
  threshold stake `s* = benefit t / (-dV)` is exact and alignment
  (`benefit t ≤ stake * (-dV)`) is `s* ≤ stake`. Zero benefit
  recovers Stage 1145 `cashflow_aligned` (Stage 1080
  `aligned_iff`); zero stake recovers Stage 1080
  `no_stake_follows_benefit`; the wedge leg is Stage 1145
  `fee_capture` with the outside holders' loss `(1 - stake) *
  (-dV)`. The base theorems omit `stake ∈ [0, 1]` and
  `benefit ≥ 0`; both are explicit hypotheses here.
* `extraction_equilibrium`: with the Stage 1220 audit market whose
  gain at the controller's job is the date's benefit, extraction
  at audit probability `a` is profitable exactly below the
  required audit rate `benefit t / penalty`; a benefit path is
  deterred at every date exactly when it never exceeds audit
  probability times penalty. The deterrence budget is exact
  (Stage 1220 `deterrence_budget_exact`): least-cost deterrence
  spends `unitCost * (∑ gain) / penalty`, financed inside the
  budget exactly when that fits, and the auditor is honest exactly
  when the bribe is at most audit probability times slash
  (`auditor_incentives`). Equilibrium extraction sits on the
  boundary, not at zero.
* `fee_incidence_dated`: a fee at rate `feeRate` on Stage 1217
  ledger receipts, booked on the Stage 1149 maintenance line,
  reduces closing cash one-for-one; outside holders bear the
  `(1 - stake)` share of the fee; the fee wedge on owners' return
  is Stage 1144 `fee_wedge`, dividends split by shares
  (`dividends_by_share`), and the fee-capture condition is
  date-indexed. In the Stage 1214 waterfall a senior fee unfunds
  replacement: receipts 10, fee 6 senior, replacement due 5 is
  paid 4, where without the fee it is paid 5; in general a senior
  fee weakly reduces the replacement payment.
* `controller_selection_dynamics`: under Stage 1228 capture, once
  the uniquely most patient type crosses one half of the shares it
  is eventually decisive alone at every quota `q < 1` — controller
  under any weight-based selection rule. Under the Stage 1231 cap
  condition no holder is decisive alone at any date (proved
  directly from `CapHolds`; Stage 1231 `cap_holds_along_path`
  supplies the condition along the retaken-vote path, restated as
  a leg), so a controller needs a coalition, and a minimal
  winning coalition has at least two members. Turnover is
  exhibited: weights `![3/5, 2/5]` make holder 0 decisive alone at
  quota `1/2`, weights `![2/5, 3/5]` make holder 1 decisive and
  holder 0 not.
* `perk_choice_regression`: Stage 410's menu at dated weights.
  Share voting chooses the loss-making perk capacity, equal voting
  chooses shutdown, and capped voting at cap `3/20` also chooses
  shutdown (objective `-1/400 < 0`); the minority loses `1/10`
  per date under the share-voted capacity, cumulating to
  `T * (-1/10)` over `T` dates. Without private benefits every
  rule chooses exactly the profit-maximising capacities (Stage 410
  `unanimity`).
* `replacement_deterrence`: extraction `e` against a continuation
  loss `Δ` on replacement nets `e - Δ` in the Stage 1080 gain
  form, so credible replacement bounds extraction by `Δ` exactly.
  Replacement is credible exactly when the controller does not
  block: if the complement is decisive a minimal winning
  replacement coalition exists not containing the controller; the
  controller blocks exactly when its weight is at least `(1 - q)`
  of the total (Stage 1229 `blocking_characterisation`), and then
  the complement cannot decide — entrenchment by blocking
  minority.
* `controller_capture_despite_rules` (NEGATIVE): an exhibited
  controller (stake `1/10`, benefit `1` every date) approves a
  change destroying `5` every date, gain `1/2 > 0`, while audit
  sits exactly on the deterrence boundary (required audit `1/4`
  at penalty `4`, spend equal to budget, net extraction gain
  zero), the Stage 1231 cap holds at every date with no singleton
  decisive, and share voting chooses the perk capacity. Outside
  holders lose `9/2` per date, cumulating without bound.
  Governance bounds extraction; while a positive benefit is
  available it does not eliminate it. (The appeal leg is Stage
  1234, not yet landed; it is not cited here.)
* `alignment_not_free` (NEGATIVE): below the threshold stake,
  buying alignment means transferring `s* - stake` of the shares,
  worth `(s* - stake) * V > 0` at firm value `V`, taken from the
  outside holders' claim exactly; at the threshold stake the
  controller no longer approves the destroying action. If the
  benefit exceeds the value destroyed, the threshold stake exceeds
  one and even a sole owner approves — stake alone cannot align.
  A grant-funded transfer is Stage 1145 `grant_vote_transfers`:
  the transfer is priced, with incidence, never free.

**Built on.** `ControlRights` (Stage 1080: `gain`, `aligned_iff`,
`wedge_destroys`, `outside_loss`, `no_stake_follows_benefit`);
`ControlledProduction` (Stage 410: `objective`, `Chosen`,
`unanimity`, `share_voting_chooses_one`,
`equal_voting_chooses_zero`, `minority_loses`; its menu's profit
is `CycleProduction.profit`); `ComputeGovernance` (Stage 1145:
`fee_capture`, `cashflow_aligned`, `grant_vote_transfers`);
`ComputeOwnershipDistribution` (Stage 1144: `fee_wedge`,
`dividends_by_share`); `ComputeAuditBudgetEquilibrium` (Stage
1220: `AuditMarket`, `requiredAudit`, `auditSpend`,
`deterrence_budget_exact`, `audit_allocation_equilibrium`,
`auditor_incentives`); `DynamicOwnershipVoteCaps` (Stage 1231:
`cappedWeights`, `CapHolds`, `cap_holds_along_path`,
`cap_not_decentralisation`); `UnequalPatienceComputeVoting` (Stage
1228: `PatienceVote`, `toRepeated`, `patience_path`,
`eventual_rule_capture`); `ComputeGovernanceCoalitions` (Stage
1229: `Blocking`, `MinimalWinning`, `blocking_characterisation`,
`minimal_winning_exists`); `ComputeFirmBudgetPath` (Stage 1149:
`Budget`, `budget_identity`); `ComputeSupplierOwnerLossPriority`
(Stage 1214: `Waterfall`, `payReplacement`, `waterfall_exhausts`);
`ComputeEventRevenueLedger` (Stage 1217: `RevenueLedger`,
`ledgerReceipts`); `VotingPower` (Stage 1081: `weight`,
`Decisive`); `RepeatedComputeIssuanceVoting` (Stage 1227:
`RepeatedVote`, `votePath`, `lamAt`);
`UnilateralControl` (Stage 1084: `capped` — not the Stage 406
share-normalised cap, same name, reversed arguments, always
qualified); `NoArbitrageIssue` (Stage 887: `pstar`).

**Status: PARTIAL.** The alignment threshold, extraction
equilibrium at the audit boundary, dated fee incidence, selection
dynamics, perk regression and replacement bound are proved given
supplied selection rule, benefit technology, audit technology and
action menu. Selection bargaining (cf. Stage 1082) and the benefit
technology are supplied, not derived; appeal is Stage 1234 and is
not cited.

**Not claimed.** That any real controller's benefit path is
observable, that the stated audit technology is attainable, or
that governance at any of these settings eliminates extraction —
the first NEGATIVE is exactly that it need not.
-/

namespace ComputeControllerPrivateBenefits

open Finset Filter Topology

/-- A dated controller: the holder, its cash-flow stake, its
private-benefit path (chosen, supplied technology), and its fee
rate on receipts in the Stage 1144 `fee_wedge` form. The selection
rule that installs this holder is supplied; deriving selection
from bargaining is named open. -/
structure Controller (I : Type*) where
  holder : I
  stake : ℝ
  benefit : ℕ → ℝ
  feeRate : ℝ

/-- The controller's gain from an action changing enterprise value
by `dV` at date `t`: Stage 1080 `gain` at the dated benefit. -/
def extractionGain {I : Type*} (c : Controller I) (dV : ℝ) (t : ℕ) : ℝ :=
  ControlRights.gain c.stake dV (c.benefit t)

/-- The fee taken on a receipts amount at the controller's rate. -/
def feeAt {I : Type*} (c : Controller I) (receipts : ℝ) : ℝ :=
  c.feeRate * receipts

#print axioms ComputeControllerPrivateBenefits.Controller
#print axioms ComputeControllerPrivateBenefits.extractionGain
#print axioms ComputeControllerPrivateBenefits.feeAt

/-- **The alignment threshold is exact.** The controller approves
exactly when `stake * (-dV) < benefit t`; for a destroying action
this is `stake < benefit t / (-dV)`, and alignment is the reverse
inequality at the threshold stake `benefit t / (-dV)`. Zero
benefit and zero stake recover the Stage 1080/1145 regressions;
the wedge leg carries the outside holders' loss. -/
theorem alignment_threshold {I : Type*} (c : Controller I) (t : ℕ) (dV : ℝ)
    (hs0 : 0 ≤ c.stake) (hs1 : c.stake ≤ 1) (hb : 0 ≤ c.benefit t) :
    (0 < extractionGain c dV t ↔ c.stake * (-dV) < c.benefit t) ∧
    (dV < 0 → (0 < extractionGain c dV t ↔
      c.stake < c.benefit t / (-dV))) ∧
    (dV < 0 → (c.benefit t ≤ c.stake * (-dV) ↔
      c.benefit t / (-dV) ≤ c.stake)) ∧
    (c.benefit t = 0 → 0 < c.stake →
      (0 < extractionGain c dV t ↔ 0 < dV)) ∧
    (c.stake = 0 → (0 < extractionGain c dV t ↔ 0 < c.benefit t)) ∧
    (c.stake * (-dV) < c.benefit t → ∀ V : ℝ,
      0 < extractionGain c dV t ∧
      (1 - c.stake) * (V + dV) - (1 - c.stake) * V
        = -((1 - c.stake) * (-dV))) ∧
    (0 ≤ 1 - c.stake ∧ 0 ≤ c.benefit t) ∧
    (dV ≤ 0 → 0 ≤ c.stake * (-dV)) := by
  have hgain : extractionGain c dV t = c.benefit t + c.stake * dV := rfl
  refine ⟨?_, fun hdV => ?_, fun hdV => ?_, fun hb0 hs => ?_,
    fun hs => ?_, fun h V => ?_, ⟨by linarith, hb⟩,
    fun hdV => mul_nonneg hs0 (by linarith)⟩
  · rw [hgain]
    constructor <;> intro h <;> linarith
  · rw [hgain, lt_div_iff₀ (show (0 : ℝ) < -dV by linarith)]
    constructor <;> intro h <;> linarith
  · rw [div_le_iff₀ (show (0 : ℝ) < -dV by linarith)]
  · have h := ComputeGovernance.cashflow_aligned (s := c.stake)
      (dV := dV) hs
    unfold extractionGain
    rw [hb0]
    exact h
  · unfold extractionGain
    rw [hs]
    exact ControlRights.no_stake_follows_benefit dV (c.benefit t)
  · obtain ⟨h1, h2⟩ := ComputeGovernance.fee_capture (s := c.stake)
      (dV := dV) (b := c.benefit t) (V := V) h
    exact ⟨h1, h2⟩

/-- **Extraction equilibrium at the audit boundary.** When the
Stage 1220 audit market's gain at the controller's job is the
date's benefit, extraction at audit probability `a` is profitable
exactly below the required audit rate; a benefit path is deterred
at every date exactly when it never exceeds audit probability
times penalty. Least-cost deterrence spends exactly
`unitCost * (∑ gain) / penalty`, inside the budget exactly when
that fits; the auditor is honest exactly when the bribe is at
most audit probability times slash. -/
theorem extraction_equilibrium {I ι : Type*} [Fintype ι]
    (c : Controller I) (t : ℕ)
    (m : ComputeAuditBudgetEquilibrium.AuditMarket ι) (i : ι)
    (hF : 0 < m.penalty) (hg : ∀ j, 0 ≤ m.gain j)
    (hc : 0 < m.unitCost) (hgain : m.gain i = c.benefit t) :
    (∀ a : ℝ, 0 < c.benefit t - a * m.penalty ↔
      a < ComputeAuditBudgetEquilibrium.requiredAudit m i) ∧
    (m.gain i ≤ ComputeAuditBudgetEquilibrium.requiredAudit m i
        * m.penalty ∧
      ∀ a, m.gain i ≤ a * m.penalty →
        ComputeAuditBudgetEquilibrium.requiredAudit m i ≤ a) ∧
    (∀ a : ℕ → ℝ, (∀ s, c.benefit s ≤ a s * m.penalty) ↔
      ∀ s, ¬ 0 < c.benefit s - a s * m.penalty) ∧
    (ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m) ≤ m.budget ↔
      m.unitCost * (∑ j, m.gain j) / m.penalty ≤ m.budget) ∧
    ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m)
      = m.unitCost * (∑ j, m.gain j) / m.penalty ∧
    (∀ f b q S : ℝ,
      (ArbiterIncentives.wrong f b q S ≤ ArbiterIncentives.honest f ↔
        b ≤ q * S)) := by
  obtain ⟨hbudget, hleast, -, -, -⟩ :=
    ComputeAuditBudgetEquilibrium.deterrence_budget_exact (ι := ι) m hF hg
      hc.le
  refine ⟨fun a => ?_, hleast i,
    fun a => by
      constructor <;> intro h s <;> have hs := h s <;> linarith,
    hbudget, ?_, fun f b q S =>
      (ComputeAuditBudgetEquilibrium.auditor_incentives f b q S).2.1⟩
  · unfold ComputeAuditBudgetEquilibrium.requiredAudit
    rw [hgain, lt_div_iff₀ hF]
    constructor <;> intro h <;> linarith
  · exact (ComputeAuditBudgetEquilibrium.audit_allocation_equilibrium.{u_2, 0}
      (ι := ι) m hF hc).2.1

/-- **Dated fee incidence.** The fee on Stage 1217 ledger receipts,
booked on the Stage 1149 maintenance line, reduces closing cash
one-for-one; outside holders bear the `(1 - stake)` share; the
Stage 1144 fee wedge and dividend split hold at the fee rate; the
fee-capture condition is date-indexed. A senior fee unfunds
replacement in the Stage 1214 waterfall, exhibited and in
general. -/
theorem fee_incidence_dated {I P K : Type*} [DecidableEq K]
    (c : Controller I)
    (L : ComputeEventRevenueLedger.RevenueLedger P K)
    (lines : ComputeFirmBudgetPath.Budget) (t : ℕ) (dV : ℝ) :
    (lines.cash (t + 1)
        - feeAt c (ComputeEventRevenueLedger.ledgerReceipts L t)
      = lines.cash t + lines.receipts t + lines.resaleProceeds t
        + lines.financeIn t - lines.inputCost t - lines.wages t
        - (lines.maintenance t
          + feeAt c (ComputeEventRevenueLedger.ledgerReceipts L t))
        - lines.capex t - lines.distributions t) ∧
    (∀ V : ℝ,
      (1 - c.stake)
          * (V - feeAt c (ComputeEventRevenueLedger.ledgerReceipts L t))
        - (1 - c.stake) * V
      = -((1 - c.stake)
          * feeAt c (ComputeEventRevenueLedger.ledgerReceipts L t))) ∧
    (0 < c.feeRate → ∀ ρ : ℝ, 0 < ρ →
      (1 - c.feeRate) * ρ < ρ ∧
      (c.feeRate < 1 →
        (1 - c.feeRate) * (ρ / (1 - c.feeRate)) = ρ ∧
        ρ < ρ / (1 - c.feeRate))) ∧
    (∀ (H : Type*) [Fintype H] (α : H → ℝ), (∀ j, 0 ≤ α j) →
      (∑ j, α j) = 1 → ∀ (xs : List ℝ) (b d : ℝ), 0 ≤ d →
      d ≤ b - FormationLedgerCore.bufferNeeded xs →
      (∑ j, α j * d) = d ∧ ∀ j, 0 ≤ α j * d) ∧
    (c.stake * (-dV) < c.benefit t → ∀ V : ℝ,
      0 < extractionGain c dV t ∧
      (1 - c.stake) * (V + dV) - (1 - c.stake) * V
        = -((1 - c.stake) * (-dV))) ∧
    (∀ w : ComputeSupplierOwnerLossPriority.Waterfall,
      0 ≤ w.receipts → 0 ≤ w.supplierDue → 0 ≤ w.replacementDue →
      0 ≤ w.ownerDue →
      ComputeSupplierOwnerLossPriority.paySupplier w
        + ComputeSupplierOwnerLossPriority.payReplacement w
        + ComputeSupplierOwnerLossPriority.payOwner w
        = min w.receipts
            (w.supplierDue + w.replacementDue + w.ownerDue)) ∧
    ComputeSupplierOwnerLossPriority.payReplacement
        ⟨10, 6, 5, 4⟩ = 4 ∧
    ComputeSupplierOwnerLossPriority.payReplacement
        ⟨10, 0, 5, 4⟩ = 5 ∧
    (∀ R fee repl own : ℝ, 0 ≤ fee →
      ComputeSupplierOwnerLossPriority.payReplacement
          ⟨R, fee, repl, own⟩
        ≤ ComputeSupplierOwnerLossPriority.payReplacement
          ⟨R, 0, repl, own⟩) := by
  have hbudget := ComputeFirmBudgetPath.budget_identity (b := lines) t
  refine ⟨by linarith, fun V => by ring,
    fun hφ ρ hρ => ComputeOwnershipDistribution.fee_wedge hφ hρ,
    fun H _inst α hα hsum xs b d hd0 hd =>
      ⟨(ComputeOwnershipDistribution.dividends_by_share α hα hsum xs
          (b := b) (d := d) hd0 hd).2.1,
        (ComputeOwnershipDistribution.dividends_by_share α hα hsum xs
          (b := b) (d := d) hd0 hd).2.2⟩,
    fun h V => ?_,
    fun w hr hs hp ho =>
      (ComputeSupplierOwnerLossPriority.waterfall_exhausts w hr hs hp
        ho).1,
    by norm_num [ComputeSupplierOwnerLossPriority.payReplacement],
    by norm_num [ComputeSupplierOwnerLossPriority.payReplacement],
    fun R fee repl own hfee => ?_⟩
  · obtain ⟨h1, h2⟩ := ComputeGovernance.fee_capture (s := c.stake)
      (dV := dV) (b := c.benefit t) (V := V) h
    exact ⟨h1, h2⟩
  · show min repl (max (R - fee) 0) ≤ min repl (max (R - 0) 0)
    exact min_le_min le_rfl (max_le_max (by linarith) le_rfl)

/-- **Controller selection dynamics.** Under Stage 1228 capture the
uniquely most patient type, once above one half of the shares, is
eventually decisive alone at every quota below one. Under the
Stage 1231 cap condition no holder is decisive alone, so a
controller needs a coalition and every minimal winning coalition
has at least two members; Stage 1231 `cap_holds_along_path`
supplies the condition along the retaken-vote path. Turnover of
the decisive holder is exhibited. -/
theorem controller_selection_dynamics {I : Type*} [Fintype I]
    [DecidableEq I] [Nonempty I]
    (p : UnequalPatienceComputeVoting.PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    {i : I} (hi0 : 0 < p.x0 i) (hmax : ∀ j, j ≠ i → p.β j < p.β i) :
    (∀ T, 1 / 2 < RepeatedComputeIssuanceVoting.votePath
        (UnequalPatienceComputeVoting.toRepeated p) T i →
      ∀ q : ℝ, q < 1 → ∀ᶠ t in Filter.atTop,
        VotingPower.Decisive
          (RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t) q {i}) ∧
    (∀ (κ q : ℝ) (x : I → ℝ),
      DynamicOwnershipVoteCaps.CapHolds κ q x →
      ∀ j, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights κ x) q {j}) ∧
    (∀ (κ q : ℝ) (x : I → ℝ),
      (∀ j, 0 ≤ DynamicOwnershipVoteCaps.cappedWeights κ x j) →
      0 ≤ q → DynamicOwnershipVoteCaps.CapHolds κ q x →
      VotingPower.Decisive
          (DynamicOwnershipVoteCaps.cappedWeights κ x) q Finset.univ →
      ∃ T : Finset I, T ⊆ Finset.univ ∧
        ComputeGovernanceCoalitions.MinimalWinning
          (DynamicOwnershipVoteCaps.cappedWeights κ x) q T ∧
        ∃ a b : I, a ∈ T ∧ b ∈ T ∧ a ≠ b) ∧
    (∀ (v : RepeatedComputeIssuanceVoting.RepeatedVote I)
        (κ q L f0 : ℝ) (i0 : I),
      v.wt = (fun s : I → ℝ =>
        DynamicOwnershipVoteCaps.cappedWeights κ s) →
      0 < v.γ → 0 ≤ v.lo → v.lo ≤ 1 →
      (∀ t j, 0 ≤ v.saveW t j) → (∀ t, 0 < v.saveW t i0) →
      VotedOwnership.Simplex v.x0 → 0 < v.x0 i0 →
      (∀ j, f0 ≤ v.x0 j) →
      (∀ t, RepeatedComputeIssuanceVoting.lamAt v t ≤ L) →
      L < 1 → 0 ≤ q →
      κ ≤ q * ((Fintype.card I : ℝ) *
        min (min f0 ((1 - L) * v.γ / (Fintype.card I : ℝ)
          / (1 + v.γ))) κ) →
      ∀ t j, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights κ
          (RepeatedComputeIssuanceVoting.votePath v t)) q {j}) ∧
    (VotingPower.Decisive ![3 / 5, 2 / 5] (1 / 2) {0} ∧
      ¬ VotingPower.Decisive ![2 / 5, 3 / 5] (1 / 2) {0} ∧
      VotingPower.Decisive ![2 / 5, 3 / 5] (1 / 2) {1}) := by
  have hsimplex := (UnequalPatienceComputeVoting.patience_path p hγ hlo0
    hlo1 hβ hx0).1
  have hcap : ∀ (κ q : ℝ) (x : I → ℝ),
      DynamicOwnershipVoteCaps.CapHolds κ q x →
      ∀ j, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights κ x) q {j} := by
    intro κ q x hcapx j hdec
    have hle : DynamicOwnershipVoteCaps.cappedWeights κ x j ≤ κ :=
      min_le_right (x j) κ
    unfold VotingPower.Decisive VotingPower.weight at hdec
    rw [Finset.sum_singleton] at hdec
    have hcap' : κ ≤ q * VotingPower.weight
        (DynamicOwnershipVoteCaps.cappedWeights κ x) Finset.univ := hcapx
    unfold VotingPower.weight at hcap'
    linarith
  refine ⟨fun T hT q hq => ?_, hcap, fun κ q x hw hq hcapx hdec => ?_,
    fun v κ q L f0 i0 hwt hγ' hlo0' hlo1' hsave0 hsave hx0' hi0' hf0 hL hL1 hq
      hκq => ?_,
    by norm_num [VotingPower.Decisive, VotingPower.weight,
      Fin.sum_univ_two]⟩
  · obtain ⟨hcapture, -⟩ := UnequalPatienceComputeVoting.eventual_rule_capture
      p hγ hlo0 hlo1 hβ hx0 hi0 hmax
    obtain ⟨-, hlim, -⟩ := hcapture T hT
    have hev := hlim.eventually (Ioi_mem_nhds hq)
    filter_upwards [hev] with t ht
    show q * VotingPower.weight
        (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) Finset.univ
      < VotingPower.weight
        (RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t) {i}
    unfold VotingPower.weight
    rw [Finset.sum_singleton, (hsimplex t).2, mul_one]
    exact ht
  · obtain ⟨T, hTsub, hTmin⟩ :=
      (ComputeGovernanceCoalitions.minimal_winning_exists hw hdec).1
    refine ⟨T, hTsub, hTmin, ?_⟩
    have htotal : 0 ≤ ∑ i,
        DynamicOwnershipVoteCaps.cappedWeights κ x i :=
      Finset.sum_nonneg fun j _ => hw j
    have hne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      have hdec0 := hTmin.1
      unfold VotingPower.Decisive VotingPower.weight at hdec0
      simp at hdec0
      nlinarith [mul_nonneg hq htotal]
    obtain ⟨a, ha⟩ := hne
    by_cases htwo : ∃ b ∈ T, b ≠ a
      · obtain ⟨b, hb, hba⟩ := htwo
        exact ⟨a, b, ha, hb, fun h => hba h.symm⟩
      · have hT : T = {a} := by
          apply Finset.Subset.antisymm
          · intro b hb
            rw [Finset.mem_singleton]
            by_contra hba
            exact htwo ⟨b, hb, hba⟩
          · intro b hb
            rw [Finset.mem_singleton] at hb
            rw [hb]
            exact ha
        rw [hT] at hTmin
        exact absurd hTmin.1 (hcap κ q x hcapx a)
  · exact (DynamicOwnershipVoteCaps.cap_holds_along_path v i0 hwt hγ'
      hlo0' hlo1' hsave0 hsave hx0' hi0' hf0 hL hL1 hq hκq).2.2.2.1

/-- **The perk menu at dated weights.** Stage 410's counterexample:
share voting chooses the loss-making perk capacity, equal voting
and capped voting at cap `3/20` choose shutdown; the minority
loses `1/10` per date under the share-voted capacity, cumulating
over any horizon. Without private benefits every rule chooses
exactly the profit-maximising capacities. -/
theorem perk_choice_regression :
    (ControlledProduction.Chosen ControlledProduction.menu 1
        ControlledProduction.own ControlledProduction.own
        ControlledProduction.perk 1 ∧
      ¬ ControlledProduction.Chosen ControlledProduction.menu 1
        ControlledProduction.own ControlledProduction.own
        ControlledProduction.perk 0) ∧
    (ControlledProduction.Chosen ControlledProduction.menu 1
        CycleGovernance.equalVote ControlledProduction.own
        ControlledProduction.perk 0 ∧
      ¬ ControlledProduction.Chosen ControlledProduction.menu 1
        CycleGovernance.equalVote ControlledProduction.own
        ControlledProduction.perk 1) ∧
    (ControlledProduction.Chosen ControlledProduction.menu 1
        (UnilateralControl.capped ControlledProduction.own (3 / 20))
        ControlledProduction.own ControlledProduction.perk 0 ∧
      ¬ ControlledProduction.Chosen ControlledProduction.menu 1
        (UnilateralControl.capped ControlledProduction.own (3 / 20))
        ControlledProduction.own ControlledProduction.perk 1) ∧
    (∀ T : ℕ, (∑ t ∈ Finset.range T,
        (ControlledProduction.own false
            * CycleProduction.profit ControlledProduction.menu 1 1
          + ControlledProduction.perk false 1
          - (ControlledProduction.own false
            * CycleProduction.profit ControlledProduction.menu 1 0
            + ControlledProduction.perk false 0)))
      = T * (-1 / 10)) ∧
    (∀ (H : Type*) [Fintype H] (M : CycleProduction.Menu) (q : ℝ)
      (w s : H → ℝ), 0 < ∑ j, w j * s j → ∀ k : ℕ,
      ControlledProduction.Chosen M q w s (fun _ _ => 0) k ↔
        CycleProduction.Optimal M q k) := by
  have hobj0 : ControlledProduction.objective ControlledProduction.menu 1
      (UnilateralControl.capped ControlledProduction.own (3 / 20))
      ControlledProduction.own ControlledProduction.perk 0 = 0 := by
    unfold ControlledProduction.objective
    rw [Fintype.sum_bool]
    norm_num [ControlledProduction.own, ControlledProduction.perk,
      CycleProduction.profit, ControlledProduction.menu,
      UnilateralControl.capped]
  have hobj1 : ControlledProduction.objective ControlledProduction.menu 1
      (UnilateralControl.capped ControlledProduction.own (3 / 20))
      ControlledProduction.own ControlledProduction.perk 1
      = -1 / 400 := by
    unfold ControlledProduction.objective
    rw [Fintype.sum_bool]
    norm_num [ControlledProduction.own, ControlledProduction.perk,
      CycleProduction.profit, ControlledProduction.menu,
      UnilateralControl.capped]
  refine ⟨ControlledProduction.share_voting_chooses_one,
    ControlledProduction.equal_voting_chooses_zero, ⟨⟨?_, ?_⟩, ?_⟩,
    fun T => ?_,
    fun H _inst M q w s hpos k =>
      ControlledProduction.unanimity (H := H) M q w s hpos k⟩
  · simp [ControlledProduction.menu]
  · intro k hk
    simp only [ControlledProduction.menu, Finset.mem_insert,
      Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp only [hobj0, hobj1] <;> norm_num
  · rintro ⟨-, h⟩
    have hle := h 0 (by simp [ControlledProduction.menu])
    rw [hobj0, hobj1] at hle
    norm_num at hle
  · have hterm : ∀ t : ℕ,
        ControlledProduction.own false
            * CycleProduction.profit ControlledProduction.menu 1 1
          + ControlledProduction.perk false 1
          - (ControlledProduction.own false
            * CycleProduction.profit ControlledProduction.menu 1 0
            + ControlledProduction.perk false 0) = -1 / 10 :=
      fun t => by
        norm_num [ControlledProduction.own, ControlledProduction.perk,
          CycleProduction.profit, ControlledProduction.menu]
    rw [Finset.sum_congr rfl (fun t _ => hterm t), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]

/-- **Replacement deterrence and entrenchment.** Extraction `e`
against a continuation loss `Δ` on replacement nets `e - Δ` in
the Stage 1080 gain form, so credible replacement bounds
extraction by `Δ` exactly. Replacement is credible exactly when
the controller does not block: then a minimal winning replacement
coalition exists not containing it. The controller blocks exactly
when its weight is at least `(1 - q)` of the total, and then the
complement cannot decide. -/
theorem replacement_deterrence {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℝ) (hw : ∀ j, 0 ≤ w j) (q : ℝ) (i : I) :
    (∀ e Δ : ℝ, ControlRights.gain 1 (-Δ) e = e - Δ ∧
      (e ≤ Δ ↔ ¬ 0 < ControlRights.gain 1 (-Δ) e)) ∧
    (¬ ComputeGovernanceCoalitions.Blocking w q {i} →
      ∃ T : Finset I, T ⊆ ({i}ᶜ : Finset I) ∧
        ComputeGovernanceCoalitions.MinimalWinning w q T ∧ i ∉ T) ∧
    (ComputeGovernanceCoalitions.Blocking w q {i} ↔
      (1 - q) * VotingPower.weight w Finset.univ ≤ w i) ∧
    (ComputeGovernanceCoalitions.Blocking w q {i} →
      ¬ VotingPower.Decisive w q ({i}ᶜ : Finset I)) := by
  have hweight : VotingPower.weight w {i} = w i := by
    unfold VotingPower.weight
    exact Finset.sum_singleton _ _
  refine ⟨fun e Δ => ⟨by unfold ControlRights.gain; ring, ?_⟩,
    fun hnb => ?_, ?_, fun h => h⟩
  · unfold ControlRights.gain
    constructor <;> intro h <;> linarith
  · classical
    have hdec : VotingPower.Decisive w q ({i}ᶜ : Finset I) :=
      of_not_not hnb
    obtain ⟨T, hTsub, hTmin⟩ :=
      (ComputeGovernanceCoalitions.minimal_winning_exists hw hdec).1
    exact ⟨T, hTsub, hTmin,
      fun hi => (Finset.mem_compl.mp (hTsub hi))
        (Finset.mem_singleton_self i)⟩
  · have h := (ComputeGovernanceCoalitions.blocking_characterisation
      (w := w) hw (q := q) (S := {i})).1
    rwa [hweight] at h

/-- **NEGATIVE: capture persists despite the rules.** An exhibited
controller with stake `1/10` and benefit `1` every date approves a
change destroying `5` every date, while audit sits exactly on
the Stage 1220 deterrence boundary (required audit `1/4` at
penalty `4`, deterrence spend equal to the budget, net extraction
gain zero), the Stage 1231 cap holds at every date with no
singleton decisive, and share voting chooses the perk capacity.
Outside holders lose `9/2` per date, cumulating without bound.
Governance bounds extraction; while a positive benefit is
available it does not eliminate it. The appeal leg is Stage 1234,
not yet landed, and is not cited. -/
theorem controller_capture_despite_rules :
    ∃ c : Controller (Fin 3),
      c.stake = 1 / 10 ∧ (∀ t, c.benefit t = 1) ∧
      (∀ t, 0 < extractionGain c (-5) t ∧
        c.benefit t - (1 / 4) * 4 = 0) ∧
      (∀ T : ℕ, (∑ t ∈ Finset.range T, (9 / 10 : ℝ) * 5)
        = T * (9 / 2)) ∧
      ComputeAuditBudgetEquilibrium.requiredAudit
          (⟨fun _ => 1, 4, 1, 1 / 4⟩ :
            ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1)) (0 : Fin 1) = 1 / 4 ∧
      ComputeAuditBudgetEquilibrium.auditSpend
          (⟨fun _ => 1, 4, 1, 1 / 4⟩ :
            ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1))
          (ComputeAuditBudgetEquilibrium.requiredAudit
            (⟨fun _ => 1, 4, 1, 1 / 4⟩ :
            ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1))) = 1 / 4 ∧
      (∀ t : ℕ, DynamicOwnershipVoteCaps.CapHolds (2 / 5) (1 / 2)
          ![3 / 5, 1 / 5, 1 / 5] ∧
        ∀ j, ¬ VotingPower.Decisive
          (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
            ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {j}) ∧
      ControlledProduction.Chosen ControlledProduction.menu 1
        ControlledProduction.own ControlledProduction.own
        ControlledProduction.perk 1 := by
  refine ⟨⟨0, 1 / 10, fun _ => 1, 1 / 10⟩, rfl, fun t => rfl,
    fun t => ⟨?_, by norm_num⟩, fun T => ?_, ?_, ?_,
    DynamicOwnershipVoteCaps.cap_not_decentralisation.1,
    ControlledProduction.share_voting_chooses_one.1⟩
  · show 0 < (1 : ℝ) + 1 / 10 * -5
    norm_num
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · norm_num [ComputeAuditBudgetEquilibrium.requiredAudit]
  · norm_num [ComputeAuditBudgetEquilibrium.auditSpend,
      ComputeAuditBudgetEquilibrium.requiredAudit, Fin.sum_univ_one]

/-- **NEGATIVE: alignment is not free.** Below the threshold stake
`benefit t / (-dV)`, buying alignment transfers that stake gap
from the outside holders, worth `(s* - stake) * V > 0` at firm
value `V`, taken from their claim exactly; at the threshold stake
the controller no longer approves the destroying action. If the
benefit exceeds the value destroyed the threshold stake exceeds
one and even a sole owner approves: stake alone cannot align. A
grant-funded transfer is priced by Stage 1145
`grant_vote_transfers`. -/
theorem alignment_not_free {I : Type*} (c : Controller I) (t : ℕ)
    (dV V : ℝ) (hdV : dV < 0) (hV : 0 < V) (hb : 0 < c.benefit t)
    (hs : c.stake < c.benefit t / (-dV)) :
    (0 < c.benefit t / (-dV)) ∧
    (0 < (c.benefit t / (-dV) - c.stake) * V) ∧
    ((1 - c.benefit t / (-dV)) * V
      = (1 - c.stake) * V - (c.benefit t / (-dV) - c.stake) * V) ∧
    (0 < extractionGain c dV t) ∧
    (c.benefit t / (-dV) ≤ 1 → ¬ 0 < extractionGain
      ⟨c.holder, c.benefit t / (-dV), c.benefit, c.feeRate⟩ dV t) ∧
    (-dV < c.benefit t → 1 < c.benefit t / (-dV) ∧
      0 < ControlRights.gain 1 dV (c.benefit t)) ∧
    (∀ V0 γ lam : ℝ, 0 < V0 → 0 < γ → lam < 1 →
      0 < V0 - NoArbitrageIssue.pstar V0 γ lam ∧
      V0 - NoArbitrageIssue.pstar V0 γ lam
        = (1 - lam) * γ * NoArbitrageIssue.pstar V0 γ lam) := by
  have hpos : (0 : ℝ) < -dV := by linarith
  have hwedge : c.stake * (-dV) < c.benefit t :=
    (lt_div_iff₀ hpos).mp hs
  refine ⟨div_pos hb hpos, mul_pos (sub_pos.mpr hs) hV, by ring, ?_,
    fun _ => ?_, fun hbig => ⟨?_, ?_⟩,
    fun V0 γ lam hV0 hγ hl =>
      ComputeGovernance.grant_vote_transfers hV0 hγ hl⟩
  · show 0 < c.benefit t + c.stake * dV
    linarith
  · have hcancel : c.benefit t / (-dV) * dV = -c.benefit t := by
      have h1 : c.benefit t / (-dV) * (-dV) = c.benefit t :=
        div_mul_cancel₀ _ hpos.ne'
      have h2 : c.benefit t / (-dV) * dV
          = -(c.benefit t / (-dV) * (-dV)) := by ring
      rw [h2, h1]
    show ¬ 0 < c.benefit t + c.benefit t / (-dV) * dV
    rw [hcancel]
    simp
  · rw [lt_div_iff₀ hpos]
    linarith
  · unfold ControlRights.gain
    linarith

end ComputeControllerPrivateBenefits

#print axioms ComputeControllerPrivateBenefits.alignment_threshold
#print axioms ComputeControllerPrivateBenefits.extraction_equilibrium
#print axioms ComputeControllerPrivateBenefits.fee_incidence_dated
#print axioms ComputeControllerPrivateBenefits.controller_selection_dynamics
#print axioms ComputeControllerPrivateBenefits.perk_choice_regression
#print axioms ComputeControllerPrivateBenefits.replacement_deterrence
#print axioms ComputeControllerPrivateBenefits.controller_capture_despite_rules
#print axioms ComputeControllerPrivateBenefits.alignment_not_free
