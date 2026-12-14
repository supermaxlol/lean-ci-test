/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EscFinancedProject
import RecognisedReceipts
import ComputeFirmBudgetPath
import ComputeReplacementPolicy
import ComputeLifecycleFinance
import ComputeOwnershipDistribution
import AdversarialComputeEvidence
import HardwareObsolescenceShocks
import OWRVUpkeepBridge

/-!
# ESC replacement and distribution: reserve first, owners last (Stage B3)

Stage B1 derived dated receipts from recognised-and-settled activity and Stage B2 put
those receipts into the firm budget, deriving financeability from settled activity.
This stage closes the chain: settled receipts fill the replacement reserve before
owners are paid, replacement capex is the money value of Stage 1150's required
replacement, and distributions come only from free cash after the reserve obligation
and the buffer for later bills. Owners are residual claimants on settled activity, in
that order.

The reserve policy is a stated rule, not an optimisation. `topUp` is the design's
top-up shape — earmark the smaller of available free cash and the uncovered
obligation — and `ReserveFirst` is the exact-obligation form used in the headline:
each date the reserve is earmarked exactly the required replacement spend, draws pay
exactly capex, capex is exactly that spend, and no finance arrives after
construction. The policy is supplied; its consequences are derived.

* `topUp_bounds`: the top-up rule never earmarks more than free cash or more than
  the uncovered obligation, and earmarks all of the smaller side.
* `esc_net_operating`, `cumulative_net`: with no resale or finance-in, dated net
  cash is operating surplus from settled receipts less replacement capex less
  distributions, and cumulatively so over any horizon.
* `replacement_funded_from_receipts` (headline): under the reserve-first policy, if
  cumulative operating surplus from settled receipts covers cumulative replacement
  capex and distributions net of opening cash at every date, the project is solvent
  through the horizon, capacity is maintained at every date (investment meets Stage
  1150's requirement), and the reserve never goes negative — it returns to its
  opening level each date, earmarking and draw cancelling. The sinking fund is
  filled by settled receipts, not supplied rent.
* `sinking_fund_from_receipts`: the constant case is Stage 1141's sinking fund with
  rent identified as constant operating surplus from settled receipts: a cycle whose
  surplus covers its replacement needs no buffer.
* `distributions_only_free`: a distribution bounded by free cash after reserve,
  less the buffer for later net flows, splits by shares, pays each owner a
  non-negative amount, and leaves every later bill affordable (Stages 1144, 1140).
* `payout_before_reserve_unfunds` (NEGATIVE): distributing the whole operating
  surplus each date while replacement capex recurs drives cash down by at least the
  capex floor per date and breaks solvency in finite time (Stage 1149 dated form);
  in cycle form the buffer needed is the full replacement every cycle (Stage 1141
  `payout_unfunds`). Recognition does not rescue a payout policy that starves
  replacement.
* `obsolescence_not_covered_by_receipts_reserve` (NEGATIVE): after a Stage 1138
  shock that cuts net rent per unit below replacement upkeep, no start is
  sustainable (Stage 1139 `obsolete_unsustainable`) even with receivables exactly
  zero — perfect recognition and settlement — while the reserve still maintains
  quantity and owners bear the value loss by share. ESC integrity does not insure
  technology risk. Perfect evidence, dead project.
* `deterrence_condition_for_truth`: financeability from settlement joins to truth
  only through Stage 1143's audit condition. If `price ≤ a * F` a false job does
  not profit; if `a * F < price` false-job gains are unbounded, and a certified
  false job that settles contributes exactly `price` to receipts (Stage B1
  `false_job_funds`). The bridge proves settlement-financed, and
  settlement-financed plus deterred; it never proves work-financed outright.
* `esc_project_milestone` (capstone): the chain in one statement — dated book,
  budget lines, reserve-first policy and the cumulative receipts condition give
  solvency, maintained capacity, a non-negative reserve, distributions only from
  free cash by share, and financeability exactly when construction, outside option
  and buffer fit inside subscriptions. Composition of B1–B3 with Stages 1140 and
  1144; no new proof content beyond assembly.

**Supplied:** the dated book, non-receipt budget lines, the reserve policy shape,
ownership shares, audit parameters, prices, hardware price and outflow rates.
**Derived:** operating surplus from settled receipts, required replacement spend,
funded replacement, the distribution bound, and the milestone conjunction.

**Built on.** Stage B1 (`receipts`, `receivables`, `false_job_funds`), Stage B2
(`escBudget`, `esc_net`, `financeable_from_activity`), Stage 1149 (`Budget`, `net`,
`cash`, `reserve`, `freeCash`, `Solvent`, `solvent_iff_cumulative`,
`reserve_accounting`, `payout_unfunds_path`), Stage 1150 (`required`, `trichotomy`),
Stage 1141 (`sinking_fund`, `payout_unfunds`), Stage 1144 (`dividends_by_share`,
`losses_by_share`), Stage 1143 (`false_job_unprofitable`, `underaudit_profits`),
Stage 1138 (`reserve_not_insurance`), Stage 1139 (`obsolete_unsustainable`),
`FormationLedgerCore` (`bufferNeeded`, `CashSafe`, `buffer_nonnegative`).

**Status: PARTIAL.** The milestone theorem is closed under its stated hypotheses,
but prices, metering, admission, the reserve policy shape and shares are supplied,
the buyer is assumed to pay what settles, and settlement is not truth without the
audit condition. Do not read this as PROVED for a complete economy.

**Not claimed.** Governance choice of price, penalty or fee (Stage 1145), optimising
the reserve policy, unequal-patience dynamics, stochastic receipts, multi-buyer
books, or any number about a real economy.
-/

namespace EscReplacementAndDistribution

open scoped BigOperators
open Finset FormationLedgerCore ComputeFirmBudgetPath

variable {P : Type*} {b : RecognisedReceipts.DatedBook P} {lines : Budget}

/-- Operating surplus at date `t`: settled receipts less input, wage and maintenance
lines. This is what settled activity contributes before replacement and owners. -/
def operatingSurplus (b : RecognisedReceipts.DatedBook P) (lines : Budget)
    (t : ℕ) : ℝ :=
  RecognisedReceipts.receipts b t - lines.inputCost t - lines.wages t
    - lines.maintenance t

/-- Required replacement spend at date `t`: the money value, at hardware price `q`,
of Stage 1150's required replacement units. -/
def replacementSpend (q : ℝ) (Kc δw δr δo : ℕ → ℝ) (t : ℕ) : ℝ :=
  q * ComputeReplacementPolicy.required Kc δw δr δo t

/-- The reserve top-up rule: earmark the smaller of available free cash and the
uncovered obligation, neither below zero. -/
def topUp (freeCash obligation reserve : ℝ) : ℝ :=
  min (max freeCash 0) (max (obligation - reserve) 0)

/-- **The reserve-first policy**, exact-obligation form: each date the reserve is
earmarked exactly the required replacement spend, draws pay exactly capex, capex is
exactly that spend, and no finance arrives after construction. -/
def ReserveFirst (lines : Budget) (q : ℝ) (Kc δw δr δo : ℕ → ℝ) : Prop :=
  ∀ t, lines.reserveIn t = replacementSpend q Kc δw δr δo t ∧
    lines.reserveDraw t = lines.capex t ∧
    lines.capex t = replacementSpend q Kc δw δr δo t ∧
    lines.financeIn t = 0

/-- **The top-up rule earmarks the smaller side, and no more.** It is non-negative,
bounded by available free cash and by the uncovered obligation, and equals whichever
of those is smaller. -/
theorem topUp_bounds (freeCash obligation reserve : ℝ) :
    0 ≤ topUp freeCash obligation reserve ∧
      topUp freeCash obligation reserve ≤ max freeCash 0 ∧
      topUp freeCash obligation reserve ≤ max (obligation - reserve) 0 ∧
      (max freeCash 0 ≤ max (obligation - reserve) 0 →
        topUp freeCash obligation reserve = max freeCash 0) ∧
      (max (obligation - reserve) 0 ≤ max freeCash 0 →
        topUp freeCash obligation reserve = max (obligation - reserve) 0) := by
  unfold topUp
  refine ⟨le_min (le_max_right _ _) (le_max_right _ _), min_le_left _ _,
    min_le_right _ _, fun h => min_eq_left h, fun h => min_eq_right h⟩

/-- With no resale or finance-in, dated net cash is operating surplus from settled
receipts less replacement capex less distributions. -/
theorem esc_net_operating (t : ℕ)
    (hresale : lines.resaleProceeds t = 0) (hfin : lines.financeIn t = 0) :
    (EscFinancedProject.escBudget b lines).net t
      = operatingSurplus b lines t - lines.capex t - lines.distributions t := by
  have h := EscFinancedProject.esc_net (b := b) (lines := lines) t
  unfold operatingSurplus
  rw [hresale, hfin] at h
  linarith [h]

/-- Cumulatively, net cash over a horizon is cumulative operating surplus less
cumulative capex less cumulative distributions. -/
theorem cumulative_net (T : ℕ)
    (hresale : ∀ t, lines.resaleProceeds t = 0)
    (hfin : ∀ t, lines.financeIn t = 0) :
    (∑ s ∈ Finset.range T, (EscFinancedProject.escBudget b lines).net s)
      = (∑ s ∈ Finset.range T, operatingSurplus b lines s)
        - (∑ s ∈ Finset.range T, lines.capex s)
        - (∑ s ∈ Finset.range T, lines.distributions s) := by
  have hcong : (∑ s ∈ Finset.range T, (EscFinancedProject.escBudget b lines).net s)
      = ∑ s ∈ Finset.range T,
          (operatingSurplus b lines s - lines.capex s - lines.distributions s) :=
    Finset.sum_congr rfl fun s _ => esc_net_operating s (hresale s) (hfin s)
  rw [hcong, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

/-- **Headline: replacement is funded from settled receipts.** Under the
reserve-first policy, with investment meeting Stage 1150's requirement each date and
cumulative operating surplus from settled receipts covering cumulative replacement
capex and distributions net of opening cash at every date, the project is solvent
through the horizon, capacity is maintained at every date, and the reserve returns
to its non-negative opening level at every date. No finance arrives after
construction: settled activity pays for replacement and for owners, in that order. -/
theorem replacement_funded_from_receipts {Kc I δw δr δo : ℕ → ℝ} {q : ℝ} (T : ℕ)
    (hKc : ∀ t, Kc (t + 1) = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (hI : ∀ t, I t = ComputeReplacementPolicy.required Kc δw δr δo t)
    (hpolicy : ReserveFirst lines q Kc δw δr δo)
    (hresale : ∀ t, lines.resaleProceeds t = 0)
    (hreserve0 : 0 ≤ lines.reserve0)
    (hcum : ∀ t ≤ T,
      (∑ s ∈ Finset.range t, lines.capex s)
          + (∑ s ∈ Finset.range t, lines.distributions s)
        ≤ lines.cash0 + ∑ s ∈ Finset.range t, operatingSurplus b lines s) :
    (EscFinancedProject.escBudget b lines).Solvent T ∧
      (∀ t, Kc (t + 1) = Kc t) ∧
      ∀ t ≤ T, 0 ≤ (EscFinancedProject.escBudget b lines).reserve t ∧
        (EscFinancedProject.escBudget b lines).reserve t = lines.reserve0 := by
  have hfin : ∀ t, lines.financeIn t = 0 := fun t => (hpolicy t).2.2.2
  refine ⟨?_, fun t =>
    (ComputeReplacementPolicy.trichotomy hKc t).1.mpr (hI t), ?_⟩
  · rw [ComputeFirmBudgetPath.solvent_iff_cumulative]
    intro t ht
    have hnet := cumulative_net (b := b) (lines := lines) t hresale hfin
    have hc := hcum t ht
    show 0 ≤ lines.cash0
      + ∑ s ∈ Finset.range t, (EscFinancedProject.escBudget b lines).net s
    linarith [hnet, hc]
  · intro t _ht
    have hacct := ComputeFirmBudgetPath.reserve_accounting
      (b := EscFinancedProject.escBudget b lines) t
    have hin : (∑ s ∈ Finset.range t,
          (EscFinancedProject.escBudget b lines).reserveIn s)
        = ∑ s ∈ Finset.range t, lines.capex s :=
      Finset.sum_congr rfl fun s _ => by
        show lines.reserveIn s = lines.capex s
        rw [(hpolicy s).1, (hpolicy s).2.2.1]
    have hdraw : (∑ s ∈ Finset.range t,
          (EscFinancedProject.escBudget b lines).reserveDraw s)
        = ∑ s ∈ Finset.range t, lines.capex s :=
      Finset.sum_congr rfl fun s _ => (hpolicy s).2.1
    rw [hin, hdraw] at hacct
    have hr0 : (EscFinancedProject.escBudget b lines).reserve0
        = lines.reserve0 := rfl
    have hreserve : (EscFinancedProject.escBudget b lines).reserve t
        = lines.reserve0 := by linarith [hacct, hr0]
    exact ⟨by rw [hreserve]; exact hreserve0, hreserve⟩

/-- **The constant case is Stage 1141's sinking fund**, with rent identified as
constant operating surplus from settled receipts: when one cycle's surplus covers
its replacement, the whole life needs no buffer and financeability is exactly
construction plus outside option inside subscriptions. -/
theorem sinking_fund_from_receipts {r Q : ℝ} (hr : 0 ≤ r) (k n : ℕ)
    (hQ : Q ≤ (k + 1) * r) (S K R : ℝ)
    (_hsurplus : ∀ t, operatingSurplus b lines t = r) :
    bufferNeeded (ComputeLifecycleFinance.life k r Q n) = 0 ∧
      (CashSafe (S - (K + R)) (ComputeLifecycleFinance.life k r Q n)
        ↔ K + R ≤ S) :=
  ComputeLifecycleFinance.sinking_fund hr k n hQ S K R

/-- **Distributions only from free cash.** A distribution bounded by free cash after
the reserve, less the buffer for later net flows, is at most free cash, splits by
shares summing to the total, pays each owner a non-negative amount, and leaves
every later bill affordable. Owners are paid after replacement, out of what is
genuinely free. -/
theorem distributions_only_free {H : Type*} [Fintype H] (α : H → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) (t : ℕ) (xs : List ℝ)
    (hd0 : 0 ≤ lines.distributions t)
    (hd : lines.distributions t
      ≤ (EscFinancedProject.escBudget b lines).freeCash t - bufferNeeded xs) :
    lines.distributions t
        ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧
      CashSafe ((EscFinancedProject.escBudget b lines).freeCash t
        - lines.distributions t) xs ∧
      (∑ i, α i * lines.distributions t) = lines.distributions t ∧
      ∀ i, 0 ≤ α i * lines.distributions t := by
  obtain ⟨hsafe, hsplit, hnonneg⟩ :=
    ComputeOwnershipDistribution.dividends_by_share
      (b := (EscFinancedProject.escBudget b lines).freeCash t)
      (d := lines.distributions t) α hα hsum xs hd0 hd
  exact ⟨by linarith [hd, buffer_nonnegative xs], hsafe, hsplit, hnonneg⟩

/-- **NEGATIVE: paying owners before the reserve unfunds replacement.** Distributing
the whole operating surplus each date while replacement capex of at least `c > 0`
recurs, with no resale or finance-in, drives cash down by at least `c` per date and
breaks solvency in finite time; in cycle form, paying all rent out leaves a buffer
need of the full replacement every cycle. Settled receipts do not rescue a payout
policy that starves replacement. -/
theorem payout_before_reserve_unfunds {c Q : ℝ} (hc : 0 < c) (hQ : 0 ≤ Q)
    (k n : ℕ)
    (hdist : ∀ t, lines.distributions t = operatingSurplus b lines t)
    (hcapex : ∀ t, c ≤ lines.capex t)
    (hfin : ∀ t, lines.financeIn t = 0)
    (hresale : ∀ t, lines.resaleProceeds t = 0) :
    (∀ T : ℕ, (EscFinancedProject.escBudget b lines).cash T
        ≤ lines.cash0 - T * c) ∧
      (∃ T : ℕ, ¬ (EscFinancedProject.escBudget b lines).Solvent T) ∧
      bufferNeeded (ComputeLifecycleFinance.life k 0 Q n) = n * Q := by
  obtain ⟨hbound, hfail⟩ := ComputeFirmBudgetPath.payout_unfunds_path
    (b := EscFinancedProject.escBudget b lines) hc
    (fun t => by
      show lines.distributions t
        = RecognisedReceipts.receipts b t - lines.inputCost t - lines.wages t
          - lines.maintenance t
      rw [hdist t]
      rfl)
    hcapex hfin hresale
  exact ⟨hbound, hfail, ComputeLifecycleFinance.payout_unfunds k hQ n⟩

/-- **NEGATIVE: the receipts-funded reserve does not cover obsolescence.** After a
shock that cuts net rent per unit below replacement upkeep, no start is sustainable
even with receivables exactly zero at every date — perfect recognition and
settlement — while the reserve still maintains quantity and owners bear the value
loss by share. ESC integrity does not insure technology risk. -/
theorem obsolescence_not_covered_by_receipts_reserve {H : Type*} [Fintype H]
    (α : H → ℝ) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1)
    {q u δh ρ B r X c' : ℝ} (hq : 0 < q) (hδ : 0 ≤ δh) (hB : 0 < B)
    (hX : 0 ≤ X) (hr0 : 0 ≤ r) (hr : 0 < δh + ρ)
    (hc' : c' ≤ u + q * (δh + ρ)) (hshock : c' - u < q * δh) (t : ℕ)
    (_hperfect : ∀ s, RecognisedReceipts.receivables b s = 0) :
    OWRV.RecursiveViability.Kern
        (OWRVUpkeepBridge.projectSys q (δh * B) r X ((c' - u) * B)) = ∅ ∧
      CapacityReplacement.K δh (δh * B) B t = B ∧
      (∑ i, α i * (q - HardwareObsolescenceShocks.V u δh ρ c'))
        = q - HardwareObsolescenceShocks.V u δh ρ c' ∧
      ∀ i, 0 ≤ α i * (q - HardwareObsolescenceShocks.V u δh ρ c') := by
  obtain ⟨hloss, hnonneg⟩ :=
    ComputeOwnershipDistribution.losses_by_share
      (q := q) (u := u) (δh := δh) (ρ := ρ) (c' := c') α hα hsum hr hc'
  exact ⟨OWRVUpkeepBridge.obsolete_unsustainable hq hδ hB hX hr0 hshock,
    (HardwareObsolescenceShocks.reserve_not_insurance
      (q := q) (u := u) (δh := δh) (ρ := ρ) hr B c' t).1,
    hloss, hnonneg⟩

/-- **Deterrence is the only bridge from settlement-financed to not
fraud-inflated.** If the expected fine covers the price, a false job does not
profit; if it does not, false-job gains are unbounded, and a certified false job
that settles contributes exactly `price` to receipts identically to a real one.
Financeability from receipts plus the audit condition is settlement-financed and
deterred; the bridge never proves work-financed outright. -/
theorem deterrence_condition_for_truth {price a F : ℝ}
    {A : Type*} {auth : Finset A} {k w t : ℕ} {r : A → Bool}
    (e : EscPrimitives.Event ComputeEventStateContracts.JobKind)
    (hdone : e.kind = .done)
    (hk : k ≤ EvidenceAdmission.authYes auth r)
    (h1 : e.time ≤ t) (h2 : t ≤ e.time + w)
    (hhist0 : b.hist 0 = [e]) (hhist1 : b.hist 1 = [e])
    (hpaid0 : (b.state 0).paid = ∅) (hpaid1 : (b.state 1).paid = {e.id})
    (hout : RecognisedReceipts.settledOutage b 1
      = RecognisedReceipts.settledOutage b 0) :
    (price ≤ a * F → price - a * F ≤ 0) ∧
      (a * F < price → ∀ bound : ℝ, ∃ m : ℕ, bound < m * (price - a * F)) ∧
      EvidenceAdmission.Admits auth k w r t e ∧
      RecognisedReceipts.receipts b 0 = b.price :=
  ⟨fun h => AdversarialComputeEvidence.false_job_unprofitable h,
    fun h bound => (AdversarialComputeEvidence.underaudit_profits h bound).2,
    RecognisedReceipts.false_job_funds b e hdone hk h1 h2 hhist0 hhist1
      hpaid0 hpaid1 hout⟩

/-- **Capstone: the ESC-financed compute project.** Dated book, budget lines,
reserve-first policy, investment meeting the requirement, and the cumulative
receipts condition together give: solvency through the horizon, capacity maintained
at every date, a non-negative reserve returning to its opening level, distributions
at the stated date only from free cash split by share with later bills affordable,
and financeability exactly when construction, outside option and the buffer for
settled activity fit inside subscriptions — which, solvency being proved, they do.
Completed work, recognised claim, settled receipt, project cash, investment and
replacement are one chain, under the hypotheses named. -/
theorem esc_project_milestone {Kc I δw δr δo : ℕ → ℝ} {q S K R : ℝ} (T : ℕ)
    {H : Type*} [Fintype H] (α : H → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (t : ℕ) (xs : List ℝ)
    (hKc : ∀ t, Kc (t + 1) = (1 - (δw t + δr t + δo t)) * Kc t + I t)
    (hI : ∀ t, I t = ComputeReplacementPolicy.required Kc δw δr δo t)
    (hpolicy : ReserveFirst lines q Kc δw δr δo)
    (hresale : ∀ t, lines.resaleProceeds t = 0)
    (hreserve0 : 0 ≤ lines.reserve0)
    (hcash : lines.cash0 = S - (K + R))
    (hcum : ∀ t ≤ T,
      (∑ s ∈ Finset.range t, lines.capex s)
          + (∑ s ∈ Finset.range t, lines.distributions s)
        ≤ lines.cash0 + ∑ s ∈ Finset.range t, operatingSurplus b lines s)
    (hd0 : 0 ≤ lines.distributions t)
    (hd : lines.distributions t
      ≤ (EscFinancedProject.escBudget b lines).freeCash t - bufferNeeded xs) :
    (EscFinancedProject.escBudget b lines).Solvent T ∧
      (∀ t, Kc (t + 1) = Kc t) ∧
      (∀ t ≤ T, 0 ≤ (EscFinancedProject.escBudget b lines).reserve t ∧
        (EscFinancedProject.escBudget b lines).reserve t = lines.reserve0) ∧
      (lines.distributions t
          ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧
        CashSafe ((EscFinancedProject.escBudget b lines).freeCash t
          - lines.distributions t) xs ∧
        (∑ i, α i * lines.distributions t) = lines.distributions t ∧
        ∀ i, 0 ≤ α i * lines.distributions t) ∧
      ((EscFinancedProject.escBudget b lines).Solvent T
        ↔ K + R + bufferNeeded
            ((List.range T).map (EscFinancedProject.escBudget b lines).net)
          ≤ S) ∧
      K + R + bufferNeeded
          ((List.range T).map (EscFinancedProject.escBudget b lines).net)
        ≤ S := by
  obtain ⟨hsolv, hcap, hreserve⟩ := replacement_funded_from_receipts T hKc hI
    hpolicy hresale hreserve0 hcum
  have hfin : ∀ t, lines.financeIn t = 0 := fun t => (hpolicy t).2.2.2
  have hfinanceable := EscFinancedProject.financeable_from_activity
    (b := b) (lines := lines) S K R T hcash hfin
  exact ⟨hsolv, hcap, hreserve,
    distributions_only_free α hα hsum t xs hd0 hd,
    hfinanceable, hfinanceable.mp hsolv⟩

end EscReplacementAndDistribution

#print axioms EscReplacementAndDistribution.topUp_bounds
#print axioms EscReplacementAndDistribution.esc_net_operating
#print axioms EscReplacementAndDistribution.cumulative_net
#print axioms EscReplacementAndDistribution.replacement_funded_from_receipts
#print axioms EscReplacementAndDistribution.sinking_fund_from_receipts
#print axioms EscReplacementAndDistribution.distributions_only_free
#print axioms EscReplacementAndDistribution.payout_before_reserve_unfunds
#print axioms EscReplacementAndDistribution.obsolescence_not_covered_by_receipts_reserve
#print axioms EscReplacementAndDistribution.deterrence_condition_for_truth
#print axioms EscReplacementAndDistribution.esc_project_milestone
