/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EvidenceMechanism
import GeneralEvidence
import EvidenceEconomy
import ClaimsIncentive
import RecognisedReceipts
import EscFinancedProject
import ComputeProjectFinanceability
import EscReplacementAndDistribution
import ComputeFirmBudgetPath

/-!
# Endogenous compute evidence quality (Stage 1218)

Stage B1 derived dated receipts from recognised-and-settled activity, but the metering
that decides recognition was supplied: how good the evidence is, and what it costs, sat
outside the economy. This stage makes evidence quality a choice. The operator/project
chooses test quality `σq` (renamed at the boundary: not CRRA curvature `σ`) at a supplied
cost schedule, moving the false-accept rate `al a σq = a (1 - σq)` and the false-reject
rate `be b σq = b σq` of Stage 821. Expected accepted claims, false-accept exposure, the
penalty needed for deterrence, the funding buffer and financeability all become
functions of `σq`, and the optimal quality balances evidence cost against buffer and
false-job losses. This closes B1's supplied-metering gap in restricted form: one test,
supplied cost schedule and error technology.

Receipts here are B1's single-book `RecognisedReceipts.receipts`; Stage 1217's
multi-contract ledger is not yet landed, so the join is stated against B1 and B2, not
against the ledger. Recognised ≠ settled ≠ cash throughout: quality moves what is
recognised and when cash arrives, never what settlement means. Recognition is not truth:
every strengthening below states the false-recognition channel that remains open.

**Supplied:** base error scales `a`, `b`, the evidence cost schedule, the claim benefit
`B`, penalty `k`, true claim mass `m`, price per accepted job, and the assignment of
evidence cost to a budget leg. **Derived:** receipt and buffer dependence on quality,
existence and the Stage 821 closed form of optimal quality, the quality–penalty
exchange rate, financeability dependence, and cost incidence on each leg.

* `quality_moves_receipts`: expected accepted claims fall in `σq` through the
  false-reject channel (`Eacc b σq m = m - b σq m`, Stage 821 `accepted_claims`) while
  false-accept exposure `price * al a σq` falls through `al` (`rates`); accuracy is
  monotone in each error rate separately (`accuracy_mono_alpha/beta`, Stage 1050) and
  perfect only at zero rates (`perfect_test`). The two channels have opposite signs on
  receipts — quality is not "more revenue".
* `optimal_quality_exists`: for the linear error family the Stage 824 feasible set
  (tests that stop false claims) has a floor-numerator maximiser (`best_exists`), net
  evidence value attains its maximum on `[0, 1]` under a continuous cost schedule, and
  Stage 821's closed form is a corner: `sstar` is full quality `1` when the
  false-accept term dominates, else the IC floor `s0 a B k` (`best_test`,
  `evidence_equilibrium`). No interior optimum is claimed in general; interiority
  would need stated curvature of `cost`.
* `quality_deterrence_joint`: at quality at or above `s0 a B k` false-job gain is
  nonpositive given penalty `k` (`ic_of_strict`); below the floor gain is strictly
  positive, and the least deterring penalty `al a σq * B / (1 - al a σq)`
  (`least_penalty_eq`) rises as quality falls: quality and penalty are substitutes
  with an exact exchange rate. Undeterred, dishonest excess claims are positive
  (`dishonest_excess`, Stage 805 form).
* `quality_buffer_tradeoff`: a pointwise smaller dated net path needs a weakly larger
  buffer (`bufferNeeded_antitone`), delaying a receipt by one date weakly raises the
  buffer (`recognition_lag_costs_buffer`), and financeability (Stage 1140
  `financeable_iff`, B2 `financeable_from_activity`) is therefore quality-dependent:
  exhibited parameters are financeable with receipts on time and not with the same
  receipts delayed, and conversely financeable with no evidence-cost line booked and
  not once the cost is booked. The financeability-relevant quality is the optimum of
  `optimal_quality_exists`, not maximal quality. A first-date loss raises required
  subscriptions by exactly the loss (`start_loss_needs_buffer`).
* `evidence_cost_incidence`: booking `cost σq` on the input-cost line of the Stage
  1149 budget reduces operating surplus (B3 `operatingSurplus`) and dated net cash
  one-for-one; raising the receipts line by the same amount restores net cash exactly
  (buyer pays, operator whole); booking the cost against the first date weakly raises
  the required buffer (subscribers pay). Three signed identities, never netted: who
  pays is a supplied assignment, its incidence is derived.
* `degenerate_regressions`: zero error scales recover perfect recognition
  (`al 0 σq = be 0 σq = 0`, `Eacc 0 σq m = m`, accuracy `1`, B1 `all_settled`); zero
  cost at the Stage 821 optimum recovers `evidence_equilibrium` deterrence with net
  value equal to expected accepted claims; constant cost recovers the corner — net
  value is antitone in quality, so the cheapest deterring quality wins.
* `quality_not_truth` (NEGATIVE): at every `σq < 1` with `a > 0` the false-accept
  rate is strictly positive and a certified false job still funds exactly like a real
  one when admitted and paid (B1 `false_job_funds`; Stage 428 `certified_not_true`).
  Optimal evidence prices error; it does not eliminate it.
* `perfect_evidence_not_free` (NEGATIVE): zero false accepts require the corner
  `σq = 1`, zero false rejects require `σq = 0`, and both together are impossible at
  positive base rates; at `σq = 1` false rejects are maximal (`be b 1 = b`) and net
  evidence value is strictly below its value at any lower quality whose cost is no
  higher. "Just verify everything" is a budget claim, and it fails.

**Built on.** Stage 821 (`al`, `be`, `s0`, `Eacc`, `fl`, `sstar`, `rates`,
`ic_of_strict`, `least_penalty_eq`, `accepted_claims`, `best_test`,
`evidence_equilibrium`), Stage 824 (`feas`, `flg`, `best_exists`), Stage 1050
(`accuracy`, `accuracy_mono_alpha`, `accuracy_mono_beta`, `perfect_test`), Stage 805
(`gain`, `dishonest_excess`), Stage B1 (`receipts`, `false_job_funds`, `all_settled`),
Stage B2 (`financeable_from_activity`, `bufferNeeded_antitone`,
`recognition_lag_costs_buffer`), Stage 1140 (`financeable_iff`,
`start_loss_needs_buffer`), Stage B3 (`operatingSurplus`), Stage 1149 (`Budget`,
`Budget.net`), Stage 428 (`certified_not_true`).

**Status: PARTIAL.** One test with supplied cost schedule and linear error technology;
multi-test design and strategic metering are named open (Stage 1221 covers attester
correlation, not meter design). The buffer/financeability exhibits are exact
parameter instances of the general antitone and lag results, not a solved joint
optimisation over quality, penalty and subscriptions. Cost incidence is derived given
the assignment; who should pay is a governance question (Wave 9).

**Not claimed.** Any number about a real economy; that optimal quality is interior;
that recognition at the optimum is truth.
-/

namespace EndogenousComputeEvidenceQuality

/-- The evidence choice problem: base false-accept and false-reject scales (Stage 821),
a supplied evidence cost schedule in quality `σq`, the value per accepted job (the
false-accept gain leg), and the true claim mass (the false-reject loss leg). -/
structure EvidenceChoice where
  a : ℝ
  b : ℝ
  cost : ℝ → ℝ
  price : ℝ
  m : ℝ

/-- Expected accepted true claims net of evidence cost. False-accept exposure is priced
separately through the gain/penalty leg (`quality_deterrence_joint`), never netted
into this value. -/
def netEvidenceValue (e : EvidenceChoice) (σq : ℝ) : ℝ :=
  EvidenceMechanism.Eacc e.b σq e.m - e.cost σq

/-- **Quality moves receipts in opposite directions.** Stricter evidence rejects more
true claims (expected accepted claims fall, exactly `m - b σq m`) and admits fewer
false ones (false-accept exposure falls). Accuracy improves in each error rate
separately and is perfect only at zero rates. -/
theorem quality_moves_receipts (e : EvidenceChoice) {σq σq' p : ℝ}
    (ha : 0 < e.a) (ha1 : e.a ≤ 1) (hb : 0 < e.b) (hb1 : e.b ≤ 1)
    (hm : 0 ≤ e.m) (hprice : 0 ≤ e.price)
    (h0 : 0 ≤ σq) (h1 : σq' ≤ 1) (hσ : σq ≤ σq')
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    EvidenceMechanism.Eacc e.b σq' e.m ≤ EvidenceMechanism.Eacc e.b σq e.m ∧
    EvidenceMechanism.Eacc e.b σq e.m = e.m - e.b * σq * e.m ∧
    EvidenceMechanism.al e.a σq' ≤ EvidenceMechanism.al e.a σq ∧
    EvidenceMechanism.be e.b σq ≤ EvidenceMechanism.be e.b σq' ∧
    e.price * EvidenceMechanism.al e.a σq' ≤ e.price * EvidenceMechanism.al e.a σq ∧
    EvidenceEconomy.accuracy p (EvidenceMechanism.al e.a σq)
        (EvidenceMechanism.be e.b σq)
      ≤ EvidenceEconomy.accuracy p (EvidenceMechanism.al e.a σq')
        (EvidenceMechanism.be e.b σq) ∧
    EvidenceEconomy.accuracy p (EvidenceMechanism.al e.a σq')
        (EvidenceMechanism.be e.b σq')
      ≤ EvidenceEconomy.accuracy p (EvidenceMechanism.al e.a σq')
        (EvidenceMechanism.be e.b σq) ∧
    EvidenceEconomy.accuracy p 0 0 = 1 := by
  have hr := EvidenceMechanism.rates (a := e.a) (b := e.b) (σ := σq) (σ' := σq')
    ha ha1 hb hb1 h0 (hσ.trans h1) hσ
  have hac := EvidenceMechanism.accepted_claims (b := e.b) (σ := σq) (σ' := σq')
    (m := e.m) hb.le hm hσ
  refine ⟨hac.1, hac.2, hr.1, hr.2.1,
    mul_le_mul_of_nonneg_left hr.1 hprice,
    EvidenceEconomy.accuracy_mono_alpha (p := p)
      (α := EvidenceMechanism.al e.a σq) (α' := EvidenceMechanism.al e.a σq')
      (β := EvidenceMechanism.be e.b σq) hp1 hr.1,
    EvidenceEconomy.accuracy_mono_beta (p := p)
      (α := EvidenceMechanism.al e.a σq') (β := EvidenceMechanism.be e.b σq')
      (β' := EvidenceMechanism.be e.b σq) hp0 hr.2.1,
    EvidenceEconomy.perfect_test p⟩

/-- **An optimal quality exists, and Stage 821's is a corner.** The feasible tests
(those stopping false claims) have a floor-numerator maximiser (Stage 824
`best_exists` at the linear family); net evidence value attains its maximum on
`[0, 1]` under a continuous cost schedule; and the Stage 821 optimum `sstar` is
either full quality or the IC floor, deterring false jobs and maximising the floor
numerator over deterring qualities. -/
theorem optimal_quality_exists (e : EvidenceChoice) {π d w B k : ℝ}
    (ha : 0 < e.a) (hB : 0 ≤ B) (hk : 0 < k) (hcost : Continuous e.cost) :
    (∃ σs ∈ GeneralEvidence.feas (fun σ => EvidenceMechanism.al e.a σ) B k,
      ∀ σ ∈ GeneralEvidence.feas (fun σ => EvidenceMechanism.al e.a σ) B k,
        GeneralEvidence.flg π d w (fun σ => EvidenceMechanism.al e.a σ)
            (fun σ => EvidenceMechanism.be e.b σ) σ
          ≤ GeneralEvidence.flg π d w (fun σ => EvidenceMechanism.al e.a σ)
            (fun σ => EvidenceMechanism.be e.b σ) σs) ∧
    (∃ σs ∈ Set.Icc (0 : ℝ) 1,
      ∀ σ ∈ Set.Icc (0 : ℝ) 1, netEvidenceValue e σ ≤ netEvidenceValue e σs) ∧
    (EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k) = 1 ∨
      EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k)
        = EvidenceMechanism.s0 e.a B k) ∧
    EvidenceMechanism.s0 e.a B k
      ≤ EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k) ∧
    EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k) ≤ 1 ∧
    ClaimsIncentive.gain
        (1 - EvidenceMechanism.al e.a
          (EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k))) B k
      ≤ 0 ∧
    (∀ σ, EvidenceMechanism.s0 e.a B k ≤ σ → σ ≤ 1 →
      EvidenceMechanism.fl π d w e.a e.b σ
        ≤ EvidenceMechanism.fl π d w e.a e.b
          (EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k))) ∧
    EvidenceMechanism.Eacc e.b
        (EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k)) e.m
      = (1 - e.b * EvidenceMechanism.sstar π d w e.a e.b
          (EvidenceMechanism.s0 e.a B k)) * e.m := by
  have hal_cont : Continuous (fun σ => EvidenceMechanism.al e.a σ) := by
    have hfun : (fun σ => EvidenceMechanism.al e.a σ) = fun σ => e.a * (1 - σ) := rfl
    rw [hfun]
    fun_prop
  have hbe_cont : Continuous (fun σ => EvidenceMechanism.be e.b σ) := by
    have hfun : (fun σ => EvidenceMechanism.be e.b σ) = fun σ => e.b * σ := rfl
    rw [hfun]
    fun_prop
  have h1 : EvidenceMechanism.al e.a 1 * (B + k) ≤ k := by
    have hz : EvidenceMechanism.al e.a 1 = 0 := by
      simp [EvidenceMechanism.al]
    rw [hz]
    simpa using hk.le
  have hbest := GeneralEvidence.best_exists (al := fun σ => EvidenceMechanism.al e.a σ)
    (be := fun σ => EvidenceMechanism.be e.b σ) hal_cont hbe_cont
    (π := π) (d := d) (w := w) (B := B) (k := k) h1
  have hnet_cont : Continuous (netEvidenceValue e) := by
    have hfun : netEvidenceValue e = fun σ => (1 - e.b * σ) * e.m - e.cost σ := rfl
    rw [hfun]
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      continuous_const).sub hcost
  obtain ⟨σs, hσs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num⟩ : (Set.Icc (0 : ℝ) 1).Nonempty) hnet_cont.continuousOn
  have heq := EvidenceMechanism.evidence_equilibrium (π := π) (d := d) (w := w)
    (a := e.a) (b := e.b) (B := B) (k := k) (m := e.m) ha hB hk
  dsimp only at heq
  have hcorner : EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k) = 1
      ∨ EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k)
        = EvidenceMechanism.s0 e.a B k := by
    unfold EvidenceMechanism.sstar
    split_ifs with hs
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact ⟨hbest, ⟨σs, hσs, fun σ hσ => hmax hσ⟩, hcorner,
    heq.1, heq.2.1, heq.2.2.1, heq.2.2.2.1, heq.2.2.2.2⟩

/-- **Quality and penalty are substitutes with an exact exchange rate.** At or above
the IC floor `s0 a B k` false-job gain is nonpositive; below it gain is strictly
positive; the least deterring penalty rises as quality falls. Undeterred, the excess
of dishonest claims over honest ones is strictly positive. -/
theorem quality_deterrence_joint (e : EvidenceChoice) {B k σq σq' : ℝ}
    (ha : 0 < e.a) (hB : 0 ≤ B) (hk : 0 < k)
    (h0' : 0 ≤ σq') (hσ' : σq' < σq) (hσq1 : σq ≤ 1)
    (hσ : EvidenceMechanism.s0 e.a B k ≤ σq)
    (hα : EvidenceMechanism.al e.a σq' < 1) :
    ClaimsIncentive.gain (1 - EvidenceMechanism.al e.a σq) B k ≤ 0 ∧
    (ClaimsIncentive.gain (1 - EvidenceMechanism.al e.a σq') B k ≤ 0 ↔
      EvidenceMechanism.al e.a σq' * B / (1 - EvidenceMechanism.al e.a σq') ≤ k) ∧
    EvidenceMechanism.al e.a σq * B / (1 - EvidenceMechanism.al e.a σq)
      ≤ EvidenceMechanism.al e.a σq' * B / (1 - EvidenceMechanism.al e.a σq') ∧
    (σq' < EvidenceMechanism.s0 e.a B k →
      0 < ClaimsIncentive.gain (1 - EvidenceMechanism.al e.a σq') B k) ∧
    (∀ N l : ℝ, l < 1 → 0 < N → 0 < B →
      l * N * B < l * N * B + (1 - l) * N * EvidenceMechanism.al e.a σq' * B) := by
  have hal_le : EvidenceMechanism.al e.a σq ≤ EvidenceMechanism.al e.a σq' := by
    unfold EvidenceMechanism.al
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hσ'.le 1) ha.le]
  have hal_pos : 0 < EvidenceMechanism.al e.a σq' := by
    unfold EvidenceMechanism.al
    exact mul_pos ha (by linarith)
  refine ⟨EvidenceMechanism.ic_of_strict (a := e.a) (B := B) (k := k) (σ := σq)
      ha hB hk hσ,
    EvidenceMechanism.least_penalty_eq (a := e.a) (B := B) (σ := σq') (k := k) hα,
    ?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < 1 - EvidenceMechanism.al e.a σq)
      (by linarith : (0 : ℝ) < 1 - EvidenceMechanism.al e.a σq')]
    nlinarith [mul_le_mul_of_nonneg_right hal_le hB]
  · intro hbelow
    have hX : σq' < 1 - k / (e.a * (B + k)) := by
      unfold EvidenceMechanism.s0 at hbelow
      rcases lt_max_iff.mp hbelow with h | h
      · linarith
      · exact h
    have hpos : (0 : ℝ) < e.a * (B + k) := mul_pos ha (by linarith)
    have hklt : k < (1 - σq') * (e.a * (B + k)) := by
      have h := (div_lt_iff₀ hpos).mp (by linarith : k / (e.a * (B + k)) < 1 - σq')
      linarith [h]
    unfold ClaimsIncentive.gain EvidenceMechanism.al
    nlinarith [hklt]
  · intro N l hl hN hB'
    have h := ClaimsIncentive.dishonest_excess (l := l) (N := N)
      (v := 1 - EvidenceMechanism.al e.a σq') (b := B) hl hN (by linarith) hB'
    rwa [sub_sub_cancel] at h

/-- **Quality reaches the buffer, and financeability with it.** Smaller or later net
receipts need a weakly larger buffer; B2 financeability is the buffer criterion on
the settled-receipts net path; exhibited parameters are financeable with receipts on
time and not delayed, and financeable with no evidence-cost line and not with it
booked. A first-date loss raises required subscriptions by exactly the loss. -/
theorem quality_buffer_tradeoff :
    (∀ xs ys : List ℝ, List.Forall₂ (· ≤ ·) xs ys →
      FormationLedgerCore.bufferNeeded ys ≤ FormationLedgerCore.bufferNeeded xs) ∧
    (∀ {x y d : ℝ}, 0 ≤ d → ∀ xs : List ℝ,
      FormationLedgerCore.bufferNeeded (x :: y :: xs)
        ≤ FormationLedgerCore.bufferNeeded ((x - d) :: (y + d) :: xs)) ∧
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P)
        (lines : ComputeFirmBudgetPath.Budget) (S K R : ℝ) (T : ℕ),
      lines.cash0 = S - (K + R) → (∀ t, lines.financeIn t = 0) →
      ((EscFinancedProject.escBudget b lines).Solvent T
        ↔ K + R + FormationLedgerCore.bufferNeeded
            ((List.range T).map (EscFinancedProject.escBudget b lines).net) ≤ S)) ∧
    (∀ {L : ℝ}, 0 ≤ L → ∀ xs : List ℝ, (∀ x ∈ xs, 0 ≤ x) → ∀ S K R : ℝ,
      FormationLedgerCore.CashSafe (S - (K + R)) (-L :: xs) ↔ K + R + L ≤ S) ∧
    (FormationLedgerCore.CashSafe (1 - (0 + 0)) [0, 0]
      ∧ ¬ FormationLedgerCore.CashSafe (1 - (0 + 0)) [-2, 2]
      ∧ FormationLedgerCore.bufferNeeded [0, 0]
        < FormationLedgerCore.bufferNeeded [-2, 2]) ∧
    (FormationLedgerCore.CashSafe (1 - (0 + 0)) [0]
      ∧ ¬ FormationLedgerCore.CashSafe (1 - (0 + 0)) [-2]) := by
  refine ⟨fun xs ys h => EscFinancedProject.bufferNeeded_antitone h,
    fun hd xs => EscFinancedProject.recognition_lag_costs_buffer hd xs,
    fun b lines S K R T hcash hfin =>
      EscFinancedProject.financeable_from_activity (b := b) (lines := lines)
        S K R T hcash hfin,
    fun hL xs hxs S K R =>
      ComputeProjectFinanceability.start_loss_needs_buffer hL xs hxs S K R,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (ComputeProjectFinanceability.financeable_iff 1 0 0 [0, 0]).mpr
      (by norm_num [FormationLedgerCore.bufferNeeded])
  · intro h
    have hle := (ComputeProjectFinanceability.financeable_iff 1 0 0 [-2, 2]).mp h
    norm_num [FormationLedgerCore.bufferNeeded] at hle
  · norm_num [FormationLedgerCore.bufferNeeded]
  · exact (ComputeProjectFinanceability.financeable_iff 1 0 0 [0]).mpr
      (by norm_num [FormationLedgerCore.bufferNeeded])
  · intro h
    have hle := (ComputeProjectFinanceability.financeable_iff 1 0 0 [-2]).mp h
    norm_num [FormationLedgerCore.bufferNeeded] at hle

/-- **Evidence cost has an incidence, and it is never netted away.** Booked on the
input-cost line it reduces operating surplus and dated net cash one-for-one (operator
margin pays); raising the receipts line by the same amount restores net cash exactly
(buyer pays); booked against the first date it weakly raises the required buffer
(subscribers pay). -/
theorem evidence_cost_incidence {P : Type*} (e : EvidenceChoice) {σq : ℝ}
    (b : RecognisedReceipts.DatedBook P) (lines : ComputeFirmBudgetPath.Budget)
    (t : ℕ) (hcost : 0 ≤ e.cost σq) :
    EscReplacementAndDistribution.operatingSurplus b
        { lines with inputCost := fun s => lines.inputCost s + e.cost σq } t
      = EscReplacementAndDistribution.operatingSurplus b lines t - e.cost σq ∧
    ComputeFirmBudgetPath.Budget.net
        { lines with inputCost := fun s => lines.inputCost s + e.cost σq } t
      = ComputeFirmBudgetPath.Budget.net lines t - e.cost σq ∧
    ComputeFirmBudgetPath.Budget.net
        { lines with
          receipts := fun s => lines.receipts s + e.cost σq
          inputCost := fun s => lines.inputCost s + e.cost σq } t
      = ComputeFirmBudgetPath.Budget.net lines t ∧
    (∀ (x : ℝ) (xs : List ℝ),
      FormationLedgerCore.bufferNeeded (x :: xs)
        ≤ FormationLedgerCore.bufferNeeded ((x - e.cost σq) :: xs)) := by
  refine ⟨?_, ?_, ?_, fun x xs => ?_⟩
  · unfold EscReplacementAndDistribution.operatingSurplus
    dsimp only
    ring
  · unfold ComputeFirmBudgetPath.Budget.net
    dsimp only
    ring
  · unfold ComputeFirmBudgetPath.Budget.net
    dsimp only
    ring
  · exact EscFinancedProject.bufferNeeded_antitone
      (List.Forall₂.cons (by linarith) (EscFinancedProject.forall₂_le_refl xs))

/-- **Degenerate regressions.** Zero error scales recover perfect recognition and B1
full settlement; zero cost at the Stage 821 optimum recovers its deterrence with net
value equal to expected accepted claims; constant cost recovers the corner — net
value antitone in quality. -/
theorem degenerate_regressions (e : EvidenceChoice) {σq σq' p c : ℝ}
    (hb : 0 ≤ e.b) (hm : 0 ≤ e.m) (hσ : σq ≤ σq') :
    EvidenceMechanism.al 0 σq = 0 ∧
    EvidenceMechanism.be 0 σq = 0 ∧
    EvidenceMechanism.Eacc 0 σq e.m = e.m ∧
    EvidenceEconomy.accuracy p 0 0 = 1 ∧
    (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P) (t : ℕ),
      (∀ ev ∈ b.hist t, ev.kind = .done → ev.id ∈ (b.state t).paid) →
      RecognisedReceipts.settledDone b t
        = b.price * (b.hist t).countP fun ev => decide (ev.kind = .done)) ∧
    (e.cost = (fun _ => 0) → ∀ {π d w B k : ℝ}, 0 < e.a → 0 ≤ B → 0 < k →
      netEvidenceValue e
          (EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k))
        = EvidenceMechanism.Eacc e.b
          (EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k)) e.m ∧
      ClaimsIncentive.gain
          (1 - EvidenceMechanism.al e.a
            (EvidenceMechanism.sstar π d w e.a e.b (EvidenceMechanism.s0 e.a B k))) B k
        ≤ 0) ∧
    (e.cost = (fun _ => c) → netEvidenceValue e σq' ≤ netEvidenceValue e σq) := by
  refine ⟨by simp [EvidenceMechanism.al], by simp [EvidenceMechanism.be],
    by simp [EvidenceMechanism.Eacc, EvidenceMechanism.be],
    EvidenceEconomy.perfect_test p,
    fun b t hall => RecognisedReceipts.all_settled b t hall, ?_, ?_⟩
  · intro hcost π d w B k ha hB hk
    have heq := EvidenceMechanism.evidence_equilibrium (π := π) (d := d) (w := w)
      (a := e.a) (b := e.b) (B := B) (k := k) (m := e.m) ha hB hk
    dsimp only at heq
    refine ⟨?_, heq.2.2.1⟩
    unfold netEvidenceValue
    rw [hcost]
    simp
  · intro hcost
    unfold netEvidenceValue
    rw [hcost]
    dsimp only
    have hac := (EvidenceMechanism.accepted_claims (b := e.b) (σ := σq) (σ' := σq')
      (m := e.m) hb hm hσ).1
    linarith

/-- **NEGATIVE: quality is not truth.** At every quality below the corner with
positive false-accept scale the false-accept rate is strictly positive, and a
certified false job admitted and paid funds exactly like a real one (B1
`false_job_funds`). Certification does not imply truth (Stage 428). Optimal evidence
prices error; it does not eliminate it. -/
theorem quality_not_truth (e : EvidenceChoice) {σq : ℝ}
    (ha : 0 < e.a) (hσ : σq < 1) :
    0 < EvidenceMechanism.al e.a σq ∧
    (∀ {P A : Type*} {auth : Finset A} {k w t : ℕ} {r : A → Bool}
      (b : RecognisedReceipts.DatedBook P)
      (ev : EscPrimitives.Event ComputeEventStateContracts.JobKind)
      (_hdone : ev.kind = .done) (_hk : k ≤ EvidenceAdmission.authYes auth r)
      (_h1 : ev.time ≤ t) (_h2 : t ≤ ev.time + w)
      (_hhist0 : b.hist 0 = [ev]) (_hhist1 : b.hist 1 = [ev])
      (_hpaid0 : (b.state 0).paid = ∅) (_hpaid1 : (b.state 1).paid = {ev.id})
      (_hout : RecognisedReceipts.settledOutage b 1
        = RecognisedReceipts.settledOutage b 0),
      EvidenceAdmission.Admits auth k w r t ev
        ∧ RecognisedReceipts.receipts b 0 = b.price) ∧
    (∃ (sig : Unit → Finset Unit) (reported truth : Unit → ℝ),
      EvidenceGate.QuorumOK (fun _ => True) 1 sig ∧ reported () ≠ truth ()) := by
  refine ⟨?_, fun b ev hdone hk h1 h2 hhist0 hhist1 hpaid0 hpaid1 hout =>
    RecognisedReceipts.false_job_funds b ev hdone hk h1 h2 hhist0 hhist1 hpaid0
      hpaid1 hout, EvidenceGate.certified_not_true⟩
  unfold EvidenceMechanism.al
  exact mul_pos ha (by linarith)

/-- **NEGATIVE: perfect evidence is not free.** Zero false accepts require the corner
`σq = 1`, zero false rejects require `σq = 0`, both together are impossible at
positive base rates, and at the corner false rejects are maximal with net evidence
value strictly below any lower quality of no higher cost. -/
theorem perfect_evidence_not_free (e : EvidenceChoice) {σq : ℝ}
    (ha : 0 < e.a) (hb : 0 < e.b) (hm : 0 < e.m) (hσ : σq < 1)
    (hcost : e.cost σq ≤ e.cost 1) :
    (EvidenceMechanism.al e.a σq = 0 ↔ σq = 1) ∧
    (EvidenceMechanism.be e.b σq = 0 ↔ σq = 0) ∧
    ¬ (EvidenceMechanism.al e.a σq = 0 ∧ EvidenceMechanism.be e.b σq = 0) ∧
    EvidenceMechanism.al e.a 1 = 0 ∧
    EvidenceMechanism.be e.b 1 = e.b ∧
    netEvidenceValue e 1 < netEvidenceValue e σq := by
  have hal_iff : EvidenceMechanism.al e.a σq = 0 ↔ σq = 1 := by
    unfold EvidenceMechanism.al
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · linarith
    · intro h
      rw [h]
      simp
  have hbe_iff : EvidenceMechanism.be e.b σq = 0 ↔ σq = 0 := by
    unfold EvidenceMechanism.be
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · exact h'
    · intro h
      rw [h]
      simp
  refine ⟨hal_iff, hbe_iff, fun h => by
    have h1 := hal_iff.mp h.1
    have h0 := hbe_iff.mp h.2
    linarith, by simp [EvidenceMechanism.al], by simp [EvidenceMechanism.be], ?_⟩
  unfold netEvidenceValue EvidenceMechanism.Eacc EvidenceMechanism.be
  have hpos : 0 < e.b * (1 - σq) * e.m :=
    mul_pos (mul_pos hb (by linarith)) hm
  nlinarith [hpos, hcost]

end EndogenousComputeEvidenceQuality

#print axioms EndogenousComputeEvidenceQuality.EvidenceChoice
#print axioms EndogenousComputeEvidenceQuality.netEvidenceValue
#print axioms EndogenousComputeEvidenceQuality.quality_moves_receipts
#print axioms EndogenousComputeEvidenceQuality.optimal_quality_exists
#print axioms EndogenousComputeEvidenceQuality.quality_deterrence_joint
#print axioms EndogenousComputeEvidenceQuality.quality_buffer_tradeoff
#print axioms EndogenousComputeEvidenceQuality.evidence_cost_incidence
#print axioms EndogenousComputeEvidenceQuality.degenerate_regressions
#print axioms EndogenousComputeEvidenceQuality.quality_not_truth
#print axioms EndogenousComputeEvidenceQuality.perfect_evidence_not_free
