/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DynamicComputeRecognitionAppeals
import ArbiterIncentives
import DisputeFinality
import DisputeAudit
import ComputeAuditBudgetEquilibrium
import ComputeFirmBudgetPath
import ComputeLiquidityCapitalCallEquilibrium
import UnequalPatienceComputeVoting
import ComputeControllerPrivateBenefits
import ComputeConstitutionalAmendments
import ComputeParticipationAccessGovernance

/-!
# Governance appeals (Stage 1234)

Stage 1219 appeals a recognition decision inside a supplied rule:
error decays geometrically with rounds, delay is priced into the
funding buffer, and finality bounds what can still be corrected.
This stage appeals the governance decision itself — a vote, an
amendment, an admission or exclusion, a controller action. It adds
standing (who may appeal, at what weight threshold and bond), the
arbiter as an actor with incentives (Stage 418) and recusal from
the original deciders, appeal cost and its financing, and finality
of governance acts: which decisions are reversible, until when,
and what reversal does to shares already moved in the interim.
Governance without appeal is conversion power without correction;
appeal without finality is no governance at all. Both bounds are
proved.

The decision under appeal is a supplied value stated per theorem
(an error mass, a weight profile, a dispute record, a captured
rule). The composition theorem binds the appeal gates to Stage 1230
amendments and Stage 1233 access decisions at one shared quota.
Recusal is a hypothesis (`arbiter ∉ deciders`), never assumed
silently.

**Supplied:** the standing rule and threshold, the bond, the
arbiter's identity and selection, the error model, the appeal
window, and the decision under appeal. **Derived:** the
error/delay trade-off at governance stakes, standing and bond
incidence, arbiter deterrence thresholds, finality accounting
including irreversible interim dilution, and appeal financing.

**Results.**

* `appeal_error_governance`: governance-decision error decays
  with rounds exactly as Stage 1219 `appeal_error_decay`
  (iterate form, antitone, vanishing below survival factor one,
  constant at one); a finite optimal round count exists under
  unbounded delay cost (`optimal_appeal_length`), and a
  constrained optimum exists inside any appeal window. Total
  cost splits as residual error loss plus delay cost, and its
  incidence splits between appellant and all holders in any
  proportion `α`/`1 - α` with the total unchanged: who bears
  delay is a rule choice, the cost is not.
* `standing_threshold_incidence`: a weight threshold excludes
  exactly the holders below it; under harm antitone in weight
  (exclusion incidence largest for small holders) every excluded
  holder's harm is at least every included holder's. A bond
  above liquid wealth bars appeal however solvent the holder is
  in value terms (Stage 1211 `solvent_but_illiquid` form:
  positive equity value, dated need above reachable cash).
  Filing after the window bars appeal. Exhibited: weights
  `![3/5, 2/5]` at threshold `1/2` give the large holder
  standing and deny the small holder, and every threshold in
  `(2/5, 3/5]` does the same — a threshold chosen by the
  decisive coalition is self-protecting.
* `arbiter_incentives_governance`: the arbiter is honest exactly
  when the bribe is at most audit probability times stake
  (Stage 418 `honest_iff`, restated at Stage 1220
  `auditor_incentives`); a flat fee with no effective penalty is
  corruptible at any positive bribe; an outcome-contingent fee
  is a side payment of the fee's size; the least deterring
  audit probability is bribe bound over stake
  (`minAudit_deters`/`minAudit_least`) and falls as the stake
  rises (`stake_audit_tradeoff`). Without recusal the appeal
  collapses to the decider's own ruling; with recusal the
  arbiter differs from every decider.
* `finality_governance`: at a reachable dispute record every
  paid (finalised) decision is admitted, final and never
  reversed (`DisputeFinality.paid_final`), and a reversal
  requires the decision not yet final (`reverse_needs_open`);
  on the Stage 1217 ledger the settled stock never exceeds the
  final stock, which never exceeds the recognised stock, and
  receivables are the maximal correctable amount (Stage 1219
  `finality_bounds_correction`). The dispute fund is conserved,
  a paid disputed claim was upheld, and no payment applies
  while disputed (`DisputeAudit`). Filing after the window
  cannot appeal. Reversal before finality restores the rule
  but not interim dilution: a share `w` diluted by interim
  issuance `g > 0` falls to `w / (1 + g)`, a loss of exactly
  `w * g / (1 + g)` that reversal of the decision does not
  undo.
* `appeal_financing`: appeal cost — arbiter fee plus Stage 1220
  deterrence audit spend plus delay buffer — booked on the
  Stage 1149 maintenance line reduces closing cash
  one-for-one. The audit leg is exactly
  `unitCost * (∑ gain) / penalty`, strictly positive, least
  among deterring allocations, with zero net gain at the
  boundary (Stage 1220 `audit_not_self_financing`): bonds
  cover the system only if their total reaches the cost, and a
  bond above a holder's liquid wealth bars that holder's
  appeal, meritorious or not; a bond above the gain from
  reversal deters filing exactly.
* `recognition_appeal_regression`: appeal of a recognition
  decision recovers Stage 1219 exactly — one round multiplies
  error by the survival factor, zero rounds recover the
  initial error, receipts telescope (Stage B1), the priced
  form is Stage 1143 `appeals_clear_errors` — and zero
  threshold with non-negative weights is universal standing,
  zero bond with non-negative liquid wealth never bars on
  liquidity.
* `amendment_access_appeal_composition`: a coalition decisive at
  the entrenched amendment quota also carries the Stage 1233 access
  decision when the access quota equals that quota. Both versions
  increment by one. A blocking coalition vetoes both decisions for
  its complement. Bond and window gates still bar the appeal.
* `appeal_theatre` (NEGATIVE): exhibited regime — weights
  `![3/5, 2/5]`, threshold `1/2`, bond `1` against liquid
  wealth `1/2`, arbiter the large holder, window `5`, rounds
  `3`, error decaying to `1/8` — where every part of the
  procedure operates as stated and the affected holder cannot
  appeal at any filing date, while the arbiter takes any
  positive bribe at zero audit. Procedure without correction.
* `finality_locks_capture` (NEGATIVE): under Stage 1228
  capture the most patient type crossing one half votes pro
  rata forever and concentrates to one; an appeal filed after
  the window is barred at every weight profile, including
  re-equalised weights `![1/2, 1/2]` where both holders have
  standing. Finality protects captured constitutions exactly
  as it protects legitimate ones.

**Built on.** `DynamicComputeRecognitionAppeals` (Stage 1219:
`AppealProcess`, `residualError`, `totalAppealCost`,
`appeal_error_decay`, `optimal_appeal_length`,
`finality_bounds_correction`, `regressions`);
`ArbiterIncentives` (Stage 418: `honest`, `wrong`,
`contingentHonest`, `contingentWrong`, `minAudit`, `honest_iff`,
`flat_fee_corruptible`, `contingent_fee_bias`, `minAudit_deters`,
`minAudit_least`, `stake_audit_tradeoff`); `DisputeFinality`
(`St`, `Step`, `Reach`, `paid_final`, `reverse_needs_open`);
`DisputeAudit` (`State`, `Status`, `paidAmt`, `initial`,
`Reachable`, `conservation`, `paid_disputed_upheld`,
`no_pay_while_disputed`); `ComputeAuditBudgetEquilibrium`
(Stage 1220: `AuditMarket`, `requiredAudit`, `auditSpend`,
`auditor_incentives`, `audit_not_self_financing`);
`ComputeFirmBudgetPath` (Stage 1149: `Budget`,
`budget_identity`); `ComputeLiquidityCapitalCallEquilibrium`
(Stage 1211: `solvent_but_illiquid`);
`UnequalPatienceComputeVoting` (Stage 1228: `PatienceVote`,
`toRepeated`, `eventual_rule_capture`);
`ComputeControllerPrivateBenefits` (Stage 1232: `Controller`,
`extraction_equilibrium`); Stage 1230 (`Constitution`, `Amendment`,
`Amends`, `applyAmendment`, `amendment_validity`,
`entrenchment_binds`); Stage 1233 (`AccessRegime`, `AdmitsVote`,
`applyAccess`, `admission_decision_form`).

**Status: PARTIAL.** Standing, bond and window incidence,
arbiter deterrence, finality accounting and appeal financing
are proved given supplied standing rule, bond, arbiter
selection, error model and window. Arbiter selection governance
is Stage 1236. The error model is supplied, and strategic filing
beyond the bond/gain threshold is not derived.

**Not claimed.** That any stated threshold, bond or window is
the right one, that reversal probabilities in any real system
take these values, or that appeal rights on paper correct
anything — the first NEGATIVE is exactly that they need not.
-/

namespace ComputeGovernanceAppeals

open Finset Filter Topology

variable {I : Type*}

/-- A governance appeal: who appeals, who arbiters, the bond
posted, the filing window in dates after the decision, and the
rounds allowed. The decision under appeal is supplied per
theorem. -/
structure GovernanceAppeal (I : Type*) where
  appellant : I
  arbiter : I
  bond : ℝ
  window : ℕ
  rounds : ℕ

/-- Standing at a weight threshold: the holder's weight reaches
the threshold. -/
def Standing (w : I → ℝ) (threshold : ℝ) (i : I) : Prop :=
  threshold ≤ w i

/-- An appeal can be filed: the appellant has standing, can post
the bond from liquid wealth, and files inside the window. All
three gates are explicit; none is assumed. -/
def CanAppeal (a : GovernanceAppeal I) (w : I → ℝ) (threshold : ℝ)
    (liquid : I → ℝ) (filed : ℕ) : Prop :=
  Standing w threshold a.appellant ∧ a.bond ≤ liquid a.appellant
    ∧ filed ≤ a.window

/-- **Governance-decision error decays with rounds, at a priced
delay.** The error technology is Stage 1219's: residual error is
the iterate of one round's multiplication, antitone in rounds,
vanishing when the survival factor is below one, and constant
when it equals one. A finite optimal round count exists under
unbounded delay cost, and a constrained optimum exists inside
the appeal window. Total cost is residual error loss plus delay
cost, and splits between appellant and all holders in any
proportion with the total unchanged. -/
theorem appeal_error_governance (a : GovernanceAppeal I)
    (p : DynamicComputeRecognitionAppeals.AppealProcess) (v : ℝ)
    (hv : 0 ≤ v) (h1 : 0 ≤ p.e₁) (h0 : 0 ≤ p.e₂) (h2 : p.e₂ ≤ 1)
    (hdelay : Filter.Tendsto p.delayCost Filter.atTop Filter.atTop) :
    (∀ r : ℕ, DynamicComputeRecognitionAppeals.residualError p r
        = (fun x => x * p.e₂)^[r] p.e₁)
      ∧ Antitone (DynamicComputeRecognitionAppeals.residualError p)
      ∧ (p.e₂ < 1 → Filter.Tendsto
          (DynamicComputeRecognitionAppeals.residualError p)
          Filter.atTop (nhds 0))
      ∧ (p.e₂ = 1 → ∀ r : ℕ,
          DynamicComputeRecognitionAppeals.residualError p r = p.e₁)
      ∧ (p.e₂ < 1 → ∃ r : ℕ, ∀ s : ℕ,
          DynamicComputeRecognitionAppeals.totalAppealCost p v r
            ≤ DynamicComputeRecognitionAppeals.totalAppealCost p v s)
      ∧ (∃ r : ℕ, r ≤ a.window ∧ ∀ s : ℕ, s ≤ a.window →
          DynamicComputeRecognitionAppeals.totalAppealCost p v r
            ≤ DynamicComputeRecognitionAppeals.totalAppealCost p v s)
      ∧ (∀ r : ℕ,
          DynamicComputeRecognitionAppeals.totalAppealCost p v r
            = v * DynamicComputeRecognitionAppeals.residualError p r
              + p.delayCost r)
      ∧ (∀ (α : ℝ) (r : ℕ),
          α * DynamicComputeRecognitionAppeals.totalAppealCost p v r
            + (1 - α)
              * DynamicComputeRecognitionAppeals.totalAppealCost p v r
            = DynamicComputeRecognitionAppeals.totalAppealCost p v r) := by
  obtain ⟨hiter, hanti, hvanish, hconst⟩ :=
    DynamicComputeRecognitionAppeals.appeal_error_decay p h1 h0 h2
  obtain ⟨r, hrwin, hrmin⟩ := Finset.exists_min_image
    (Finset.range (a.window + 1))
    (DynamicComputeRecognitionAppeals.totalAppealCost p v)
    ⟨0, Finset.mem_range.2 (Nat.succ_pos a.window)⟩
  refine ⟨hiter, hanti, hvanish, hconst,
    fun hlt => (DynamicComputeRecognitionAppeals.optimal_appeal_length
      p v hv h1 h0 hlt hdelay).1,
    ⟨r, Nat.lt_succ_iff.1 (Finset.mem_range.1 hrwin),
      fun s hs => hrmin s (Finset.mem_range.2 (Nat.lt_succ_iff.2 hs))⟩,
    fun r => rfl, fun α r => by ring⟩

/-- **Standing and bond incidence.** A threshold excludes exactly
the holders below it, and under harm antitone in weight every
excluded holder's harm is at least every included holder's: the
gate binds hardest where the incidence is largest. A bond above
liquid wealth bars appeal, however solvent the holder is in
value terms (Stage 1211 `solvent_but_illiquid`); filing after
the window bars appeal. At weights `![3/5, 2/5]` every threshold
in `(2/5, 3/5]` gives the large holder standing and denies the
small holder. -/
theorem standing_threshold_incidence (w harm liquid : I → ℝ)
    (threshold : ℝ)
    (hanti : ∀ i j : I, w i ≤ w j → harm j ≤ harm i)
    (a : GovernanceAppeal I) :
    (∀ i : I, w i < threshold → ¬ Standing w threshold i)
      ∧ (∀ i j : I, Standing w threshold j → w i < threshold →
          harm j ≤ harm i)
      ∧ (liquid a.appellant < a.bond →
          ∀ filed : ℕ, ¬ CanAppeal a w threshold liquid filed)
      ∧ (∀ filed : ℕ, a.window < filed →
          ¬ CanAppeal a w threshold liquid filed)
      ∧ (∀ {S : Type*} [Fintype S]
            (b : ComputeFirmBudgetPath.Budget) (T t : ℕ)
            (need R P cap : ℝ) (ψ cf : S → ℝ),
            (∀ s, 0 < ψ s) → (∀ s, 0 ≤ cf s) → ∀ s₀ : S,
            0 < cf s₀ →
            (∀ u ≤ T, 0 ≤ b.cash0 + ∑ s ∈ Finset.range u, b.net s) →
            R + P + cap < need →
            b.Solvent T ∧ ¬ need ≤ R + P + cap
              ∧ 0 < RiskAdjustedComputeEquityValuation.equityValue ψ cf
              ∧ b.freeCash t = b.cash t - b.reserve t)
      ∧ Standing (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 0
      ∧ ¬ Standing (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 1
      ∧ (∀ threshold' : ℝ, 2 / 5 < threshold' → threshold' ≤ 3 / 5 →
          Standing (![3 / 5, 2 / 5] : Fin 2 → ℝ) threshold' 0
            ∧ ¬ Standing (![3 / 5, 2 / 5] : Fin 2 → ℝ) threshold' 1) := by
  refine ⟨fun i hi hstand => not_lt.2 hstand hi,
    fun i j hj hi => hanti i j (le_trans hi.le hj),
    fun hb filed hcan => not_lt.2 hcan.2.1 hb,
    fun filed hfiled hcan => not_lt.2 hcan.2.2 hfiled,
    fun b T t need R P cap ψ cf hψ hcf s₀ hs₀ hsolv hneed =>
      ComputeLiquidityCapitalCallEquilibrium.solvent_but_illiquid
        b T t need R P cap ψ cf hψ hcf s₀ hs₀ hsolv hneed,
    by norm_num [Standing], by norm_num [Standing],
    fun threshold' hgt hle =>
      ⟨by
          simp only [Standing, Matrix.cons_val_zero]
          exact hle,
        by
          simp only [Standing, Matrix.cons_val_one, Matrix.cons_val_zero]
          linarith⟩⟩

/-- **The arbiter is an actor.** Honesty is weakly optimal exactly
when the bribe is at most audit probability times stake; a flat
fee with no effective penalty is corruptible at any positive
bribe; an outcome-contingent fee acts as a side payment of the
fee's size; the least deterring audit probability is bribe bound
over stake and falls as the stake rises. Without recusal the
appeal ruling is the decider's own ruling; with recusal the
arbiter differs from every original decider. -/
theorem arbiter_incentives_governance (a : GovernanceAppeal I)
    (f b q S B : ℝ) :
    (ArbiterIncentives.wrong f b q S ≤ ArbiterIncentives.honest f
        ↔ b ≤ q * S)
      ∧ (q * S = 0 → 0 < b →
          ArbiterIncentives.honest f < ArbiterIncentives.wrong f b q S)
      ∧ (ArbiterIncentives.contingentWrong f q S
            ≤ ArbiterIncentives.contingentHonest ↔ f ≤ q * S)
      ∧ (0 < S → b ≤ B →
          ArbiterIncentives.wrong f b (ArbiterIncentives.minAudit B S) S
            ≤ ArbiterIncentives.honest f)
      ∧ (0 < S →
          (∀ f' : ℝ, ArbiterIncentives.wrong f' B q S
              ≤ ArbiterIncentives.honest f') →
          ArbiterIncentives.minAudit B S ≤ q)
      ∧ (∀ S₁ S₂ : ℝ, 0 ≤ B → 0 < S₁ → S₁ ≤ S₂ →
          ArbiterIncentives.minAudit B S₂
            ≤ ArbiterIncentives.minAudit B S₁)
      ∧ (∀ (ruling : I → Bool) (d : I), a.arbiter = d →
          ruling a.arbiter = ruling d)
      ∧ (∀ (deciders : Finset I), a.arbiter ∉ deciders →
          ∀ d ∈ deciders, a.arbiter ≠ d) := by
  obtain ⟨-, hiff, hcont, hdeters, hleast⟩ :=
    ComputeAuditBudgetEquilibrium.auditor_incentives f b q S
  refine ⟨hiff, fun hpen hb =>
      ArbiterIncentives.flat_fee_corruptible hpen hb,
    hcont, fun hS hb => hdeters B hS hb,
    fun hS h => hleast B hS h,
    fun S₁ S₂ hB h1 h12 =>
      ArbiterIncentives.stake_audit_tradeoff hB h1 h12,
    fun ruling d hd => by rw [hd],
    fun deciders hrec d hd heq => hrec (heq ▸ hd)⟩

/-- **Finality of governance acts.** Paid is final and reversal
needs the decision still open (`DisputeFinality`); on the Stage
1217 ledger receivables are the maximal correctable amount
(Stage 1219 `finality_bounds_correction`); the dispute fund is
conserved, a paid disputed claim was upheld, and nothing is paid
while disputed (`DisputeAudit`). Filing after the window cannot
appeal, and reversal does not undo interim dilution: a share
diluted by interim issuance falls by an exact amount that
restoring the rule does not restore. -/
theorem finality_governance (a : GovernanceAppeal I)
    (w liquid : I → ℝ) (threshold : ℝ) :
    (∀ (adm upholds closed : ℕ → Prop) (s : DisputeFinality.St),
        DisputeFinality.Reach adm upholds closed s →
        ∀ i ∈ s.paid, adm i ∧ i ∈ s.fin ∧ i ∉ s.rev)
      ∧ (∀ (adm upholds closed : ℕ → Prop)
            (s t : DisputeFinality.St) (i : ℕ),
          DisputeFinality.Step adm upholds closed s t →
          i ∈ t.rev → i ∉ s.rev → i ∉ s.fin)
      ∧ (∀ {adm upholds closed : ℕ → Prop} {P K : Type*}
            [DecidableEq K]
            (L : ComputeEventRevenueLedger.RevenueLedger P K) (t : ℕ),
          DisputeFinality.Reach adm upholds closed (L.state t) →
          (∀ i ∈ (L.state t).paid,
              adm i ∧ i ∈ (L.state t).fin ∧ i ∉ (L.state t).rev)
            ∧ (∀ (s t' : DisputeFinality.St) (i : ℕ),
                DisputeFinality.Step adm upholds closed s t' →
                i ∈ t'.rev → i ∉ s.rev → i ∉ s.fin)
            ∧ ComputeEventRevenueLedger.settledAt L t
                ≤ EventEconomy.payable L.contracts (L.hist t)
                    (L.state t).fin
            ∧ EventEconomy.payable L.contracts (L.hist t) (L.state t).fin
                ≤ ComputeEventRevenueLedger.owedAt L t
            ∧ ComputeEventRevenueLedger.ledgerReceivables L t
                = ((ComputeEventRevenueLedger.owedAt L t
                    - ComputeEventRevenueLedger.settledAt L t : ℕ) : ℝ)
            ∧ 0 ≤ ComputeEventRevenueLedger.ledgerReceivables L t)
      ∧ (∀ {n : ℕ} {attests upholds : Fin n → Prop} (f0 : ℕ)
            (amt : Fin n → ℕ) {s : DisputeAudit.State n},
          DisputeAudit.Reachable attests upholds
              (DisputeAudit.initial f0 amt) s →
          s.funds + ∑ i, DisputeAudit.paidAmt s i = f0
            ∧ (∀ i : Fin n, (s.claims i).st = DisputeAudit.Status.paid →
                (s.claims i).wasDisputed = true → upholds i))
      ∧ (∀ {n : ℕ} (s : DisputeAudit.State n) (i : Fin n),
          (s.claims i).st = DisputeAudit.Status.disputed →
          ¬ ((s.claims i).st = DisputeAudit.Status.approved
            ∨ (s.claims i).st = DisputeAudit.Status.upheld))
      ∧ (∀ filed : ℕ, a.window < filed →
          ¬ CanAppeal a w threshold liquid filed)
      ∧ (∀ wgt g : ℝ, 0 < wgt → 0 < g →
          wgt / (1 + g) < wgt
            ∧ wgt - wgt / (1 + g) = wgt * g / (1 + g)) := by
  refine ⟨fun adm upholds closed s hs i hi =>
      DisputeFinality.paid_final hs hi,
    fun adm upholds closed s t i h hrev hnew =>
      DisputeFinality.reverse_needs_open h hrev hnew,
    fun L t ht =>
      DynamicComputeRecognitionAppeals.finality_bounds_correction L t ht,
    fun f0 amt s hr => ⟨DisputeAudit.conservation f0 amt hr,
      fun i hp hw => DisputeAudit.paid_disputed_upheld f0 amt hr i hp hw⟩,
    fun s i hd => DisputeAudit.no_pay_while_disputed s i hd,
    fun filed hfiled hcan => not_lt.2 hcan.2.2 hfiled,
    fun wgt g hw hg => ?_⟩
  have h1g : (0 : ℝ) < 1 + g := by linarith
  constructor
  · rw [div_lt_iff₀ h1g]
    nlinarith
  · field_simp
    ring

/-- **Appeal financing.** The system cost — arbiter fee plus
Stage 1220 deterrence audit spend plus delay buffer — booked on
the Stage 1149 maintenance line reduces closing cash
one-for-one. The audit leg is strictly positive, exact, and
least among deterring allocations, with zero net gain at the
boundary (Stage 1220 `audit_not_self_financing`; the gain at
stake is the Stage 1232 controller benefit form): the system is
financed from somewhere, and bonds cover it only if their total
reaches the cost. A bond above liquid wealth bars the holder's
appeal; a bond above the gain from reversal deters filing. -/
theorem appeal_financing {ι : Type*} [Fintype ι]
    (m : ComputeAuditBudgetEquilibrium.AuditMarket ι)
    (lines : ComputeFirmBudgetPath.Budget) (t : ℕ) (fee delay : ℝ)
    (_hfee : 0 ≤ fee) (_hdelay : 0 ≤ delay)
    (hF : 0 < m.penalty) (hg : ∀ i, 0 ≤ m.gain i)
    (hc : 0 < m.unitCost) (hex : ∃ i, 0 < m.gain i) :
    (lines.cash (t + 1)
        - (fee
          + ComputeAuditBudgetEquilibrium.auditSpend m
              (ComputeAuditBudgetEquilibrium.requiredAudit m)
          + delay)
      = lines.cash t + lines.receipts t + lines.resaleProceeds t
        + lines.financeIn t - lines.inputCost t - lines.wages t
        - (lines.maintenance t
          + (fee
            + ComputeAuditBudgetEquilibrium.auditSpend m
                (ComputeAuditBudgetEquilibrium.requiredAudit m)
            + delay))
        - lines.capex t - lines.distributions t)
      ∧ 0 < ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m)
      ∧ ComputeAuditBudgetEquilibrium.auditSpend m
            (ComputeAuditBudgetEquilibrium.requiredAudit m)
          = m.unitCost * (∑ i, m.gain i) / m.penalty
      ∧ (∀ alloc : ι → ℝ, (∀ i, m.gain i ≤ alloc i * m.penalty) →
          ComputeAuditBudgetEquilibrium.auditSpend m
              (ComputeAuditBudgetEquilibrium.requiredAudit m)
            ≤ ComputeAuditBudgetEquilibrium.auditSpend m alloc)
      ∧ (∀ i, m.gain i
            - ComputeAuditBudgetEquilibrium.requiredAudit m i
              * m.penalty = 0)
      ∧ (∀ (n : ℕ) (bond : ℝ),
          (n : ℝ) * bond
              < fee
                + ComputeAuditBudgetEquilibrium.auditSpend m
                    (ComputeAuditBudgetEquilibrium.requiredAudit m)
                + delay →
          ¬ fee
              + ComputeAuditBudgetEquilibrium.auditSpend m
                  (ComputeAuditBudgetEquilibrium.requiredAudit m)
              + delay ≤ (n : ℝ) * bond)
      ∧ (∀ (a : GovernanceAppeal I) (w liquid : I → ℝ)
            (threshold : ℝ),
          liquid a.appellant < a.bond →
          ∀ filed : ℕ, ¬ CanAppeal a w threshold liquid filed)
      ∧ (∀ {J : Type*} [Fintype J]
            (c : ComputeControllerPrivateBenefits.Controller I)
            (t' : ℕ)
            (m' : ComputeAuditBudgetEquilibrium.AuditMarket J) (i : J),
          0 < m'.penalty → (∀ j, 0 ≤ m'.gain j) →
          0 < m'.unitCost → m'.gain i = c.benefit t' →
          ∀ a : ℝ, 0 < c.benefit t' - a * m'.penalty ↔
            a < ComputeAuditBudgetEquilibrium.requiredAudit m' i)
      ∧ (∀ gain bond : ℝ, gain < bond → gain - bond < 0) := by
  obtain ⟨hpos, hspend, hleast, hzero, -⟩ :=
    ComputeAuditBudgetEquilibrium.audit_not_self_financing (ι := ι)
      m hF hg hc hex
  have hbudget := ComputeFirmBudgetPath.budget_identity (b := lines) t
  refine ⟨by linarith, hpos, hspend, hleast, hzero,
    fun n bond hlt hle => not_lt.2 hle hlt,
    fun a w liquid threshold hb filed hcan =>
      not_lt.2 hcan.2.1 hb,
    fun c t' m' i hF' hg' hc' hgain =>
      (ComputeControllerPrivateBenefits.extraction_equilibrium
        c t' m' i hF' hg' hc' hgain).1,
    fun gain bond hlt => by linarith⟩

/-- **Recognition appeal regression.** Appealing a recognition
decision recovers Stage 1219 exactly: one round multiplies the
error by the survival factor, zero rounds recover the initial
error, receipts telescope over any horizon, and the priced form
is Stage 1143 `appeals_clear_errors`. Zero threshold at
non-negative weights is universal standing, and a zero bond at
non-negative liquid wealth never bars on liquidity. -/
theorem recognition_appeal_regression
    (p : DynamicComputeRecognitionAppeals.AppealProcess)
    (h0 : 0 ≤ p.e₂) :
    DynamicComputeRecognitionAppeals.residualError p 1 = p.e₁ * p.e₂
      ∧ DynamicComputeRecognitionAppeals.residualError p 0 = p.e₁
      ∧ (∀ {P : Type*} (b : RecognisedReceipts.DatedBook P) (T : ℕ),
          ∑ t ∈ Finset.range T, RecognisedReceipts.receipts b t
            = (((RecognisedReceipts.settledDone b T : ℤ)
                - RecognisedReceipts.settledDone b 0)
              - ((RecognisedReceipts.settledOutage b T : ℤ)
                - RecognisedReceipts.settledOutage b 0) : ℝ))
      ∧ (∀ price m : ℝ,
          (∀ k : ℕ, price * m * (fun x => x * p.e₂)^[k] p.e₁
              = price * m
                * DynamicComputeRecognitionAppeals.residualError p k)
            ∧ (p.e₂ < 1 → Filter.Tendsto
                (fun k : ℕ => price * m
                  * DynamicComputeRecognitionAppeals.residualError p k)
                Filter.atTop (nhds 0)))
      ∧ (∀ (w : I → ℝ), (∀ i, 0 ≤ w i) → ∀ i, Standing w 0 i)
      ∧ (∀ (a : GovernanceAppeal I) (w liquid : I → ℝ)
            (filed : ℕ),
          a.bond = 0 → 0 ≤ liquid a.appellant → filed ≤ a.window →
          Standing w 0 a.appellant → CanAppeal a w 0 liquid filed) := by
  obtain ⟨hzero, htele, hpriced, -⟩ :=
    DynamicComputeRecognitionAppeals.regressions.{u_2, 0, 0} p h0
  refine ⟨by simp [DynamicComputeRecognitionAppeals.residualError],
    hzero, htele, hpriced,
    fun w hw i => hw i,
    fun a w liquid filed hbond hliq hfiled hstand =>
      ⟨hstand, by rw [hbond]; exact hliq, hfiled⟩⟩

/-- **NEGATIVE: appeal theatre.** Exhibited regime: weights
`![3/5, 2/5]`, standing threshold `1/2`, the small holder
appellant with bond `1` against liquid wealth `1/2`, the large
holder arbiter, window `5`, three rounds, error decaying from
`1` to `1/8`. Every part of the procedure operates as stated —
rounds run, error falls, the window is open, an arbiter sits —
and the affected holder cannot appeal at any filing date, while
the arbiter takes any positive bribe at zero audit. Appeal
rights on paper, reversal impossible for the affected class. -/
theorem appeal_theatre :
    ¬ Standing (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 1
      ∧ Standing (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 0
      ∧ (∀ filed : ℕ,
          ¬ CanAppeal (⟨1, 0, 1, 5, 3⟩ : GovernanceAppeal (Fin 2))
            (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2)
            (![10, 1 / 2] : Fin 2 → ℝ) filed)
      ∧ DynamicComputeRecognitionAppeals.residualError
            ⟨1, 1 / 2, 3, fun _ => 0⟩ 3 = 1 / 8
      ∧ (∀ b : ℝ, 0 < b →
          ArbiterIncentives.honest 0
            < ArbiterIncentives.wrong 0 b 0 10)
      ∧ (⟨1, 0, 1, 5, 3⟩ : GovernanceAppeal (Fin 2)).arbiter = 0
      ∧ (⟨1, 0, 1, 5, 3⟩ : GovernanceAppeal (Fin 2)).window = 5 := by
  refine ⟨by norm_num [Standing], by norm_num [Standing],
    fun filed hcan => ?_,
    by norm_num [DynamicComputeRecognitionAppeals.residualError],
    fun b hb => ArbiterIncentives.flat_fee_corruptible (by norm_num) hb,
    rfl, rfl⟩
  have hstand := hcan.1
  norm_num [Standing] at hstand

/-- **NEGATIVE: finality locks capture.** Under Stage 1228
capture, once the uniquely most patient type crosses one half it
votes pro rata at every later date and concentrates to one. An
appeal filed after the window is barred at every weight profile
— including re-equalised weights `![1/2, 1/2]`, where both
holders have standing at threshold `1/2` and the bond is
postable. The window, not the merits and not the current
weights, decides; finality protects the captured constitution
exactly as it protects a legitimate one. -/
theorem finality_locks_capture :
    (∀ {I : Type*} [Fintype I] [Nonempty I]
        (p : UnequalPatienceComputeVoting.PatienceVote I),
        0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 → (∀ i, 0 < p.β i) →
        VotedOwnership.Simplex p.x0 → ∀ {i : I}, 0 < p.x0 i →
        (∀ j, j ≠ i → p.β j < p.β i) →
        (∀ T, 1 / 2
            < RepeatedComputeIssuanceVoting.votePath
                (UnequalPatienceComputeVoting.toRepeated p) T i →
          (∀ t, T ≤ t →
            RepeatedComputeIssuanceVoting.lamAt
                (UnequalPatienceComputeVoting.toRepeated p) t = 1
              ∧ 1 / 2
                < RepeatedComputeIssuanceVoting.votePath
                    (UnequalPatienceComputeVoting.toRepeated p) t i)
            ∧ Tendsto (fun t =>
                RepeatedComputeIssuanceVoting.votePath
                  (UnequalPatienceComputeVoting.toRepeated p) t i)
                atTop (𝓝 1)
            ∧ ∀ j, j ≠ i → Tendsto (fun t =>
                RepeatedComputeIssuanceVoting.votePath
                  (UnequalPatienceComputeVoting.toRepeated p) t j)
                atTop (𝓝 0))
          ∧ (1 / 2 < p.x0 i → ∀ t,
              RepeatedComputeIssuanceVoting.lamAt
                (UnequalPatienceComputeVoting.toRepeated p) t = 1))
      ∧ Standing (![1 / 2, 1 / 2] : Fin 2 → ℝ) (1 / 2) 0
      ∧ Standing (![1 / 2, 1 / 2] : Fin 2 → ℝ) (1 / 2) 1
      ∧ (∀ filed : ℕ, 5 < filed →
          ¬ CanAppeal (⟨1, 0, 1, 5, 3⟩ : GovernanceAppeal (Fin 2))
            (![1 / 2, 1 / 2] : Fin 2 → ℝ) (1 / 2)
            (![10, 10] : Fin 2 → ℝ) filed)
      ∧ (∀ (a : GovernanceAppeal I) (w liquid : I → ℝ)
            (threshold : ℝ) (filed : ℕ), a.window < filed →
          ¬ CanAppeal a w threshold liquid filed) := by
  refine ⟨fun p hγ hlo0 hlo1 hβ hx0 i hi0 hmax =>
      UnequalPatienceComputeVoting.eventual_rule_capture
        p hγ hlo0 hlo1 hβ hx0 hi0 hmax,
    by norm_num [Standing], by norm_num [Standing],
    fun filed hfiled hcan => ?_,
    fun a w liquid threshold filed hfiled hcan =>
      not_lt.2 hcan.2.2 hfiled⟩
  have hwin := hcan.2.2
  change filed ≤ 5 at hwin
  omega

/-- **Composition with Stages 1230 and 1233.** One coalition at one
quota carries both decisions. Decisiveness at the entrenched
amendment quota is decisiveness at the access quota when the two
quotas agree. Both applications increment their version by one.
A blocking coalition vetoes both decisions for its complement.
The bond and window gates still bar an appeal against either. -/
theorem amendment_access_appeal_composition [Fintype I]
    [DecidableEq I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : ComputeConstitutionalAmendments.Constitution)
    (a : ComputeConstitutionalAmendments.Amendment) (S : Finset I)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (auth' subscribers' : Finset I)
    (appeal : GovernanceAppeal I) (threshold : ℝ)
    (liquid : I → ℝ) (filed : ℕ)
    (hent : a.entrenched = true) (hquota : r.quota = c.amendQuota)
    (hamends : ComputeConstitutionalAmendments.Amends w c a S) :
    ComputeParticipationAccessGovernance.AdmitsVote w r S ∧
    (ComputeConstitutionalAmendments.applyAmendment c a).version
      = c.version + 1 ∧
    (ComputeParticipationAccessGovernance.applyAccess r auth'
        subscribers').version = r.version + 1 ∧
    (ComputeParticipationAccessGovernance.applyAccess r auth'
        subscribers').quota = c.amendQuota ∧
    (∀ B : Finset I,
      ComputeGovernanceCoalitions.Blocking w c.amendQuota B →
      ¬ ComputeConstitutionalAmendments.Amends w c a Bᶜ ∧
      ¬ ComputeParticipationAccessGovernance.AdmitsVote w r Bᶜ) ∧
    (liquid appeal.appellant < appeal.bond →
      ∀ f : ℕ, ¬ CanAppeal appeal w threshold liquid f) ∧
    (appeal.window < filed →
      ¬ CanAppeal appeal w threshold liquid filed) := by
  have hdec : VotingPower.Decisive w c.amendQuota S :=
    (((ComputeConstitutionalAmendments.amendment_validity.{_, 0, 0}
      (ι := I)).2.1 w c a S).2.2.1 hent).mp hamends
  have haccess : ComputeParticipationAccessGovernance.AdmitsVote
      w r S := by
    refine ((ComputeParticipationAccessGovernance.admission_decision_form.{_, 0, 0, 0, 0}
      (ι := I)).1 w r S).mpr ?_
    rw [hquota]
    exact hdec
  have hversion : (ComputeConstitutionalAmendments.applyAmendment
        c a).version = c.version + 1 :=
    ((ComputeConstitutionalAmendments.amendment_validity.{_, 0, 0}
      (ι := I)).1 c a).1
  have haccessver :
      (ComputeParticipationAccessGovernance.applyAccess r auth'
          subscribers').version = r.version + 1 :=
    ((ComputeParticipationAccessGovernance.admission_decision_form.{_, 0, 0, 0, 0}
      (ι := I)).2.1 r auth' subscribers').1
  have haccessquota :
      (ComputeParticipationAccessGovernance.applyAccess r auth'
          subscribers').quota = r.quota :=
    ((ComputeParticipationAccessGovernance.admission_decision_form.{_, 0, 0, 0, 0}
      (ι := I)).2.1 r auth' subscribers').2.2.2
  have hbond : liquid appeal.appellant < appeal.bond →
      ∀ f : ℕ, ¬ CanAppeal appeal w threshold liquid f :=
    (standing_threshold_incidence.{_, 0} w (fun _ => 0) liquid threshold
      (fun _ _ _ => le_refl 0) appeal).2.2.1
  have hwindow : appeal.window < filed →
      ¬ CanAppeal appeal w threshold liquid filed :=
    (standing_threshold_incidence.{_, 0} w (fun _ => 0) liquid threshold
      (fun _ _ _ => le_refl 0) appeal).2.2.2.1 filed
  refine ⟨haccess, hversion, haccessver, ?_, fun B hB => ?_,
    hbond, hwindow⟩
  · rw [haccessquota, hquota]
  · have hveto : ¬ ComputeConstitutionalAmendments.Amends
        w c a Bᶜ :=
      ((ComputeConstitutionalAmendments.entrenchment_binds
        (ι := I) hw).2.1 c a B hB hent).1
    refine ⟨hveto, fun h => hveto ?_⟩
    have hdecB : VotingPower.Decisive w r.quota Bᶜ :=
      ((ComputeParticipationAccessGovernance.admission_decision_form.{_, 0, 0, 0, 0}
        (ι := I)).1 w r Bᶜ).mp h
    rw [hquota] at hdecB
    exact (((ComputeConstitutionalAmendments.amendment_validity.{_, 0, 0}
      (ι := I)).2.1 w c a Bᶜ).2.2.1 hent).mpr hdecB

end ComputeGovernanceAppeals

#print axioms ComputeGovernanceAppeals.GovernanceAppeal
#print axioms ComputeGovernanceAppeals.Standing
#print axioms ComputeGovernanceAppeals.CanAppeal
#print axioms ComputeGovernanceAppeals.appeal_error_governance
#print axioms ComputeGovernanceAppeals.standing_threshold_incidence
#print axioms ComputeGovernanceAppeals.arbiter_incentives_governance
#print axioms ComputeGovernanceAppeals.finality_governance
#print axioms ComputeGovernanceAppeals.appeal_financing
#print axioms ComputeGovernanceAppeals.recognition_appeal_regression
#print axioms ComputeGovernanceAppeals.appeal_theatre
#print axioms ComputeGovernanceAppeals.finality_locks_capture
#print axioms ComputeGovernanceAppeals.amendment_access_appeal_composition
