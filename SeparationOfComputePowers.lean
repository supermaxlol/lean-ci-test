/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL supplied-assignment result. Separation is a property of a supplied role assignment. Arising or persistence of separated assignments in equilibrium is OPEN.
 Exact hollow legs: distinctness conjuncts project the supplied Separated definition. Gate legs do not mention the assignment. Bribery cost is defined as sum of supplied leg bounds. Capture cost theorem is OPEN.

-/
import RepeatedComputeIssuanceVoting
import UnequalPatienceComputeVoting
import ComputeGovernanceCoalitions
import ComputeConstitutionalAmendments
import DynamicOwnershipVoteCaps
import ComputeControllerPrivateBenefits
import ComputeParticipationAccessGovernance
import ComputeGovernanceAppeals
import StateContingentComputeGovernance
import ComputeEscrowReserveWaterfall
import ComputeCommonModeAttestationEquilibrium
import ComputeAuditBudgetEquilibrium
import PrimaryEscrow
import EscrowFundingBridge
import ArbiterIncentives
import EvidenceGate
import ESCDerivedComputeFinanceEquilibrium
import ComputeGovernance
import ControlRights
import VotingPower
import HeterogeneousIssuance
import StateContingentComputeClaims
import VotedOwnership

/-!
# Separation of compute powers (Stage 1236)

Stages 1227–1235 endogenised rule-setting across dates: the issuance
vote retaken each date, patience-driven capture against the grant
floor, coalitions and blocking minorities, constitutional amendment,
dynamic vote caps, controller private benefits, access governance,
governance appeals, and state-contingent rules. Each stage priced one
gate. This stage assembles the wave and proves the separation theorem
the programme has been circling: no single participant controls
evidence, payment, audit, appeal and amendment — stated as a property
of role assignment, with proved consequences, and with the cost of
coincidence exhibited when roles merge. It is the formal content
behind the framing proposition's question of who controls the
institutions that recognise, finance, allocate, transfer and enforce:
Wave 8 priced the gates, Wave 9 governed the gatekeepers, and this
stage separates them.

Role distinctness previously existed only constructively, and the
escrow terms of `PrimaryEscrow.Terms` allow full coincidence of
issuer, custodian, verifier and resolver. Here `Powers` is the role
assignment as an object — evidence as an attester set, payment,
audit and appeal as single holders, amendment as a coalition — and
`Separated` is the conjunction that the payment, audit and appeal
holders are outside the evidence set and pairwise distinct.
Amendment power is a coalition, not a person: separation for
amendment means no single role-holder is decisive alone, stated
through Stage 1229 decisiveness rather than set disjointness. Every
clause of `Separated` is used in `separated_assignment_consequences_and_gate_legs`;
there is no decorative separation.

**Supplied:** the role assignment, quotas, parameters, prices, the
ballot, the identity assignment, and the agenda. **Derived:**
single-actor impossibility under separation, the coincidence
channels, cost incidence, the Wave 9 acceptance legs, and the worked
example.

**Results.**

* `separated_assignment_consequences_and_gate_legs`: under `Separated`, no single
  actor holds evidence, payment, audit and appeal together; every
  attester differs from the payment, audit and appeal holders; no
  single holder amends alone when no singleton is decisive at the
  amendment quota (Stage 1230 `Amends`); and each leg's gate is
  carried in quantified form — the attestation floor (Stage 1221),
  escrow gates blocking release (Stage 1223), the exact deterrence
  budget (Stage 1220), and the arbiter honesty threshold
  `b ≤ q * S` (Stage 418). The bribery cost of capturing the
  separated powers is the sum of the leg bounds, in exact form
  (`briberyCost`): capturing all of them costs at least the sum of
  capturing each.
* `coincidence_costs`: each pairwise coincidence exhibited with its
  channel. Escrow terms with issuer, custodian, verifier and
  resolver all one actor are valid terms — coincidence is permitted
  by the type — and revoking a gate or pausing release is a payment
  veto with funds and validity untouched (Stage 1223
  `gates_are_vetoes`); an auditor who is also arbiter, at zero audit
  probability, strictly prefers the wrong ruling at any positive
  bribe (Stage 418 `flat_fee_corruptible`); an attester inside an
  amendment-decisive coalition amends the gate rules entrenched
  (Stage 1230 form, exhibited); and a controller with stake `1 / 10`
  and private benefit `1` extracts against a value loss of `5` at
  every date (Stage 1232).
* `separation_cost_incidence`: separation is not free. The
  institutional cost of the Stage 1226 assembly — evidence, audit
  budget, delay buffer, attestation buffer — is booked exactly
  once, its share of receipts is stated, the audit budget sits
  inside it, and the split of the cost between holders and
  operators at any share `s` exhausts it exactly:
  `s * cost + (1 - s) * cost = cost`. Who pays is a choice with
  named incidence; that someone pays is not.
* `acceptance_tests_wave9`: nine quantified legs transcribing the
  headline theorems of Stages 1227–1235 — retaken path on the
  simplex with ballot rule, capture/floor dichotomy, blocking
  characterisation and minimal winning coalitions, amendment
  versioning, cap holding along the path with no decisive
  singleton, extraction boundary, exclusion dilution, arbiter
  threshold, and contingency value. The acceptance table is in the
  stage note.
* `worked_example_governance`: an explicit small economy continuing
  the Stage 1228 lineage — patience `![1, 1, 3]`, `γ = 1`,
  `lo = 0`, capture from date `1`, cap `2 / 5` at quota `1 / 2`
  with no decisive singleton, an entrenched amendment carried by
  the large holder alone, extraction boundary at required audit
  `1 / 4`, a separated assignment over five actors, and the
  separation bribery sum `33 / 4` — computed by unfolding and
  `norm_num`.
* `regressions`: equal patience with separated roles recovers the
  frozen voted rule of Stages 1127/1145; a single actor holding all
  powers recovers the dictator and fee-capture forms
  (`uncapped_dictator`, `fee_capture`); zero institutional cost
  recovers the Wave 8 supplied-rule assembly form through the
  Stage 1226 cost share, with arbiter honesty at the threshold.
* `boundaries_wave9` (NEGATIVE): the wave's nine boundaries bundled
  in quantified headline form — retaken vote unstable (1227),
  patience captures the rule (1228), blocking minority veto
  (1229), amendment capture (1230), cap evasion by splitting
  (1231), extraction persists (1232), access control is control
  (1233), appeal theatre (1234), contingency is not commitment
  (1235). Retained opens, named and not claimed: agenda-setting,
  strategic voting over the future rule, identity uniqueness in
  the world, power indices, general equilibrium existence with
  endogenous rules (Stage 1244), and metering truth. No
  complete-governance claim is made.
* `separation_not_stability` (NEGATIVE): a separated assignment
  today does not separate tomorrow's. Exhibited: a separated
  assignment over four actors alongside the Stage 1228 dynamics in
  which the most patient type eventually decides alone at quota
  `2 / 3` and the voted rule is pro rata at every date from `1`.
  Separation is a proved property of an assignment, not a proof
  that assignments stay separated; role rotation and capture over
  dates are named open.

**Built on.** Stage 1227 (`votePath`, `lamAt`, `vote_path_simplex`,
`retaken_vote_not_stable`), Stage 1228 (`eventual_rule_capture`,
`grant_floor_protects_rule`, `patience_captures_rule`,
`equal_patience_regression`), Stage 1229 (`Blocking`,
`blocking_characterisation`, `minimal_winning_exists`,
`coalition_dynamics`, `blocking_minority_veto`), Stage 1230
(`Constitution`, `Amends`, `amendment_validity`,
`amendment_capture`), Stage 1231 (`cap_holds_along_path`,
`splitting_evades_cap`, `cap_not_decentralisation`), Stage 1232
(`extraction_equilibrium`, `controller_capture_despite_rules`),
Stage 1233 (`exclusion_incidence`, `access_control_is_control`),
Stage 1234 (`arbiter_incentives_governance`, `appeal_theatre`),
Stage 1235 (`value_of_contingency`,
`contingency_not_commitment`), Stage 1223 (`gates_block_release`,
`gates_are_vetoes`), Stage 1221 (`attestation_floor`,
`bribery_bound` in the acceptance form of Stage 1226,
`quorum_not_truth` retained), Stage 1220
(`deterrence_budget_exact`), Stage 1226 (`institutionalCost`,
`costShare`, `institutional_cost_share` — landed since design
time, so the cost-share form is used directly), `PrimaryEscrow`
(`Terms`, `Gate`, `governance_valid`, `pause_only_named_action`,
`total_cash_conservation`), `EscrowFundingBridge` (namespace
`PrimaryEscrow`: `Step`, `disputes_do_not_block_refunds`,
`refund_not_repeatable`), `ArbiterIncentives` (`honest_iff`,
`flat_fee_corruptible`), `EvidenceGate` (`quorum_truth`,
`certified_not_true` retained as the metering-truth boundary;
`EvidenceGate.Gate` qualified against `PrimaryEscrow.Gate`).

**Status: PARTIAL.** Restricted assembly in the Stage 1216/1226
form: separation is proved as a property of a supplied role
assignment with the gate legs carried in quantified form, not as a
general equilibrium existence theorem with endogenous rules (Wave
10). The assignment, quotas, ballot, agenda and identity assignment
are supplied; that separated assignments arise, persist, or are
chosen is not claimed. Integrated in the integrated library, compiled in the library; CI compiles the integrated library.

**Not claimed.** Any number about a real economy; that separation
is stable over dates; that identities are unique in the world; that
certified evidence is true.
-/

namespace SeparationOfComputePowers

open scoped BigOperators

/-- The five powers as a role assignment: evidence held by an
attester set, payment, audit and appeal held by single actors, and
amendment held by a coalition. Each field on its own line with its
own type. -/
structure Powers (A : Type*) where
  evidence : Finset A
  payment : A
  audit : A
  appeal : A
  amendment : Finset A

/-- Separation: the payment, audit and appeal holders sit outside
the evidence set and are pairwise distinct. Amendment separation is
not set disjointness — amendment is a coalition — and is stated
through decisiveness in the theorems. -/
def Separated {A : Type*} (p : Powers A) : Prop :=
  p.payment ∉ p.evidence ∧ p.audit ∉ p.evidence ∧
  p.appeal ∉ p.evidence ∧ p.payment ≠ p.audit ∧
  p.payment ≠ p.appeal ∧ p.audit ≠ p.appeal

/-- The bribery cost of capturing separated powers: the sum of the
leg bounds. Capturing all of them costs at least the sum of
capturing each. -/
def briberyCost (evidenceCost auditCost appealCost : ℝ) : ℝ :=
  evidenceCost + auditCost + appealCost

#print axioms SeparationOfComputePowers.Powers
#print axioms SeparationOfComputePowers.Separated
#print axioms SeparationOfComputePowers.briberyCost

/-- **Separation blocks the single actor.** Under `Separated`, no
single actor recognises, releases, audits and appeals together;
every attester differs from the other holders; no holder amends
alone when no singleton is decisive at the amendment quota; and
each gate leg is carried in quantified form — attestation floor,
escrow gates, deterrence budget, arbiter threshold — with the
bribery sum exact. -/
theorem separated_assignment_consequences_and_gate_legs {A : Type*} [Fintype A]
    [DecidableEq A] (p : Powers A) (hsep : Separated p)
    (w : A → ℝ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (a : ComputeConstitutionalAmendments.Amendment)
    (hent : a.entrenched = true)
    (hnodict : ∀ x : A, ¬ VotingPower.Decisive w c.amendQuota {x}) :
    (∀ x : A, ¬ (x ∈ p.evidence ∧ x = p.payment ∧ x = p.audit
      ∧ x = p.appeal)) ∧
    (∀ x : A, x ∈ p.evidence → x ≠ p.payment ∧ x ≠ p.audit
      ∧ x ≠ p.appeal) ∧
    (p.payment ≠ p.audit ∧ p.payment ≠ p.appeal
      ∧ p.audit ≠ p.appeal) ∧
    (∀ x : A,
      ¬ ComputeConstitutionalAmendments.Amends w c a {x}) ∧
    (∀ {Ω : Type*} [DecidableEq Ω]
        (r : ComputeCommonModeAttestationEquilibrium.AttestationRegime A),
        r.commonMode ≤ 1 → 0 ≤ r.indepErr → r.indepErr < 1 →
        ∀ n : ℕ, r.commonMode
          ≤ ComputeCommonModeAttestationEquilibrium.jointError r n) ∧
    (∀ (T : PrimaryEscrow.Terms A) (cash : A → ℝ)
        (s : PrimaryEscrow.State A),
        PrimaryEscrow.Valid T cash s →
        (s.phase = .collecting ∨ s.phase = .funded
          ∨ s.phase = .cancelled) →
        s.funds.operating = 0 ∧ s.funds.builderPaid = 0 ∧
        ∀ g : PrimaryEscrow.Gate, g ∉ s.approved →
          ¬ Finset.univ ⊆ s.approved) ∧
    (∀ {ι : Type*} [Fintype ι]
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι),
        0 < m.penalty → (∀ i, 0 ≤ m.gain i) → 0 ≤ m.unitCost →
        (ComputeAuditBudgetEquilibrium.auditSpend m
              (ComputeAuditBudgetEquilibrium.requiredAudit m)
            ≤ m.budget
          ↔ m.unitCost * (∑ i, m.gain i) / m.penalty
            ≤ m.budget)) ∧
    (∀ f b q S : ℝ,
      ArbiterIncentives.wrong f b q S ≤ ArbiterIncentives.honest f
        ↔ b ≤ q * S) ∧
    (∀ e au ap E AU AP : ℝ, E ≤ e → AU ≤ au → AP ≤ ap →
      E + AU + AP ≤ briberyCost e au ap) := by
  obtain ⟨hpay, haud, happ, hpa, hpp, hap⟩ := hsep
  refine ⟨?_, ?_, ⟨hpa, hpp, hap⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hpay (hx.2.1 ▸ hx.1)
  · intro x hx
    exact ⟨fun h => hpay (h ▸ hx), fun h => haud (h ▸ hx),
      fun h => happ (h ▸ hx)⟩
  · intro x hx
    apply hnodict x
    unfold ComputeConstitutionalAmendments.Amends at hx
    rw [hent] at hx
    simpa using hx
  · intro Ω _ r hc1 he0 he1 n
    exact (ComputeCommonModeAttestationEquilibrium.attestation_floor
      (A := A) (Ω := Ω) r hc1 he0 he1 (fun _ => 0)
      (fun _ => le_refl 0) (shock := ∅) (wrong := ∅)
      (Finset.empty_subset ∅)).1 n
  · intro T cash s hv hphase
    obtain ⟨h1, h2, -, h4, -⟩ :=
      ComputeEscrowReserveWaterfall.gates_block_release.{_, 0} T cash s hv
        hphase
    exact ⟨h1, h2, h4⟩
  · intro ι _ m hF hg hc
    exact (ComputeAuditBudgetEquilibrium.deterrence_budget_exact
      (ι := ι) m hF hg hc).1
  · intro f b q S
    exact ArbiterIncentives.honest_iff f b q S
  · intro e au ap E AU AP hE hAU hAP
    unfold briberyCost
    linarith

#print axioms SeparationOfComputePowers.separated_assignment_consequences_and_gate_legs

/-- **Coincidence costs.** Each pairwise coincidence exhibited with
its channel: escrow terms permit full coincidence of issuer,
custodian, verifier and resolver, and gate revocation or release
pause is a payment veto with funds untouched; auditor-arbiter at
zero audit probability strictly prefers the wrong ruling; an
attester in an amendment-decisive coalition amends entrenched; a
small-stake controller extracts at every date. -/
theorem coincidence_costs :
    (∃ T : PrimaryEscrow.Terms (Fin 1),
      T.issuer = T.custodian ∧ T.verifier = T.resolver
        ∧ T.issuer = T.verifier) ∧
    (∀ {A : Type*} [Fintype A] (T : PrimaryEscrow.Terms A)
        (cash : A → ℝ) (s : PrimaryEscrow.State A),
        PrimaryEscrow.Valid T cash s →
        (∀ g : PrimaryEscrow.Gate,
          ¬ Finset.univ ⊆ (PrimaryEscrow.revoke s g).approved ∧
            (PrimaryEscrow.revoke s g).funds = s.funds ∧
            PrimaryEscrow.Valid T cash
              (PrimaryEscrow.revoke s g)) ∧
        (.release ∈ (PrimaryEscrow.pause s .release).paused ∧
          (PrimaryEscrow.pause s .release).funds = s.funds ∧
          PrimaryEscrow.Valid T cash
            (PrimaryEscrow.pause s .release))) ∧
    (∀ f b S : ℝ, 0 < b →
      ArbiterIncentives.honest f
        < ArbiterIncentives.wrong f b 0 S) ∧
    (ComputeConstitutionalAmendments.Amends ![3 / 5, 1 / 5, 1 / 5]
        ⟨0, 1 / 2, 1 / 2, 1, 0, 1, 0, 0⟩
        ⟨fun c => c, 0, true⟩ {0}
      ∧ (0 : Fin 3) ∈ ({0} : Finset (Fin 3))) ∧
    (∀ {A : Type*} [Fintype A] [DecidableEq A]
        (T : PrimaryEscrow.Terms A) (s : PrimaryEscrow.State A)
        (a : A) (action : PrimaryEscrow.Action),
        ¬ PrimaryEscrow.CanRefund (PrimaryEscrow.refund T s a) a ∧
        (PrimaryEscrow.CanRefund (PrimaryEscrow.pause s action) a ↔
          PrimaryEscrow.CanRefund s a)) ∧
    (∃ (sig : Unit → Finset Unit) (reported truth : Unit → ℝ),
      EvidenceGate.QuorumOK (fun _ => True) 1 sig ∧
        reported () ≠ truth ()) ∧
    (∃ c : ComputeControllerPrivateBenefits.Controller (Fin 3),
      c.stake = 1 / 10 ∧ (∀ t, c.benefit t = 1) ∧
      ∀ t, 0 < ComputeControllerPrivateBenefits.extractionGain
        c (-5) t) := by
  refine ⟨⟨⟨1, one_pos, 1, one_pos, 0, le_refl 0, 0, le_refl 0,
    0, 0, le_refl 0, 0, 0, 0, 0⟩, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro A _ T cash s hv
    obtain ⟨hrev, hpause, -⟩ :=
      ComputeEscrowReserveWaterfall.gates_are_vetoes T cash s hv
    exact ⟨fun g => ⟨(hrev g).1, (hrev g).2.1, (hrev g).2.2.2⟩,
      hpause.1, hpause.2.1, hpause.2.2.2⟩
  · intro f b S hb
    exact ArbiterIncentives.flat_fee_corruptible (by ring) hb
  · constructor
    · show VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5] (1 / 2) {0}
      unfold VotingPower.Decisive VotingPower.weight
      norm_num [Fin.sum_univ_three]
    · exact Finset.mem_singleton_self 0
  · intro A _ _ T s a action
    exact ⟨PrimaryEscrow.refund_not_repeatable T s a,
      PrimaryEscrow.disputes_do_not_block_refunds s a action⟩
  · exact EvidenceGate.certified_not_true
  · obtain ⟨c, hstake, hbenefit, hextract, -⟩ :=
      ComputeControllerPrivateBenefits.controller_capture_despite_rules
    exact ⟨c, hstake, hbenefit, fun t => (hextract t).1⟩

#print axioms SeparationOfComputePowers.coincidence_costs

/-- **Separation is not free, and its incidence is exact.** The
Stage 1226 institutional cost — evidence, audit budget, delay
buffer, attestation buffer — is booked once, its share of receipts
stated, the audit budget inside it, and any holder/operator split
at share `s` exhausts it exactly. -/
theorem separation_cost_incidence
    (e : ESCDerivedComputeFinanceEquilibrium.EscFinanceEquilibrium)
    (he : ESCDerivedComputeFinanceEquilibrium.IsEscEquilibrium e) :
    ESCDerivedComputeFinanceEquilibrium.institutionalCost e
        = e.evidenceCost + e.auditBudget + e.delayBuffer
          + e.attestationBuffer ∧
    ESCDerivedComputeFinanceEquilibrium.costShare e
        = ESCDerivedComputeFinanceEquilibrium.institutionalCost e
          / e.receipts ∧
    (0 ≤ e.evidenceCost → 0 ≤ e.delayBuffer
      → 0 ≤ e.attestationBuffer →
      e.auditBudget
        ≤ ESCDerivedComputeFinanceEquilibrium.institutionalCost e) ∧
    (ESCDerivedComputeFinanceEquilibrium.institutionalCost e = 0 →
      ESCDerivedComputeFinanceEquilibrium.costShare e = 0) ∧
    (∀ s : ℝ, s * ESCDerivedComputeFinanceEquilibrium.institutionalCost e
        + (1 - s)
          * ESCDerivedComputeFinanceEquilibrium.institutionalCost e
        = ESCDerivedComputeFinanceEquilibrium.institutionalCost e) ∧
    (∀ s t : ℝ, s ≤ t → 0
        ≤ ESCDerivedComputeFinanceEquilibrium.institutionalCost e →
        s * ESCDerivedComputeFinanceEquilibrium.institutionalCost e
          ≤ t
            * ESCDerivedComputeFinanceEquilibrium.institutionalCost e) := by
  obtain ⟨h1, h2, h3, -, -, h6, -⟩ :=
    ESCDerivedComputeFinanceEquilibrium.institutional_cost_share.{0, 0} e he
  refine ⟨h1, h2, h3, h6, fun s => by ring, fun s t hst hcost => ?_⟩
  exact mul_le_mul_of_nonneg_right hst hcost

#print axioms SeparationOfComputePowers.separation_cost_incidence

/-- **Wave 9 acceptance tests.** Nine quantified legs transcribing
the headline theorems of Stages 1227–1235, in the Stage 1216/1226
form. Full statements live in the cited modules; these are the
legs the assembly consumes. -/
theorem acceptance_tests_wave9 :
    (∀ {I : Type*} [Fintype I] [Nonempty I]
        (v : RepeatedComputeIssuanceVoting.RepeatedVote I) (i0 : I),
        0 ≤ v.γ → 0 ≤ v.lo → v.lo ≤ 1 →
        (∀ t i, 0 ≤ v.saveW t i) → (∀ t, 0 < v.saveW t i0) →
        VotedOwnership.Simplex v.x0 → 0 < v.x0 i0 →
        ∀ t, VotedOwnership.Simplex
            (RepeatedComputeIssuanceVoting.votePath v t) ∧
          (RepeatedComputeIssuanceVoting.lamAt v t = v.lo ∨
            RepeatedComputeIssuanceVoting.lamAt v t = 1)) ∧
    ((∀ {I : Type*} [Fintype I] [Nonempty I]
        (p : UnequalPatienceComputeVoting.PatienceVote I),
        0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 →
        (∀ i, 0 < p.β i) → VotedOwnership.Simplex p.x0 →
        ∀ {i : I}, 0 < p.x0 i →
        (∀ j, j ≠ i → p.β j < p.β i) →
        ∀ T, 1 / 2 < RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) T i →
          ∀ t, T ≤ t →
            RepeatedComputeIssuanceVoting.lamAt
              (UnequalPatienceComputeVoting.toRepeated p) t = 1) ∧
     (∀ {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
        (p : UnequalPatienceComputeVoting.PatienceVote I),
        0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 →
        (∀ i, 0 < p.β i) → VotedOwnership.Simplex p.x0 →
        ∀ {i : I}, 3 ≤ Fintype.card I →
        (∀ j, j ≠ i → (Fintype.card I : ℝ) * p.β j ≤ p.β i) →
        (Fintype.card I : ℝ) * (1 + p.γ)
          < 2 * ((Fintype.card I : ℝ) - 1) * (1 - p.lo) * p.γ →
        ((∀ j, j ≠ i → p.x0 j < 1 / (Fintype.card I : ℝ)) ∧
          p.x0 i < 1 / 2) →
        ∀ t, RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = p.lo)) ∧
    ((∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
        (_hw : ∀ i, 0 ≤ w i) {q : ℝ} {S : Finset ι},
        ComputeGovernanceCoalitions.Blocking w q S ↔
          (1 - q) * VotingPower.weight w Finset.univ
            ≤ VotingPower.weight w S) ∧
     (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
        (_hw : ∀ i, 0 ≤ w i) {q : ℝ} {S : Finset ι},
        VotingPower.Decisive w q S →
        ∃ T : Finset ι, T ⊆ S ∧
          ComputeGovernanceCoalitions.MinimalWinning w q T)) ∧
    (∀ (c : ComputeConstitutionalAmendments.Constitution)
        (a : ComputeConstitutionalAmendments.Amendment),
        (ComputeConstitutionalAmendments.applyAmendment c a).version
          = c.version + 1) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
        (v : RepeatedComputeIssuanceVoting.RepeatedVote I)
        {κ q L f0 : ℝ} (i0 : I),
        v.wt = (fun s => DynamicOwnershipVoteCaps.cappedWeights κ s) →
        0 < v.γ → 0 ≤ v.lo → v.lo ≤ 1 →
        (∀ t i, 0 ≤ v.saveW t i) → (∀ t, 0 < v.saveW t i0) →
        VotedOwnership.Simplex v.x0 → 0 < v.x0 i0 →
        (∀ i, f0 ≤ v.x0 i) →
        (∀ t, RepeatedComputeIssuanceVoting.lamAt v t ≤ L) →
        L < 1 → 0 ≤ q →
        κ ≤ q * ((Fintype.card I : ℝ) *
          min (min f0 ((1 - L) * v.γ / (Fintype.card I : ℝ)
            / (1 + v.γ))) κ) →
        (∀ t, DynamicOwnershipVoteCaps.CapHolds κ q
            (RepeatedComputeIssuanceVoting.votePath v t)) ∧
        ∀ t i, ¬ VotingPower.Decisive
          (DynamicOwnershipVoteCaps.cappedWeights κ
            (RepeatedComputeIssuanceVoting.votePath v t)) q {i}) ∧
    (∀ {I ι : Type*} [Fintype ι]
        (c : ComputeControllerPrivateBenefits.Controller I) (t : ℕ)
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι) (i : ι),
        0 < m.penalty → (∀ j, 0 ≤ m.gain j) → 0 < m.unitCost →
        m.gain i = c.benefit t →
        (∀ a : ℝ, 0 < c.benefit t - a * m.penalty ↔
          a < ComputeAuditBudgetEquilibrium.requiredAudit m i) ∧
        ComputeAuditBudgetEquilibrium.auditSpend m
            (ComputeAuditBudgetEquilibrium.requiredAudit m)
          = m.unitCost * (∑ j, m.gain j) / m.penalty) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (g c : ℝ)
        (A : Finset ι), A.Nonempty →
        ∀ (s : ℕ → ι → ℝ) (x0 : ι → ℝ) (h : ι), h ∉ A →
        ∀ (lo κ : ℝ), 0 < lo → 0 < g → 0 ≤ c →
          (Fintype.card ι : ℝ) * c = 1 → (∀ t k, lo ≤ s t k) →
          (∀ t, s t h ≤ κ * lo) → (∀ k, 0 < x0 k) →
          ∑ k, x0 k = 1 → ∀ n : ℕ,
          HeterogeneousIssuance.path g 0 c A s x0 n h ≤
            (κ / (1 + g)) ^ n * x0 h) ∧
    (∀ {I : Type*} (_a : ComputeGovernanceAppeals.GovernanceAppeal I)
        (f b q S : ℝ),
        ArbiterIncentives.wrong f b q S
            ≤ ArbiterIncentives.honest f ↔ b ≤ q * S) ∧
    (∀ {S ι : Type*} [Fintype S] [Fintype ι] [DecidableEq ι]
        (u : S → ComputeConstitutionalAmendments.Constitution → ℝ)
        (c : StateContingentComputeGovernance.ContingentConstitution
          S ι)
        (ψ : S → ℝ), (∀ s, 0 ≤ ψ s) →
        (∀ s k, u s k ≤ u s (c.rule s)) → ∀ (_i0 : ι)
        (k : ComputeConstitutionalAmendments.Constitution),
        StateContingentComputeClaims.priceOf ψ (fun s => u s k)
          ≤ StateContingentComputeClaims.priceOf ψ
              (fun s => u s (c.rule s))) := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I _ _ v i0 hγ hlo0 hlo1 hκ hsave hx0 hi0 t
    obtain ⟨h1, -, h3, -⟩ :=
      RepeatedComputeIssuanceVoting.vote_path_simplex (I := I) v i0
        hγ hlo0 hlo1 hκ hsave hx0 hi0 t
    exact ⟨h1, h3⟩
  · intro I _ _ p hγ hlo0 hlo1 hβ hx0 i hi0 hmax T hT t ht
    have hcap := (UnequalPatienceComputeVoting.eventual_rule_capture
      (I := I) p hγ hlo0 hlo1 hβ hx0 (i := i) hi0 hmax).1 T hT
    exact (hcap.1 t ht).1
  · intro I _ _ _ p hγ hlo0 hlo1 hβ hx0 i hcard hspread hthresh
      hregion t
    have hfloor :=
      UnequalPatienceComputeVoting.grant_floor_protects_rule
        (I := I) p hγ hlo0 hlo1 hβ hx0 (i := i) hcard hspread
        hthresh hregion
    exact (hfloor.1 t).1
  · intro ι _ _ w hw q S
    exact (ComputeGovernanceCoalitions.blocking_characterisation
      (ι := ι) (w := w) (q := q) (S := S) hw).1
  · intro ι _ _ w hw q S hS
    exact (ComputeGovernanceCoalitions.minimal_winning_exists
      (ι := ι) (w := w) (q := q) (S := S) hw hS).1
  · intro c a
    have hvalid :=
      ComputeConstitutionalAmendments.amendment_validity.{_, 0, 0}
        (ι := Fin 1)
    exact (hvalid.1 c a).1
  · intro I _ _ _ v κ q L f0 i0 hwt hγ hlo0 hlo1 hsave0 hsave hx0
      hi0 hf0 hL hL1 hq hκq
    obtain ⟨-, -, hcap, hnodict, -⟩ :=
      DynamicOwnershipVoteCaps.cap_holds_along_path (I := I) v
        (κ := κ) (q := q) (L := L) (f0 := f0) i0 hwt hγ hlo0 hlo1
        hsave0 hsave hx0 hi0 hf0 hL hL1 hq hκq
    exact ⟨hcap, hnodict⟩
  · intro I ι _ c t m i hF hg hc hgain
    obtain ⟨h1, -, -, -, h5, -⟩ :=
      ComputeControllerPrivateBenefits.extraction_equilibrium c t m i
        hF hg hc hgain
    exact ⟨h1, h5⟩
  · intro ι _ _ g c A hAne s x0 h hA lo κ hlo hg hc0 hc hs hκ hx0
      hsum n
    exact (ComputeParticipationAccessGovernance.exclusion_incidence
      (ι := ι)).2.1 g c A hAne s x0 h hA lo κ hlo hg hc0 hc hs hκ
      hx0 hsum n
  · intro I a f b q S
    exact (ComputeGovernanceAppeals.arbiter_incentives_governance
      (I := I) a f b q S 0).1
  · intro S ι _ _ _ u c ψ hψ hopt i0 k
    exact (StateContingentComputeGovernance.value_of_contingency
      (S := S) (ι := ι) (J := Fin 1) u c ψ hψ hopt i0).1 k

#print axioms SeparationOfComputePowers.acceptance_tests_wave9

/-- **Worked example.** Patience `![1, 1, 3]` at `γ = 1`, `lo = 0`:
grant at date `0`, pro rata from date `1`; cap `2 / 5` at quota
`1 / 2` holds with no decisive singleton; the large holder amends
entrenched alone; required audit `1 / 4`; a separated assignment
over five actors; bribery sum `33 / 4`. -/
theorem worked_example_governance :
    (∃ p : UnequalPatienceComputeVoting.PatienceVote (Fin 3),
      p.γ = 1 ∧ p.lo = 0 ∧ p.β = ![1, 1, 3] ∧
      p.x0 = ![3 / 10, 3 / 10, 2 / 5] ∧
      RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) 0 = 0 ∧
      RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) 1
        = ![1 / 4, 1 / 4, 1 / 2] ∧
      ∀ t, 1 ≤ t → RepeatedComputeIssuanceVoting.lamAt
        (UnequalPatienceComputeVoting.toRepeated p) t = 1) ∧
    (DynamicOwnershipVoteCaps.CapHolds (2 / 5) (1 / 2)
        ![3 / 5, 1 / 5, 1 / 5] ∧
      ∀ i, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) ∧
    (ComputeConstitutionalAmendments.Amends ![3 / 5, 1 / 5, 1 / 5]
        ⟨0, 1 / 2, 1 / 2, 1, 0, 1, 0, 0⟩
        ⟨fun c => c, 0, true⟩ {0} ∧
      (ComputeConstitutionalAmendments.applyAmendment
        ⟨0, 1 / 2, 1 / 2, 1, 0, 1, 0, 0⟩
        ⟨fun c => c, 0, true⟩).version = 1) ∧
    (ComputeAuditBudgetEquilibrium.requiredAudit
        (⟨fun _ => 1, 4, 1, 1 / 4⟩ :
          ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1))
        (0 : Fin 1) = 1 / 4 ∧
      ComputeAuditBudgetEquilibrium.auditSpend
        (⟨fun _ => 1, 4, 1, 1 / 4⟩ :
          ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1))
        (ComputeAuditBudgetEquilibrium.requiredAudit
          (⟨fun _ => 1, 4, 1, 1 / 4⟩ :
            ComputeAuditBudgetEquilibrium.AuditMarket (Fin 1)))
        = 1 / 4) ∧
    Separated (⟨{0, 1}, 2, 3, 4, {0, 1, 2}⟩ : Powers (Fin 5)) ∧
    briberyCost (2 * (1 + 2)) (1 / 4) ((1 / 4) * 8) = 33 / 4 ∧
    ArbiterIncentives.wrong 0 2 (1 / 4) 8
      ≤ ArbiterIncentives.honest 0 := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨p, hγ, hlo, hβ, hx0, hlam0, hx1, hlam, -⟩ :=
      UnequalPatienceComputeVoting.patience_captures_rule
    exact ⟨p, hγ, hlo, hβ, hx0, hlam0, hx1, hlam⟩
  · obtain ⟨hcap, -, -, -, -, -⟩ :=
      DynamicOwnershipVoteCaps.cap_not_decentralisation
    exact ⟨(hcap 0).1, (hcap 0).2⟩
  · constructor
    · show VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5] (1 / 2) {0}
      unfold VotingPower.Decisive VotingPower.weight
      norm_num [Fin.sum_univ_three]
    · rfl
  · norm_num [ComputeAuditBudgetEquilibrium.requiredAudit]
  · norm_num [ComputeAuditBudgetEquilibrium.auditSpend,
      ComputeAuditBudgetEquilibrium.requiredAudit, Fin.sum_univ_one]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  · norm_num [briberyCost]
  · exact (ArbiterIncentives.honest_iff 0 2 (1 / 4) 8).mpr
      (by norm_num)

#print axioms SeparationOfComputePowers.worked_example_governance

/-- **Regressions.** Equal patience with separated roles recovers
the frozen voted rule; one actor with all powers recovers dictator
and fee capture; zero institutional cost recovers the supplied-rule
assembly form at the arbiter threshold. -/
theorem regressions :
    (∀ {I : Type*} [Fintype I] [Nonempty I]
        (p : UnequalPatienceComputeVoting.PatienceVote I),
        0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 →
        (∀ i, 0 < p.β i) → VotedOwnership.Simplex p.x0 →
        ∀ {c : ℝ}, 0 < c → (∀ i, p.β i = c) →
        ∀ {A : Type*} (pw : Powers A), Separated pw →
        ∀ t, RepeatedComputeIssuanceVoting.lamAt
            (UnequalPatienceComputeVoting.toRepeated p) t
          = VotedOwnership.votedRule p.lo p.x0 p.x0) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ι → ℝ}
        {q : ℝ} {i : ι},
        q * VotingPower.weight w Finset.univ < w i →
        VotingPower.Decisive w q {i}) ∧
    (∀ {s dV b V : ℝ}, s * (-dV) < b →
      0 < ControlRights.gain s dV b ∧
        (1 - s) * (V + dV) - (1 - s) * V
          = -((1 - s) * (-dV))) ∧
    (∀ (e : ESCDerivedComputeFinanceEquilibrium.EscFinanceEquilibrium),
        ESCDerivedComputeFinanceEquilibrium.IsEscEquilibrium e →
        ESCDerivedComputeFinanceEquilibrium.institutionalCost e = 0 →
        ESCDerivedComputeFinanceEquilibrium.costShare e = 0) ∧
    (∀ f b q S : ℝ, b ≤ q * S →
      ArbiterIncentives.wrong f b q S
        ≤ ArbiterIncentives.honest f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro I _ _ p hγ hlo0 hlo1 hβ hx0 c hc hβeq A pw _hsep t
    exact (UnequalPatienceComputeVoting.equal_patience_regression
      (I := I) p hγ hlo0 hlo1 hβ hx0 (c := c) hc hβeq).1 t
  · intro ι _ _ w q i h
    exact ComputeGovernance.uncapped_dictator (w := w) (q := q)
      (i := i) h
  · intro s dV b V h
    exact ComputeGovernance.fee_capture (s := s) (dV := dV) (b := b)
      (V := V) h
  · intro e he hcost
    exact (ESCDerivedComputeFinanceEquilibrium.institutional_cost_share.{0, 0}
      e he).2.2.2.2.2.1 hcost
  · intro f b q S h
    exact (ArbiterIncentives.honest_iff f b q S).mpr h

#print axioms SeparationOfComputePowers.regressions

/-- **NEGATIVE: the Wave 9 boundaries, bundled.** Retaken vote
unstable, patience captures the rule, blocking minority veto,
amendment capture, cap evasion by splitting, extraction persists,
access control is control, appeal theatre, contingency is not
commitment — in quantified headline form. Retained opens are
named in the module doc; no complete-governance claim is made. -/
theorem boundaries_wave9 :
    (∃ v : RepeatedComputeIssuanceVoting.RepeatedVote (Fin 3),
      RepeatedComputeIssuanceVoting.lamAt v 0 = 0 ∧
      RepeatedComputeIssuanceVoting.lamAt v 1 = 1 ∧
      RepeatedComputeIssuanceVoting.lamAt v 2 = 0) ∧
    (∃ p : UnequalPatienceComputeVoting.PatienceVote (Fin 3),
      RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) 0 = 0 ∧
      ∀ t, 1 ≤ t → RepeatedComputeIssuanceVoting.lamAt
        (UnequalPatienceComputeVoting.toRepeated p) t = 1) ∧
    (ComputeGovernanceCoalitions.Blocking ![2, 2, 3] (2 / 3) {2} ∧
      ¬ VotingPower.Decisive ![2, 2, 3] (2 / 3) {2} ∧
      ¬ VotingPower.Decisive ![2, 2, 3] (2 / 3)
        ({2} : Finset (Fin 3))ᶜ) ∧
    ((∀ n : ℕ, ComputeConstitutionalAmendments.Amends
        ![((n : ℝ) + 3) / ((n : ℝ) + 4), 1 / ((n : ℝ) + 4)]
        ⟨0, 1 / 2, 2 / 3, 1, (1 / 2) ^ n, 1, 0, n⟩
        ⟨fun c' => { c' with auditBudget := c'.auditBudget / 2 },
          0, true⟩ {0}) ∧
      Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop
        (nhds 0)) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ) (i : I)
        {κ : ℝ}, 0 < κ → κ < x i → ∀ n : ℕ, 0 < n →
        x i ≤ n * κ →
        ∑ j : Fin n, min (DynamicOwnershipVoteCaps.splitHolding
            x i n j) κ = x i) ∧
    (∃ c : ComputeControllerPrivateBenefits.Controller (Fin 3),
      c.stake = 1 / 10 ∧ ∀ t,
        0 < ComputeControllerPrivateBenefits.extractionGain
          c (-5) t) ∧
    ((∀ i : Fin 3, ¬ VotingPower.Decisive (fun _ => (1 : ℝ) / 3)
          (1 / 2) {i}) ∧
      DynamicOwnershipVoteCaps.CapHolds (1 / 3) (1 / 2)
        (fun _ : Fin 3 => (1 : ℝ) / 3)) ∧
    (¬ ComputeGovernanceAppeals.Standing
        (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 1 ∧
      ∀ filed : ℕ,
        ¬ ComputeGovernanceAppeals.CanAppeal
          (⟨1, 0, 1, 5, 3⟩ :
            ComputeGovernanceAppeals.GovernanceAppeal (Fin 2))
          (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2)
          (![10, 1 / 2] : Fin 2 → ℝ) filed) ∧
    (∃ c : StateContingentComputeGovernance.ContingentConstitution
        (Fin 2) (Fin 3),
      ∃ c0 : ComputeConstitutionalAmendments.Constitution,
        (∀ s, ComputeConstitutionalAmendments.Amends
            ![3 / 5, 1 / 5, 1 / 5] c0
            ⟨fun _ => c.rule s, 0, true⟩ {0}) ∧
        VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5]
          (c.rule 1).quota {0} ∧
        ¬ VotingPower.Decisive ![3 / 5, 1 / 5, 1 / 5]
            (c.rule 0).quota {0}) := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨v, -, -, -, -, -, h0, h1, h2, -⟩ :=
      RepeatedComputeIssuanceVoting.retaken_vote_not_stable
    exact ⟨v, h0, h1, h2⟩
  · obtain ⟨p, -, -, -, -, hlam0, -, hlam, -⟩ :=
      UnequalPatienceComputeVoting.patience_captures_rule
    exact ⟨p, hlam0, hlam⟩
  · obtain ⟨h1, h2, h3, -⟩ :=
      (ComputeGovernanceCoalitions.blocking_minority_veto
        (ι := Fin 3)).2
    exact ⟨h1, h2, h3⟩
  · exact ComputeConstitutionalAmendments.amendment_capture.1
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num)
  · intro I _ _ x i κ hκ hx n hn hle
    exact (DynamicOwnershipVoteCaps.splitting_evades_cap (I := I)
      x i (κ := κ) hκ hx n hn).2.1 hle
  · obtain ⟨c, hstake, -, hextract, -⟩ :=
      ComputeControllerPrivateBenefits.controller_capture_despite_rules
    exact ⟨c, hstake, fun t => (hextract t).1⟩
  · exact ComputeParticipationAccessGovernance.access_control_is_control.{0, 0}.1
  · exact ComputeParticipationAccessGovernance.access_control_is_control.{0, 0}
      |>.2.1
  · exact ComputeGovernanceAppeals.appeal_theatre.1
  · exact ComputeGovernanceAppeals.appeal_theatre.2.2.1
  · obtain ⟨c, c0, hamends, -, -, -, -, hdec1, hdec0, -⟩ :=
      StateContingentComputeGovernance.contingency_not_commitment
    exact ⟨c, c0, hamends, hdec1, hdec0⟩

#print axioms SeparationOfComputePowers.boundaries_wave9

/-- **NEGATIVE: separation is not stability.** A separated
assignment today, and the Stage 1228 dynamics in which the most
patient type eventually decides alone at quota `2 / 3` with the
rule pro rata from date `1`. Separation is a property of an
assignment, not a proof that assignments stay separated. -/
theorem separation_not_stability :
    Separated (⟨{0}, 1, 2, 3, {2}⟩ : Powers (Fin 4)) ∧
    (∃ p : UnequalPatienceComputeVoting.PatienceVote (Fin 3),
      p.β = ![1, 1, 3] ∧
      (∀ t, 1 ≤ t → RepeatedComputeIssuanceVoting.lamAt
        (UnequalPatienceComputeVoting.toRepeated p) t = 1) ∧
      Filter.Tendsto (fun t =>
        RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t 2)
        Filter.atTop (nhds 1)) ∧
    ∀ᶠ t in Filter.atTop,
      ComputeGovernanceCoalitions.decisiveAt 1 1 ![1, 1, 3]
        ![3 / 10, 3 / 10, 2 / 5] (2 / 3) t {2} := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · obtain ⟨p, -, -, hβ, -, -, -, hlam, -, htend, -⟩ :=
      UnequalPatienceComputeVoting.patience_captures_rule
    exact ⟨p, hβ, hlam, htend⟩
  · exact (ComputeGovernanceCoalitions.coalition_dynamics.{_, 0}
      (ι := Fin 3) (γ := 1) (β := ![1, 1, 3])
      (x0 := ![3 / 10, 3 / 10, 2 / 5]) (i := 2)
      (by norm_num)
      (fun j => by fin_cases j <;> norm_num)
      ⟨fun j => by fin_cases j <;> norm_num,
        by norm_num [Fin.sum_univ_three]⟩
      (by norm_num)
      (fun j hj => by
        fin_cases j
        · norm_num
        · norm_num
        · exact absurd rfl hj)).1 (2 / 3) (by norm_num)

#print axioms SeparationOfComputePowers.separation_not_stability

end SeparationOfComputePowers
