/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeConstitutionalAmendments
import ComputeParticipationAccessGovernance
import ComputeGovernanceCoalitions
import RepeatedComputeIssuanceVoting
import UnequalPatienceComputeVoting
import ComputeAuditBudgetEquilibrium
import ComputeCommonModeAttestationEquilibrium
import DynamicOwnershipVoteCaps
import EscPrimitives
import ContractLifecycle
import RecognisedReceipts
import ComputeEventRevenueLedger
import ContingentComputePaymentRights
import ComputeSettlementReplayConsistency
import VotingPower

/-!
# Contracts and governance as a correspondence (Stage 1241)

Wave 10 builds the existence argument for a finite-horizon compute
equilibrium out of best-response correspondences: operators
(Stage 1239), households (Stage 1240). This stage is the third
correspondence, and it is where the argument stops. Contracts and
governance under a **fixed or restricted rule** behave well: at a
fixed constitution and access regime the ESC legs are determinate
maps with exact accounting, and the successor rules reachable by one
decisive act form a finite set. But rule choice itself is discrete.
Convex combinations of constitutions are not constitutions the
governance process can reach, decisiveness flips under arbitrarily
small weight changes, and no Kakutani/Gale–Nikaido–Debreu argument
runs across the governance margin. That is why Stage 1244 fixes the
constitution and access regime within the horizon and names
endogenous amendment as open, rather than convexifying the rule
space and proving existence for a different institution.

The join this stage adds is the agreement map. Stage 1230 made the
constitution a state, but its `auditBudget`, `attestK` and `voteCap`
fields were bare numbers: nothing tied them to the Stage 1220 audit
market, the Stage 1221 attestation regime or the Stage 1231 cap
they govern. `ruleAgreement` is that tie, and
`fixed_rule_esc_determinate` is the theorem that under agreement
the constitution's numbers are exactly the gate parameters: the
deterrence budget in the constitution is the Stage 1220 threshold
spend, the attestation floor is Stage 1221 `jointError` at the
constitution's quorum, and the cap condition is Stage 1231
`CapHolds` at the constitution's cap.

**Supplied:** the rule menu (which amendments and access changes
are on the table — agenda power, named as supplied, not modelled),
the quotas, the identity identification (one type `ι` serves as
holders, contract parties and attesters; identity uniqueness in the
world is not claimed), the book and history. **Derived:** the
agreement map's consequences, finiteness and discrete closedness of
the successor-rule correspondence, the contract-lifecycle join, and
the non-convexity and discontinuity exhibits.

**Results.**

* `fixed_rule_esc_determinate`: at a fixed rule satisfying
  `ruleAgreement`, deterring every job at the least audit rates
  fits the constitution's audit budget exactly when the Stage 1220
  threshold spend does; joint attestation error at the
  constitution's quorum is bounded below by the common-mode floor
  and equals Stage 1221 `jointError` at the regime quorum; the cap
  condition at the constitution's cap is Stage 1231 `CapHolds` at
  the agreed cap; admissible contracts (both parties subscribers)
  trigger obligations only between subscribers, at the contract
  amount; ledger receipts are a determinate function of contracts,
  history and dispute record (Stage 1217); a certified false job
  still funds exactly `price` in receipts (Stage B1
  `false_job_funds` — determinacy is about settlement, not truth);
  and a contingent payment right with share in `[0, 1]` never
  exceeds realised settled receipts state by state (Stage 1222).
* `governanceBR_finite_closed`: the successor rules reachable by
  one decisive amendment or access act from a restricted menu form
  a finite set, nonempty exactly when some menu item has a decisive
  coalition; the set is closed in the discrete topology on rule
  space — stated with the topology named, so it is not mistaken
  for the Euclidean closed-graph property Stages 1239/1240 prove;
  every decisive coalition contains a minimal winning one
  (Stage 1229); blocking is the Stage 1229 weight characterisation;
  and a blocking minority at the amendment quota vetoes entrenched
  amendment by its complement (Stage 1230 `entrenchment_binds`).
* `contract_lifecycle_join`: the two amendment notions joined.
  A contract amendment satisfies the Stage `ContractLifecycle.Step`
  consent form when both parties consent; a terms change under a
  step forces payee consent and version monotonicity; a coalition
  decisive at the constitution's quota containing both parties
  carries the same step under governance consent even if neither
  party consents — and then the payee's missing consent is exactly
  accounted for by a decisive coalition containing the payee. The
  override is governance power over contracts, with its incidence
  named. Constitutional amendment is decisiveness at the applicable
  quota (Stage 1230 `Amends`).
* `restricted_rule_regressions`: an empty menu reaches no successor
  rule (the supplied-rule form Wave 8 assembled); a zero audit
  budget under agreement recovers the Stage 1220
  `underfunded_audit_theatre` boundary inside the correspondence —
  some job cheats with scalable profit; equal saving weights
  recover the frozen voted rule (Stage 1227 `frozen_regressions`);
  crossing one half on the retaken-vote path makes the voted rule
  pro rata from then on (Stage 1228 `eventual_rule_capture`); and
  replay determinacy does not certify truth (Stage 1224
  `replay_not_truth` exhibit: an admitted done-event pays exactly
  `price`).
* `no_fake_convexity` (NEGATIVE): exhibited constitutions with
  quotas `1 / 3` and `2 / 3` at weights `![2, 2, 3]` whose midpoint
  constitution (quota `1 / 2`) has a different decisive-coalition
  family from either endpoint — `{2}` decides at the first endpoint
  and not at the midpoint, `{0, 1}` decides at the midpoint and
  not at the second endpoint — and, when both endpoints are the
  reachable successors in a restricted menu, the midpoint rule is
  not a reachable successor at all. Averaging rules produces a
  rule with different governance content that the process cannot
  reach; convex-valuedness fails, and an existence proof that
  convexifies the rule space proves existence for a different
  institution.
* `governance_not_continuous` (NEGATIVE): for every `ε > 0` there
  are weight vectors within `ε` of each other at which the same
  coalition amends and does not amend (Stage 1228 flip form). Rule
  choice has no continuous selection in weights; small share
  movements flip constitutional outcomes, which is the dynamic
  content of Stages 1227/1228 stated as a correspondence failure.

**Built on.** Stage 1230 (`Constitution`, `Amendment`, `Amends`,
`applyAmendment`, `entrenchment_binds`), Stage 1233
(`AccessRegime`, `AdmitsVote`, `applyAccess`), Stage 1229
(`Blocking`, `MinimalWinning`, `blocking_characterisation`,
`minimal_winning_exists`), Stage 1227 (`votePath`, `lamAt`,
`frozen_regressions`), Stage 1228 (`PatienceVote`, `toRepeated`,
`eventual_rule_capture`), Stage 1220 (`AuditMarket`,
`requiredAudit`, `auditSpend`, `deterrence_budget_exact`,
`underfunded_audit_theatre`), Stage 1221 (`AttestationRegime`,
`jointError`, `attestation_floor`), Stage 1231 (`cappedWeights`,
`CapHolds`), `EscPrimitives` (`Contract`, `triggered`,
`triggered_source`), `ContractLifecycle` (`Live`, `Step`,
`terms_change_consent`, `step_version`), Stage B1 (`DatedBook`,
`receipts`, `false_job_funds`), Stage 1217 (`RevenueLedger`,
`ledgerReceipts`), Stage 1222 (`PaymentRight`, `rightClaim`,
`contingent_never_defaults`), Stage 1224 (`replay_not_truth`), and
Stage 1081 decisiveness (`VotingPower.Decisive`, `VotingPower.weight`).

**Status: PARTIAL.** Fixed/restricted rule by design: the
correspondence is finite-valued and discrete-closed, and the ESC
legs are determinate under agreement, but existence with endogenous
rule choice inside the horizon is open and, by the two NEGATIVEs,
not obtainable by convexification. The menu, quotas, identity
identification and book are supplied. Draft, not yet compiled; CI
is the first compiler. Manifest, lakefile and axiom-log entries
follow CI confirmation at the v2.36 candidate gate.

**Not claimed.** That any menu, quota or agreement parameter is
right; that a decisive coalition forms or proposes the exhibited
amendments; identity uniqueness behind the weights; that
determinate settlement tracks truth (the false-job leg is exactly
the failure of that inference); or that discrete closedness gives
any fixed-point property — it does not, and Stage 1244 must not
use it as if it did.
-/

namespace ContractGovernanceCorrespondence

open Finset Filter Topology
open scoped Topology

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq K]

/-- The rule space: a constitution (Stage 1230) paired with an
access regime (Stage 1233) over the same holders. Discrete: no
convex structure is claimed or available — the fields mix reals,
naturals and finite sets, and `no_fake_convexity` shows the natural
averaging operation leaves the reachable set. -/
abbrev RuleSpace (ι : Type*) :=
  ComputeConstitutionalAmendments.Constitution ×
    ComputeParticipationAccessGovernance.AccessRegime ι

/-- The agreement map: the constitution's bare numbers tied to the
gate objects they govern. The audit budget is the Stage 1220 audit
market's financed budget, the attestation quorum is the Stage 1221
regime's quorum, and the vote cap is the Stage 1231 cap parameter.
No such tie existed in the repo before this stage; under agreement
the constitution fields stop being bare numbers. -/
def ruleAgreement (c : ComputeConstitutionalAmendments.Constitution)
    (m : ComputeAuditBudgetEquilibrium.AuditMarket ι)
    (reg : ComputeCommonModeAttestationEquilibrium.AttestationRegime ι)
    (κ : ℝ) : Prop :=
  c.auditBudget = m.budget ∧ c.attestK = reg.k ∧ c.voteCap = κ

/-- Contracts admissible under a rule: both parties are subscribers
in the access regime. The subscribe margin of Stage 1233, stated as
a contract-menu restriction; amounts are naturals and budgets are
reals, bridged only by the explicit casts in the receipt legs. -/
def admissibleContracts (r : RuleSpace ι) :
    Set (List (EscPrimitives.Contract ι K)) :=
  {cs | ∀ c ∈ cs, c.payer ∈ r.2.subscribers ∧
    c.payee ∈ r.2.subscribers}

/-- The governance correspondence at weights `w`: successor rules
reachable by one decisive act from a restricted menu — a decisive
amendment from `menu` (Stage 1230 `Amends`, constitution replaced,
access regime kept) or a decisive access decision from
`accessMenu` (Stage 1233 `AdmitsVote`, access regime replaced,
constitution kept). The menu is supplied agenda power. -/
def governanceBR
    (menu : Finset ComputeConstitutionalAmendments.Amendment)
    (accessMenu : Finset (Finset ι × Finset ι))
    (w : ι → ℝ) (r : RuleSpace ι) : Set (RuleSpace ι) :=
  {r' | (∃ a ∈ menu, ∃ S : Finset ι,
      ComputeConstitutionalAmendments.Amends w r.1 a S ∧
        r' = (ComputeConstitutionalAmendments.applyAmendment r.1 a,
          r.2)) ∨
    (∃ p ∈ accessMenu, ∃ S : Finset ι,
      ComputeParticipationAccessGovernance.AdmitsVote w r.2 S ∧
        r' = (r.1,
          ComputeParticipationAccessGovernance.applyAccess r.2 p.1
            p.2))}

/-- The midpoint of two constitutions under fieldwise averaging,
named so the non-convexity exhibit can state exactly which
operation leaves the reachable set. Natural fields average by
natural division; the version is the first constitution's. This is
not a governance operation — that is the point of
`no_fake_convexity`. -/
noncomputable def midpointConstitution
    (c₁ c₂ : ComputeConstitutionalAmendments.Constitution) :
    ComputeConstitutionalAmendments.Constitution where
  lo := (c₁.lo + c₂.lo) / 2
  quota := (c₁.quota + c₂.quota) / 2
  amendQuota := (c₁.amendQuota + c₂.amendQuota) / 2
  voteCap := (c₁.voteCap + c₂.voteCap) / 2
  auditBudget := (c₁.auditBudget + c₂.auditBudget) / 2
  attestK := (c₁.attestK + c₂.attestK) / 2
  attestWindow := (c₁.attestWindow + c₂.attestWindow) / 2
  version := c₁.version

#print axioms ContractGovernanceCorrespondence.RuleSpace
#print axioms ContractGovernanceCorrespondence.ruleAgreement
#print axioms ContractGovernanceCorrespondence.admissibleContracts
#print axioms ContractGovernanceCorrespondence.governanceBR
#print axioms ContractGovernanceCorrespondence.midpointConstitution

omit [DecidableEq ι] in
/-- **At a fixed rule under agreement, the ESC legs are determinate
and the constitution's numbers are the gate parameters.** The
deterrence budget in the constitution is exactly the Stage 1220
threshold spend; joint attestation error at the constitution's
quorum sits at or above the common-mode floor and is Stage 1221
`jointError` at the regime quorum; the cap condition is Stage 1231
`CapHolds` at the agreed cap; admissible contracts trigger
obligations only between subscribers; ledger receipts are a
function of contracts, history and dispute record; a certified
false job still funds exactly `price` — determinacy is settlement,
not truth; and contingent rights never exceed settled receipts. -/
theorem fixed_rule_esc_determinate
    (m : ComputeAuditBudgetEquilibrium.AuditMarket ι)
    (reg : ComputeCommonModeAttestationEquilibrium.AttestationRegime ι)
    (κ : ℝ) (r : RuleSpace ι)
    (hagree : ruleAgreement r.1 m reg κ)
    (hF : 0 < m.penalty) (hg : ∀ i, 0 ≤ m.gain i)
    (hc : 0 ≤ m.unitCost)
    (hc1 : reg.commonMode ≤ 1) (he0 : 0 ≤ reg.indepErr)
    (he1 : reg.indepErr < 1) :
    (ComputeAuditBudgetEquilibrium.auditSpend m
        (ComputeAuditBudgetEquilibrium.requiredAudit m)
        ≤ r.1.auditBudget ↔
      m.unitCost * (∑ i, m.gain i) / m.penalty
        ≤ r.1.auditBudget) ∧
    (reg.commonMode ≤
        ComputeCommonModeAttestationEquilibrium.jointError reg
          r.1.attestK ∧
      ComputeCommonModeAttestationEquilibrium.jointError reg
          r.1.attestK
        = ComputeCommonModeAttestationEquilibrium.jointError reg
            reg.k) ∧
    (∀ w : ι → ℝ,
      DynamicOwnershipVoteCaps.CapHolds r.1.voteCap r.1.quota w ↔
        DynamicOwnershipVoteCaps.CapHolds κ r.1.quota w) ∧
    (∀ (cs : List (EscPrimitives.Contract ι K)),
      cs ∈ admissibleContracts r → ∀ c ∈ cs,
        ∀ (h : List (EscPrimitives.Event K)) (R : Finset ℕ),
          ∀ o ∈ EscPrimitives.triggered c h R,
            o.payer ∈ r.2.subscribers ∧
              o.payee ∈ r.2.subscribers ∧ o.amount = c.amount) ∧
    (∀ (L L' : ComputeEventRevenueLedger.RevenueLedger ι K),
      L.contracts = L'.contracts → L.hist = L'.hist →
        L.state = L'.state → ∀ t,
          ComputeEventRevenueLedger.ledgerReceipts L t
            = ComputeEventRevenueLedger.ledgerReceipts L' t) ∧
    (∀ (auth : Finset ι) (k w t : ℕ) (rep : ι → Bool)
        (b : RecognisedReceipts.DatedBook ι)
        (e : EscPrimitives.Event
          ComputeEventStateContracts.JobKind),
      e.kind = .done → k ≤ EvidenceAdmission.authYes auth rep →
        e.time ≤ t → t ≤ e.time + w → b.hist 0 = [e] →
          b.hist 1 = [e] → (b.state 0).paid = ∅ →
            (b.state 1).paid = {e.id} →
              RecognisedReceipts.settledOutage b 1
                = RecognisedReceipts.settledOutage b 0 →
                EvidenceAdmission.Admits auth k w rep t e ∧
                  RecognisedReceipts.receipts b 0 = b.price) ∧
    (∀ (S : Type*) [Fintype S]
        (pr : ContingentComputePaymentRights.PaymentRight ι S),
      0 ≤ pr.share → pr.share ≤ 1 → (∀ s, 0 ≤ pr.payoff s) →
        ∀ s, ContingentComputePaymentRights.rightClaim pr s
          ≤ pr.payoff s) := by
  obtain ⟨hbudget, hk, hcap⟩ := hagree
  refine ⟨?_, ?_, fun w => by rw [hcap], ?_, ?_, ?_, ?_⟩
  · rw [hbudget]
    exact (ComputeAuditBudgetEquilibrium.deterrence_budget_exact
      m hF hg hc).1
  · have hfloor :=
      (ComputeCommonModeAttestationEquilibrium.attestation_floor
        (A := ι) (Ω := Fin 1) reg hc1 he0 he1 (fun _ => 1)
        (fun _ => zero_le_one) (shock := ∅) (wrong := ∅)
        (Finset.empty_subset ∅)).1 r.1.attestK
    exact ⟨hfloor, by rw [hk]⟩
  · intro cs hcs c hcmem h R o ho
    unfold admissibleContracts at hcs
    obtain ⟨e, -, -, -, rfl⟩ := EscPrimitives.triggered_source ho
    exact ⟨(hcs c hcmem).1, (hcs c hcmem).2, rfl⟩
  · intro L L' hcontracts hhist hstate t
    unfold ComputeEventRevenueLedger.ledgerReceipts
      ComputeEventRevenueLedger.settledAt
    rw [hcontracts, hhist, hstate]
  · intro auth k w t rep b e hdone hk h1 h2 hhist0 hhist1 hpaid0
      hpaid1 hout
    exact RecognisedReceipts.false_job_funds (auth := auth)
      (k := k) (w := w) (t := t) (r := rep) b e hdone hk h1 h2
      hhist0 hhist1 hpaid0 hpaid1 hout
  · intro S _ pr hshare0 hshare1 hpay
    exact (ContingentComputePaymentRights.contingent_never_defaults
      pr hshare0 hshare1 hpay).1

#print axioms ContractGovernanceCorrespondence.fixed_rule_esc_determinate

/-- **The governance correspondence is finite-valued and closed in
the discrete topology — and that is all.** Successor rules from a
restricted menu are finite, nonempty exactly when some menu item
has a decisive coalition, and closed in the discrete topology on
rule space, named so it is not mistaken for Euclidean closed
graph. Minimal winning coalitions exist inside decisive ones,
blocking is the weight characterisation, and a blocking minority
at the amendment quota vetoes entrenched amendment by its
complement. None of this gives a fixed-point property across the
governance margin. -/
theorem governanceBR_finite_closed
    (menu : Finset ComputeConstitutionalAmendments.Amendment)
    (accessMenu : Finset (Finset ι × Finset ι))
    (w : ι → ℝ) (r : RuleSpace ι) (hw : ∀ i, 0 ≤ w i) :
    (governanceBR menu accessMenu w r).Finite ∧
    ((governanceBR menu accessMenu w r).Nonempty ↔
      (∃ a ∈ menu, ∃ S : Finset ι,
        ComputeConstitutionalAmendments.Amends w r.1 a S) ∨
      (∃ p ∈ accessMenu, ∃ S : Finset ι,
        ComputeParticipationAccessGovernance.AdmitsVote w r.2 S)) ∧
    IsClosed[⊥] (governanceBR menu accessMenu w r) ∧
    (∀ (q : ℝ) (S : Finset ι), VotingPower.Decisive w q S →
      ∃ T ⊆ S, ComputeGovernanceCoalitions.MinimalWinning w q T) ∧
    (∀ (q : ℝ) (S : Finset ι),
      ComputeGovernanceCoalitions.Blocking w q S ↔
        (1 - q) * VotingPower.weight w Finset.univ
          ≤ VotingPower.weight w S) ∧
    (∀ (c : ComputeConstitutionalAmendments.Constitution)
        (a : ComputeConstitutionalAmendments.Amendment)
        (B : Finset ι),
      ComputeGovernanceCoalitions.Blocking w c.amendQuota B →
        a.entrenched = true →
          ¬ ComputeConstitutionalAmendments.Amends w c a Bᶜ) := by
  refine ⟨?_, ?_, @isClosed_discrete _ ⊥
      (@DiscreteTopology.mk _ ⊥ rfl) _, ?_, ?_, ?_⟩
  · have hsub : governanceBR menu accessMenu w r ⊆
        (fun a => (ComputeConstitutionalAmendments.applyAmendment
            r.1 a, r.2)) '' ↑menu ∪
          (fun p : Finset ι × Finset ι => (r.1,
            ComputeParticipationAccessGovernance.applyAccess r.2
              p.1 p.2)) '' (↑accessMenu :
                Set (Finset ι × Finset ι)) := by
      intro r' hr'
      unfold governanceBR at hr'
      rcases hr' with ⟨a, ha, S, -, rfl⟩ | ⟨p, hp, S, -, rfl⟩
      · exact Or.inl ⟨a, Finset.mem_coe.mpr ha, rfl⟩
      · exact Or.inr ⟨p, Finset.mem_coe.mpr hp, rfl⟩
    exact ((menu.finite_toSet.image _).union
      (accessMenu.finite_toSet.image _)).subset hsub
  · constructor
    · rintro ⟨r', hr'⟩
      unfold governanceBR at hr'
      rcases hr' with ⟨a, ha, S, hS, -⟩ | ⟨p, hp, S, hS, -⟩
      · exact Or.inl ⟨a, ha, S, hS⟩
      · exact Or.inr ⟨p, hp, S, hS⟩
    · rintro (⟨a, ha, S, hS⟩ | ⟨p, hp, S, hS⟩)
      · exact ⟨_, Or.inl ⟨a, ha, S, hS, rfl⟩⟩
      · exact ⟨_, Or.inr ⟨p, hp, S, hS, rfl⟩⟩
  · intro q S hS
    exact (ComputeGovernanceCoalitions.minimal_winning_exists
      (w := w) hw (q := q) (S := S) hS).1
  · intro q S
    exact (ComputeGovernanceCoalitions.blocking_characterisation
      (w := w) hw (q := q) (S := S)).1
  · intro c a B hB hent
    exact ((ComputeConstitutionalAmendments.entrenchment_binds
      (w := w) hw).2.1 c a B hB hent).1

#print axioms ContractGovernanceCorrespondence.governanceBR_finite_closed

omit [DecidableEq K] [DecidableEq ι] in
/-- **The contract-lifecycle join.** Both-party consent carries a
contract amendment in the `ContractLifecycle.Step` form; a terms
change under any step forces payee consent and version
monotonicity; a coalition decisive at the constitution's quota
containing both parties carries the same step under governance
consent even if neither party consents, and then the payee's
missing consent is exactly accounted for by a decisive coalition
containing the payee — governance power over contracts, incidence
named. Constitutional amendment is decisiveness at the applicable
quota. -/
theorem contract_lifecycle_join (w : ι → ℝ)
    (cst : ComputeConstitutionalAmendments.Constitution) :
    (∀ (consents : ι → Prop) (now : ℕ)
        (l : ContractLifecycle.Live ι K)
        (c' : EscPrimitives.Contract ι K),
      l.status = .active → consents l.terms.payer →
        consents l.terms.payee → c'.payer = l.terms.payer →
          c'.payee = l.terms.payee →
            ContractLifecycle.Step consents now l
              { l with terms := c', version := l.version + 1 }) ∧
    (∀ (consents : ι → Prop) (now : ℕ)
        (l l' : ContractLifecycle.Live ι K),
      ContractLifecycle.Step consents now l l' →
        l'.terms ≠ l.terms → consents l.terms.payee ∧
          l.version ≤ l'.version) ∧
    (∀ (consents : ι → Prop) (now : ℕ)
        (l : ContractLifecycle.Live ι K)
        (c' : EscPrimitives.Contract ι K) (S : Finset ι),
      l.status = .active → VotingPower.Decisive w cst.quota S →
        l.terms.payer ∈ S → l.terms.payee ∈ S →
          c'.payer = l.terms.payer → c'.payee = l.terms.payee →
            ContractLifecycle.Step
              (fun p => consents p ∨ ∃ T : Finset ι,
                VotingPower.Decisive w cst.quota T ∧ p ∈ T)
              now l { l with terms := c', version := l.version + 1 }) ∧
    (∀ (consents : ι → Prop) (now : ℕ)
        (l l' : ContractLifecycle.Live ι K),
      ContractLifecycle.Step
          (fun p => consents p ∨ ∃ T : Finset ι,
            VotingPower.Decisive w cst.quota T ∧ p ∈ T)
          now l l' →
        l'.terms ≠ l.terms → ¬ consents l.terms.payee →
          ∃ T : Finset ι, VotingPower.Decisive w cst.quota T ∧
            l.terms.payee ∈ T) ∧
    (∀ (a : ComputeConstitutionalAmendments.Amendment)
        (S : Finset ι),
      ComputeConstitutionalAmendments.Amends w cst a S ↔
        VotingPower.Decisive w
          (if a.entrenched then cst.amendQuota else cst.quota)
          S) := by
  refine ⟨fun consents now l c' h hp hq hpay hpe =>
      ContractLifecycle.Step.amend l c' h hp hq hpay hpe,
    fun consents now l l' h hne =>
      ⟨ContractLifecycle.terms_change_consent h hne,
        ContractLifecycle.step_version h⟩,
    fun consents now l c' S h hdec hpayer hpayee hpay hpe =>
      ContractLifecycle.Step.amend l c' h
        (Or.inr ⟨S, hdec, hpayer⟩) (Or.inr ⟨S, hdec, hpayee⟩)
        hpay hpe,
    ?_, fun a S =>
      ((ComputeConstitutionalAmendments.amendment_validity.{u_1, 0, 0}
        (ι := ι)).2.1 w cst a S).1⟩
  intro consents now l l' h hne hnot
  rcases ContractLifecycle.terms_change_consent h hne with
    hcons | hover
  · exact absurd hcons hnot
  · exact hover

#print axioms ContractGovernanceCorrespondence.contract_lifecycle_join

omit [DecidableEq ι] in
/-- **Restricted-rule regressions.** An empty menu reaches no
successor rule: the supplied-rule form. A zero audit budget
recovers the Stage 1220 underfunded-audit boundary inside the
correspondence. Equal saving weights recover the frozen voted rule
(Stage 1227); crossing one half makes the retaken vote pro rata
from then on (Stage 1228); and replay determinacy does not
certify truth (Stage 1224 exhibit). -/
theorem restricted_rule_regressions :
    (∀ (w : ι → ℝ) (r : RuleSpace ι),
      governanceBR ∅ ∅ w r = ∅) ∧
    (∀ (m : ComputeAuditBudgetEquilibrium.AuditMarket ι),
      0 < m.penalty → 0 < m.unitCost → m.budget = 0 →
        0 < m.unitCost * (∑ i, m.gain i) / m.penalty →
          ∀ a : ι → ℝ,
            ComputeAuditBudgetEquilibrium.auditSpend m a
              ≤ m.budget →
              ∃ i, a i
                  < ComputeAuditBudgetEquilibrium.requiredAudit m i ∧
                0 < m.gain i - a i * m.penalty ∧
                ∀ bound : ℝ, ∃ n : ℕ,
                  bound < n * (m.gain i - a i * m.penalty)) ∧
    (∀ [Nonempty ι]
        (v : RepeatedComputeIssuanceVoting.RepeatedVote ι)
        (c : ℝ), 0 < c → v.wt = id →
          (∀ t, v.saveW t = fun _ => c) → 0 ≤ v.γ → 0 ≤ v.lo →
            v.lo ≤ 1 → VotedOwnership.Simplex v.x0 →
              ∀ t, RepeatedComputeIssuanceVoting.lamAt v t
                = VotedOwnership.votedRule v.lo v.x0 v.x0) ∧
    (∀ [Nonempty ι]
        (p : UnequalPatienceComputeVoting.PatienceVote ι) (i : ι),
      0 ≤ p.γ → 0 ≤ p.lo → p.lo ≤ 1 → (∀ j, 0 < p.β j) →
        VotedOwnership.Simplex p.x0 → 0 < p.x0 i →
          (∀ j, j ≠ i → p.β j < p.β i) →
            ∀ T, 1 / 2
                < RepeatedComputeIssuanceVoting.votePath
                    (UnequalPatienceComputeVoting.toRepeated p) T i →
              ∀ t, T ≤ t →
                RepeatedComputeIssuanceVoting.lamAt
                    (UnequalPatienceComputeVoting.toRepeated p) t
                  = 1) ∧
    (∃ (b : RecognisedReceipts.DatedBook Unit)
        (e : EscPrimitives.Event
          ComputeEventStateContracts.JobKind),
      e.kind = .done ∧ 0 < b.price ∧
        EvidenceAdmission.Admits {()} 1 0 (fun _ => true)
          e.time e ∧
        RecognisedReceipts.receipts b 0 = b.price) := by
  refine ⟨fun w r => by ext r'; simp [governanceBR], ?_, ?_, ?_,
    ComputeSettlementReplayConsistency.replay_not_truth.{0, 0, 0, 0}.2.1⟩
  · intro m hF hc hbudget hthr a hplan
    exact (ComputeAuditBudgetEquilibrium.underfunded_audit_theatre
      m hF hc a hplan (by rw [hbudget]; exact hthr)).1
  · intro _ v c hc hwt hκ hγ hlo0 hlo1 hx0
    exact (RepeatedComputeIssuanceVoting.frozen_regressions
      (I := ι) v hc hwt hκ hγ hlo0 hlo1 hx0).1.2
  · intro _ p i hγ hlo0 hlo1 hβ hx0 hi0 hmax T hT t ht
    exact (((UnequalPatienceComputeVoting.eventual_rule_capture
      p hγ hlo0 hlo1 hβ hx0 hi0 hmax).1 T hT).1 t ht).1

#print axioms ContractGovernanceCorrespondence.restricted_rule_regressions

/-- **NEGATIVE: no fake convexity.** Constitutions with quotas
`1 / 3` and `2 / 3` at weights `![2, 2, 3]` have a midpoint
constitution (quota `1 / 2`) whose decisive-coalition family
differs from either endpoint's: `{2}` decides at the first
endpoint and not at the midpoint, `{0, 1}` decides at the midpoint
and not at the second endpoint. And when both endpoints are the
reachable successors of a restricted menu, the midpoint rule is
not a reachable successor. Averaging rules is not a governance
operation; convex-valuedness fails, and an existence proof that
convexifies the rule space proves existence for a different
institution. -/
theorem no_fake_convexity :
    ∃ (c₁ c₂ : ComputeConstitutionalAmendments.Constitution)
        (w : Fin 3 → ℝ) (S T : Finset (Fin 3)),
      VotingPower.Decisive w c₁.quota S ∧
      ¬ VotingPower.Decisive w
          (midpointConstitution c₁ c₂).quota S ∧
      VotingPower.Decisive w (midpointConstitution c₁ c₂).quota T ∧
      ¬ VotingPower.Decisive w c₂.quota T ∧
      (∀ (menu : Finset
            ComputeConstitutionalAmendments.Amendment)
          (accessMenu : Finset (Finset (Fin 3) × Finset (Fin 3)))
          (r : RuleSpace (Fin 3))
          (a₁ a₂ : ComputeConstitutionalAmendments.Amendment),
        a₁ ∈ menu → a₂ ∈ menu →
          ComputeConstitutionalAmendments.applyAmendment r.1 a₁
              = c₁ →
            ComputeConstitutionalAmendments.applyAmendment r.1 a₂
                = c₂ →
              (∀ a ∈ menu,
                ComputeConstitutionalAmendments.applyAmendment r.1 a
                    = c₁ ∨
                  ComputeConstitutionalAmendments.applyAmendment
                      r.1 a = c₂) →
                (∀ U : Finset (Fin 3),
                  ComputeConstitutionalAmendments.Amends w r.1 a₁ U) →
                  (∀ U : Finset (Fin 3),
                    ComputeConstitutionalAmendments.Amends w r.1
                      a₂ U) →
                    (c₁, r.2) ∈ governanceBR menu accessMenu w r ∧
                    (c₂, r.2) ∈ governanceBR menu accessMenu w r ∧
                    (midpointConstitution c₁ c₂, r.2)
                      ∉ governanceBR menu accessMenu w r) := by
  have htot : VotingPower.weight ![2, 2, 3] Finset.univ = 7 := by
    norm_num [VotingPower.weight, Fin.sum_univ_three]
  have hS : VotingPower.weight ![2, 2, 3] {2} = 3 := by
    norm_num [VotingPower.weight]
  have hT : VotingPower.weight ![2, 2, 3] {0, 1} = 4 := by
    norm_num [VotingPower.weight, Finset.sum_pair]
  have hmid : (midpointConstitution ⟨0, 1 / 3, 2 / 3, 1, 0, 1, 0, 0⟩
        ⟨0, 2 / 3, 2 / 3, 1, 0, 1, 0, 0⟩).quota = 1 / 2 := by
    norm_num [midpointConstitution]
  refine ⟨⟨0, 1 / 3, 2 / 3, 1, 0, 1, 0, 0⟩,
    ⟨0, 2 / 3, 2 / 3, 1, 0, 1, 0, 0⟩, ![2, 2, 3], {2}, {0, 1},
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold VotingPower.Decisive
    show (1 / 3 : ℝ) * VotingPower.weight ![2, 2, 3] Finset.univ
      < VotingPower.weight ![2, 2, 3] {2}
    rw [htot, hS]
    norm_num
  · intro hdec
    unfold VotingPower.Decisive at hdec
    rw [hmid, htot, hS] at hdec
    norm_num at hdec
  · unfold VotingPower.Decisive
    rw [hmid, htot, hT]
    norm_num
  · intro hdec
    unfold VotingPower.Decisive at hdec
    change (2 / 3 : ℝ) * VotingPower.weight ![2, 2, 3] Finset.univ
      < VotingPower.weight ![2, 2, 3] {0, 1} at hdec
    rw [htot, hT] at hdec
    norm_num at hdec
  · intro menu accessMenu r a₁ a₂ ha₁ ha₂ h₁ h₂ hmenu hAmends₁
      hAmends₂
    refine ⟨Or.inl ⟨a₁, ha₁, ∅, hAmends₁ ∅, by rw [h₁]⟩,
      Or.inl ⟨a₂, ha₂, ∅, hAmends₂ ∅, by rw [h₂]⟩, ?_⟩
    intro hmem
    unfold governanceBR at hmem
    rcases hmem with ⟨a, ha, U, -, hEq⟩ | ⟨p, -, U, -, hEq⟩
    · have hquota :
          (midpointConstitution ⟨0, 1 / 3, 2 / 3, 1, 0, 1, 0, 0⟩
              ⟨0, 2 / 3, 2 / 3, 1, 0, 1, 0, 0⟩).quota
            = (ComputeConstitutionalAmendments.applyAmendment
                r.1 a).quota :=
        congrArg
          ComputeConstitutionalAmendments.Constitution.quota
          (congrArg Prod.fst hEq)
      rcases hmenu a ha with h | h
      · rw [h, hmid] at hquota
        exact (by norm_num : (1 / 2 : ℝ) ≠ 1 / 3) hquota
      · rw [h, hmid] at hquota
        exact (by norm_num : (1 / 2 : ℝ) ≠ 2 / 3) hquota
    · have hversion : r.2.version
          = (ComputeParticipationAccessGovernance.applyAccess r.2
              p.1 p.2).version :=
        congrArg
          ComputeParticipationAccessGovernance.AccessRegime.version
          (congrArg Prod.snd hEq)
      have hsucc : r.2.version = r.2.version + 1 := hversion
      omega

#print axioms ContractGovernanceCorrespondence.no_fake_convexity

/-- **NEGATIVE: governance is not continuous in weights.** For
every `ε > 0` there are weight vectors within `ε` of each other at
which the same coalition amends and does not amend, at the same
constitution and amendment. Rule choice has no continuous
selection in weights; arbitrarily small share movements flip
constitutional outcomes. This and `no_fake_convexity` are why
Stage 1244 fixes the constitution within the horizon. -/
theorem governance_not_continuous :
    ∀ ε : ℝ, 0 < ε → ∃ (w w' : Fin 2 → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (a : ComputeConstitutionalAmendments.Amendment),
      (∀ i, |w i - w' i| < ε) ∧
      ComputeConstitutionalAmendments.Amends w c a {0} ∧
      ¬ ComputeConstitutionalAmendments.Amends w' c a {0} := by
  intro ε hε
  refine ⟨![1 / 2 + ε / 4, 1 / 2 - ε / 4],
    ![1 / 2 - ε / 4, 1 / 2 + ε / 4],
    ⟨0, 1 / 2, 1 / 2, 1, 0, 1, 0, 0⟩,
    ⟨fun c => c, 0, false⟩, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · show |(1 / 2 + ε / 4 : ℝ) - (1 / 2 - ε / 4)| < ε
      rw [show (1 / 2 + ε / 4 : ℝ) - (1 / 2 - ε / 4) = ε / 2 by
        ring, abs_of_pos (by linarith)]
      linarith
    · show |(1 / 2 - ε / 4 : ℝ) - (1 / 2 + ε / 4)| < ε
      rw [show (1 / 2 - ε / 4 : ℝ) - (1 / 2 + ε / 4) = -(ε / 2) by
        ring, abs_neg, abs_of_pos (by linarith)]
      linarith
  · show VotingPower.Decisive ![1 / 2 + ε / 4, 1 / 2 - ε / 4]
      (1 / 2) {0}
    unfold VotingPower.Decisive VotingPower.weight
    simp only [Fin.sum_univ_two, Finset.sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · intro h
    have h' : VotingPower.Decisive ![1 / 2 - ε / 4, 1 / 2 + ε / 4]
        (1 / 2) {0} := h
    unfold VotingPower.Decisive VotingPower.weight at h'
    simp only [Fin.sum_univ_two, Finset.sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one]
      at h'
    linarith

#print axioms ContractGovernanceCorrespondence.governance_not_continuous

end ContractGovernanceCorrespondence
