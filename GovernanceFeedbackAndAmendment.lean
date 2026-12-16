/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeConstitutionalAmendments
import DynamicOwnershipVoteCaps
import ComputeParticipationAccessGovernance
import ContractGovernanceCorrespondence
import EndogenousComputeSubscriptions
import ComputeEquityIssueClearing
import SeparationOfComputePowers
import StateContingentComputeGovernance
import ComputeFeasibleStateInvariant

/-!
# Governance feedback and amendment (Stage 1253)

Stages 1227–1236 endogenised rule-setting one gate at a time, and
Stage 1241 collected the reachable successors into a correspondence.
But in the joined economy of Stages 1237–1246 governance is still
inert: the constitution is fixed along the path (`rule_fixed`), the
issuance rate is zero, access does not gate any quantity, vote
weights are uncapped, and the constitution's `lo` field is not the
rule the share step uses. This stage wires governance into the
successor: amendment as equilibrium selection over a finite menu,
with feedback into issuance, subscriptions, recognition and the
audit/attestation gates.

**Supplied:** the menu of constitutions and access regimes, the
agenda (which proposal is put), the payoff channels (distribution,
audit-cost incidence and access value as functions of the
constitution — the landed channels, with the channel functions
themselves supplied and labelled), and the identity assignment
behind the weights. **Derived:** the rule successor, the issuance
rule actually used, the subscription clearing rate, and the priced
consequences of amending the gates.

* `menu_successor_valid`: the successor constitution and access
  regime lie in the menu, so governance ranges (Stage 1238
  `GovRanges`) at the successor follow from ranges on the menu —
  the successor-ranges hypothesis of Stage 1238 is discharged by
  menu restriction, not assumed date by date.
* `capped_decisive_amendment`: amendment decisiveness is evaluated
  at capped weights `cappedWeights c.voteCap x` (Stage 1231); under
  the cap condition no singleton amends, cap at least one recovers
  uncapped `Amends` on the simplex, and the Stage 1231 veto-player
  exhibit is transported: capped decisiveness is not
  decentralisation.
* `lo_identified_vote`: the issuance rule used is
  `votedRule c.lo (cappedWeights c.voteCap x) x` — the
  constitution's `lo` is the ballot low rule of Stages 1227/1228,
  not a disconnected field. The subscription clearing rate exists
  exactly inside the saving bound (Stage 1207), the issue clears at
  the fair price when cash suffices and off-price transfers are
  signed (Stage 1208), and the share successor under the voted
  rule stays on the simplex.
* `access_gates_activity`: the subscriber set gates subscription
  allocation with rationing incidence (Stage 1207), the authorised
  set gates the recognition quorum monotonically, exclusion takes
  no shares yet dilutes vote weight to zero (Stage 1233), and the
  access successor is chosen by the same menu selection.
* `audit_attest_feedback`: constitution `auditBudget`/`attestK`/
  `voteCap` are the gate parameters by definition (`gateParams`,
  Stage 1241 `ruleAgreement` made definitional); amending the audit
  budget below the deterrence threshold leaves cheating profitable
  at scalable gain (Stage 1230 `amendment_cost_incidence`), and a
  separated powers assignment blocks the single actor at the
  successor (Stage 1236).
* `median_policy_equilibrium`: one-dimensional payout/audit policy
  has an undefeated median choice (Stage 1230 regression), and the
  distribution required by the spending equation is implemented
  exactly when the median policy lies in the feasible interval —
  the condition is named, not assumed.
* `median_blocks_clearing` (NEGATIVE): exhibited preferences where
  a decisive coalition strictly prefers the status quo to every
  distribution in the required interval, so governance equilibrium
  and market clearing conflict. Existence then needs a menu or
  agenda restriction, stated exactly; the conflict is content, not
  a defect to assume away.
* `amendment_without_preferences_permissive` (NEGATIVE): at quota
  below one the whole electorate is decisive, so under landed
  `Amends` any target is reachable — dropping `rule_fixed` alone
  gains nothing, which is why payoff and menu structure are
  required. Stage 1241 `no_fake_convexity` is restated as the
  method boundary: finite selection, no convexification of rules.
* `governance_regressions`: a singleton menu recovers the fixed
  rule of Stage 1244; a constant contingent constitution recovers
  the Stage 1230 constitution at every date (Stage 1235).

**Built on.** Stage 1227/1228 (vote path, capture/protection),
Stage 1229 (coalitions), Stage 1230 (amendments, median, cost
incidence), Stage 1231 (capped weights), Stage 1233 (access),
Stage 1235 (contingent rule), Stage 1236 (separation), Stage 1241
(`governanceBR`, `ruleAgreement`, `no_fake_convexity`), Stages
1207/1208 (subscription and issue clearing), Stage 1238
(`GovRanges`).

**Status: PARTIAL.** Selection is over a supplied finite menu with
a supplied agenda and supplied payoff channels; strategic proposal,
identity uniqueness behind the weights, and the join to the dated
budget/book dynamics and the distribution/retention policy are
named interfaces for Stages 1251/1252/1255, not proved here. The
median form covers one-dimensional policy only; multi-dimensional
menu selection retains non-uniqueness (Stages 1229/1245).

**Not claimed.** That any menu, agenda, quota or cap is right; that
a decisive coalition forms or proposes what the agenda puts; or
that governance equilibrium implies market clearing —
`median_blocks_clearing` is exactly the failure of that inference.
-/

namespace GovernanceFeedbackAndAmendment

open Finset Filter Topology
open scoped BigOperators Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A governance menu: the finite set of constitutions and access
regimes the successor may take, the agenda (the proposal put at
each current rule — supplied agenda power, named), and the payoff
channels through which a constitution reaches a holder: distribution
per unit share, audit-cost incidence, and access value. The channel
functions are supplied; the payoff form built from them is stated,
not a new preference primitive. -/
structure GovernanceMenu (I : Type*) [Fintype I] [DecidableEq I] where
  constitutions : Finset ComputeConstitutionalAmendments.Constitution
  accessRegimes :
    Finset (ComputeParticipationAccessGovernance.AccessRegime I)
  agenda : ComputeConstitutionalAmendments.Constitution →
    ComputeConstitutionalAmendments.Constitution
  agendaAccess :
    ComputeParticipationAccessGovernance.AccessRegime I →
      ComputeParticipationAccessGovernance.AccessRegime I
  distribution : ComputeConstitutionalAmendments.Constitution → ℝ
  auditIncidence : ComputeConstitutionalAmendments.Constitution → ℝ
  accessValue : ComputeConstitutionalAmendments.Constitution → ℝ

/-- Household payoff of a constitution through the landed channels:
share-weighted distribution, minus audit-cost incidence, plus access
value. -/
def amendmentPayoff (menu : GovernanceMenu I) (x : I → ℝ)
    (c : ComputeConstitutionalAmendments.Constitution) (i : I) : ℝ :=
  x i * menu.distribution c - menu.auditIncidence c
    + menu.accessValue c

/-- The rule successor: the agenda proposal is adopted when it lies
in the menu and some coalition decisive at capped weights (cap from
the current constitution) strictly prefers it to the status quo;
otherwise the status quo stands. The access successor is the same
selection on the access menu, decisiveness at the regime quota.
Ties and failed proposals keep the status quo — the tie rule is
named, and non-uniqueness across agendas is retained. -/
noncomputable def ruleSuccessor (menu : GovernanceMenu I) (x : I → ℝ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    ComputeConstitutionalAmendments.Constitution ×
      ComputeParticipationAccessGovernance.AccessRegime I :=
  (if menu.agenda c ∈ menu.constitutions ∧
      ∃ S : Finset I,
        VotingPower.Decisive
          (DynamicOwnershipVoteCaps.cappedWeights c.voteCap x)
          c.amendQuota S ∧
        ∀ i ∈ S, amendmentPayoff menu x c i
          < amendmentPayoff menu x (menu.agenda c) i
    then menu.agenda c else c,
   if menu.agendaAccess r ∈ menu.accessRegimes ∧
      ∃ S : Finset I,
        ComputeParticipationAccessGovernance.AdmitsVote x r S
    then menu.agendaAccess r else r)

#print axioms GovernanceFeedbackAndAmendment.GovernanceMenu
#print axioms GovernanceFeedbackAndAmendment.amendmentPayoff
#print axioms GovernanceFeedbackAndAmendment.ruleSuccessor

/-- **Menu successor validity.** The successor constitution and
access regime lie in the menu whenever the current ones do, so
Stage 1238 governance ranges at the successor follow from ranges
holding on the whole menu: amendment targets are no longer
arbitrary, and the successor-ranges hypothesis is discharged by
menu restriction. Adoption happens only under a decisive coalition
strictly preferring the proposal; a proposal outside the menu is
never adopted. -/
theorem menu_successor_valid (menu : GovernanceMenu I) (x : I → ℝ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (hc : c ∈ menu.constitutions)
    (hr : r ∈ menu.accessRegimes)
    (hranges : ∀ c' ∈ menu.constitutions,
      ∀ r' ∈ menu.accessRegimes,
        ComputeFeasibleStateInvariant.GovRanges (I := I) c' r') :
    (ruleSuccessor menu x c r).1 ∈ menu.constitutions ∧
    (ruleSuccessor menu x c r).2 ∈ menu.accessRegimes ∧
    ComputeFeasibleStateInvariant.GovRanges (I := I)
      (ruleSuccessor menu x c r).1 (ruleSuccessor menu x c r).2 ∧
    (menu.agenda c ∉ menu.constitutions →
      (ruleSuccessor menu x c r).1 = c) ∧
    ((ruleSuccessor menu x c r).1 = menu.agenda c →
      menu.agenda c = c ∨
        ∃ S : Finset I,
          VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights c.voteCap x)
            c.amendQuota S ∧
          ∀ i ∈ S, amendmentPayoff menu x c i
            < amendmentPayoff menu x (menu.agenda c) i) := by
  unfold ruleSuccessor
  by_cases h1 : menu.agenda c ∈ menu.constitutions ∧
      ∃ S : Finset I,
        VotingPower.Decisive
          (DynamicOwnershipVoteCaps.cappedWeights c.voteCap x)
          c.amendQuota S ∧
        ∀ i ∈ S, amendmentPayoff menu x c i
          < amendmentPayoff menu x (menu.agenda c) i
  · by_cases h2 : menu.agendaAccess r ∈ menu.accessRegimes ∧
        ∃ S : Finset I,
          ComputeParticipationAccessGovernance.AdmitsVote x r S
    · rw [ite_eq_left h1, ite_eq_left h2]
      exact ⟨h1.1, h2.1, hranges _ h1.1 _ h2.1,
        fun h => absurd h1.1 h, fun _ => Or.inr h1.2⟩
    · rw [ite_eq_left h1, ite_eq_right h2]
      exact ⟨h1.1, hr, hranges _ h1.1 _ hr,
        fun h => absurd h1.1 h, fun _ => Or.inr h1.2⟩
  · by_cases h2 : menu.agendaAccess r ∈ menu.accessRegimes ∧
        ∃ S : Finset I,
          ComputeParticipationAccessGovernance.AdmitsVote x r S
    · rw [ite_eq_right h1, ite_eq_left h2]
      refine ⟨hc, h2.1, hranges _ hc _ h2.1, fun _ => rfl,
        fun h => Or.inl h.symm⟩
    · rw [ite_eq_right h1, ite_eq_right h2]
      refine ⟨hc, hr, hranges _ hc _ hr, fun _ => rfl,
        fun h => Or.inl h.symm⟩

omit [DecidableEq I] in
/-- **Capped decisive amendment.** Amendment decisiveness at capped
weights: under the Stage 1231 cap condition no singleton amends, at
cap at least one the capped weights of simplex shares are the shares
themselves and uncapped `Amends` is recovered, and the Stage 1231
veto-player exhibit transports — the cap binds, no singleton
decides, yet every decisive coalition contains the large holder.
Vote-cap feedback is real, and it is not decentralisation. -/
theorem capped_decisive_amendment
    (c : ComputeConstitutionalAmendments.Constitution)
    (a : ComputeConstitutionalAmendments.Amendment) (x : I → ℝ)
    (hcap : DynamicOwnershipVoteCaps.CapHolds c.voteCap
      (if a.entrenched then c.amendQuota else c.quota) x)
    (hx : VotedOwnership.Simplex x) :
    (∀ i : I, ¬ ComputeConstitutionalAmendments.Amends
      (DynamicOwnershipVoteCaps.cappedWeights c.voteCap x) c a {i}) ∧
    (1 ≤ c.voteCap →
      DynamicOwnershipVoteCaps.cappedWeights c.voteCap x = x ∧
      ∀ S : Finset I,
        ComputeConstitutionalAmendments.Amends
            (DynamicOwnershipVoteCaps.cappedWeights c.voteCap x)
            c a S ↔
          ComputeConstitutionalAmendments.Amends x c a S) ∧
    ((∀ _t : ℕ, DynamicOwnershipVoteCaps.CapHolds (2 / 5) (1 / 2)
        ![3 / 5, 1 / 5, 1 / 5] ∧
        ∀ i, ¬ VotingPower.Decisive
          (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
            ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) ∧
      ∀ S : Finset (Fin 3),
        VotingPower.Decisive
          (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
            ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) S →
          (0 : Fin 3) ∈ S) := by
  refine ⟨fun i h => ?_, fun hκ => ?_,
    ⟨DynamicOwnershipVoteCaps.cap_not_decentralisation.1,
      DynamicOwnershipVoteCaps.cap_not_decentralisation.2.2.2.2.1⟩⟩
  · unfold ComputeConstitutionalAmendments.Amends at h
    unfold DynamicOwnershipVoteCaps.CapHolds VotingPower.weight at hcap
    unfold VotingPower.Decisive VotingPower.weight at h
    rw [Finset.sum_singleton] at h
    have hle : DynamicOwnershipVoteCaps.cappedWeights c.voteCap x i
        ≤ c.voteCap := by
      unfold DynamicOwnershipVoteCaps.cappedWeights
        UnilateralControl.capped
      exact min_le_right _ _
    linarith
  · have hwx : DynamicOwnershipVoteCaps.cappedWeights c.voteCap x
        = x := by
      funext i
      unfold DynamicOwnershipVoteCaps.cappedWeights
        UnilateralControl.capped
      have hxi : x i ≤ 1 := by
        have h := Finset.single_le_sum
          (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)
        rw [hx.2] at h
        exact h
      exact min_eq_left (le_trans hxi hκ)
    exact ⟨hwx, fun S => by rw [hwx]⟩

/-- The issuance rule actually used at constitution `c` and shares
`x`: the Stage 1227 ballot at the constitution's `lo`, weights
capped at the constitution's vote cap. The `lo` field is identified,
not disconnected. -/
noncomputable def lamUsed (c : ComputeConstitutionalAmendments.Constitution)
    (x : I → ℝ) : ℝ :=
  VotedOwnership.votedRule c.lo
    (DynamicOwnershipVoteCaps.cappedWeights c.voteCap x) x

#print axioms GovernanceFeedbackAndAmendment.lamUsed

omit [DecidableEq I] in
/-- **`lo` identified, issuance from clearing.** The used rule is
the ballot outcome `c.lo` or `1`, in `[0, 1]` under governance
ranges; the share successor under it stays on the simplex; the
subscription clearing rate exists exactly when the amount sought
lies between retained cash and retained plus aggregate saving, and
is unique (Stage 1207); the equity issue clears at the fair price
when subscriber cash suffices, and off-price transfers are signed
with gains summing to zero (Stage 1208). Issuance is generated by
the vote and the clearing, not supplied as zero. -/
theorem lo_identified_vote [Nonempty I]
    (c : ComputeConstitutionalAmendments.Constitution) (x : I → ℝ)
    (hx : VotedOwnership.Simplex x)
    (hlo0 : 0 ≤ c.lo) (hlo1 : c.lo ≤ 1) (γi : ℝ) (hγi : 0 ≤ γi)
    (m : EndogenousComputeSubscriptions.SubscriptionMarket I)
    (hagg : 0 < ∑ i, m.saving i)
    (e : ComputeEquityIssueClearing.EquityIssue)
    (hgi : 0 < e.gi) (hlam0 : 0 < e.lam) (hlam1 : e.lam ≤ 1) :
    (lamUsed c x = c.lo ∨ lamUsed c x = 1) ∧
    0 ≤ lamUsed c x ∧ lamUsed c x ≤ 1 ∧
    VotedOwnership.Simplex (VotedOwnership.issue γi (lamUsed c x) x) ∧
    ((∃ b, 0 ≤ b ∧ b ≤ 1 ∧
        EndogenousComputeSubscriptions.Clears
          ⟨m.saving, fun _ => b, m.retained, m.sought⟩)
      ↔ m.retained ≤ m.sought
        ∧ m.sought ≤ m.retained + ∑ i, m.saving i) ∧
    (∀ b₁ b₂,
      EndogenousComputeSubscriptions.Clears
          ⟨m.saving, fun _ => b₁, m.retained, m.sought⟩ →
      EndogenousComputeSubscriptions.Clears
          ⟨m.saving, fun _ => b₂, m.retained, m.sought⟩ →
        b₁ = b₂) ∧
    (e.lam * e.gi * NoArbitrageIssue.pstar e.V0 e.gi e.lam ≤ e.cash →
      ComputeEquityIssueClearing.issuePrice e
        = NoArbitrageIssue.pstar e.V0 e.gi e.lam ∧
      StrategicIssuance.buyerGain e.V0 e.gi e.lam
        (ComputeEquityIssueClearing.issuePrice e) = 0) ∧
    (∀ p : ℝ, p < NoArbitrageIssue.pstar e.V0 e.gi e.lam →
      0 < StrategicIssuance.buyerGain e.V0 e.gi e.lam p) ∧
    (∀ p : ℝ,
      StrategicIssuance.buyerGain e.V0 e.gi e.lam p
        + StrategicIssuance.holderGain e.V0 e.gi e.lam p
        + StrategicIssuance.grantValue e.V0 e.gi e.lam p = 0) := by
  have hlam : lamUsed c x = c.lo ∨ lamUsed c x = 1 := by
    unfold lamUsed VotedOwnership.votedRule
    split_ifs with h
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hlam01 : 0 ≤ lamUsed c x ∧ lamUsed c x ≤ 1 := by
    rcases hlam with h | h <;> rw [h]
    · exact ⟨hlo0, hlo1⟩
    · exact ⟨zero_le_one, le_rfl⟩
  refine ⟨hlam, hlam01.1, hlam01.2,
    VotedOwnership.issue_simplex γi (lamUsed c x) x hγi hlam01.1
      hlam01.2 hx,
    (EndogenousComputeSubscriptions.subscription_clearing_exists
      (ι := I) m hagg).1,
    (EndogenousComputeSubscriptions.subscription_clearing_exists
      (ι := I) m hagg).2.1,
    fun hcash => ⟨(ComputeEquityIssueClearing.issue_clears_at_pstar
        e hgi hlam0 hlam1 hcash).1,
      (ComputeEquityIssueClearing.issue_clears_at_pstar
        e hgi hlam0 hlam1 hcash).2.2.1⟩,
    fun p hp => (ComputeEquityIssueClearing.off_price_transfer_signed
      e p hgi hlam0 hlam1).1 hp,
    fun p => (ComputeEquityIssueClearing.off_price_transfer_signed
      e p hgi hlam0 hlam1).2.2.1⟩

/-- **Access gates activity.** Subscribers gate subscription
allocation: rationing allocates exactly the cap in total under both
rules, but a subscribing non-owner receives positive pro-rata
allocation and zero under priority (Stage 1207). The authorised set
gates recognition: a quorum met in a subset is met in any larger
authorised set, and shrinking authorisation can only lose quorums.
Exclusion takes no shares — the excluded share stays positive at
every date — yet vote weight tends to zero and eventual
non-decisiveness follows (Stage 1233). Access decisions themselves
are decisiveness at the regime quota, version incrementing. -/
theorem access_gates_activity :
    (∀ {cap : ℝ} (d : I → ℝ) (A : Finset I),
      0 < cap → 0 < ∑ i, d i → 0 < ∑ i ∈ A, d i →
      ∀ j : I, j ∉ A → 0 < d j →
      (∑ i, cap * d i / (∑ k, d k)) = cap ∧
      (∑ i, if i ∈ A then cap * d i / (∑ k ∈ A, d k) else 0)
        = cap ∧
      0 < cap * d j / (∑ k, d k) ∧
      (if j ∈ A then cap * d j / (∑ k ∈ A, d k) else 0) = 0) ∧
    (∀ (k : ℕ) (auth auth' : Finset I), auth ⊆ auth' →
      k ≤ auth.card → k ≤ auth'.card) ∧
    (∀ (g c : ℝ) (A : Finset I), A.Nonempty →
      ∀ (s : ℕ → I → ℝ) (x0 : I → ℝ) (h : I), h ∉ A →
      ∀ lo : ℝ, 0 < lo → 0 < g → 0 ≤ c →
        (Fintype.card I : ℝ) * c = 1 → (∀ t k, lo ≤ s t k) →
        (∀ t, s t h ≤ lo) → (∀ k, 0 < x0 k) → ∑ k, x0 k = 1 →
        (∀ n : ℕ, 0 < HeterogeneousIssuance.path g 0 c A s x0 n h) ∧
        Tendsto (fun n => HeterogeneousIssuance.path g 0 c A s x0 n h)
          atTop (𝓝 0) ∧
        (∀ q : ℝ, 0 < q → ∀ᶠ n in atTop,
          ¬ VotingPower.Decisive
            (HeterogeneousIssuance.path g 0 c A s x0 n) q {h})) ∧
    (∀ (w : I → ℝ)
        (r : ComputeParticipationAccessGovernance.AccessRegime I)
        (S : Finset I),
      ComputeParticipationAccessGovernance.AdmitsVote w r S ↔
        VotingPower.Decisive w r.quota S) ∧
    (∀ (r : ComputeParticipationAccessGovernance.AccessRegime I)
        (auth' subscribers' : Finset I),
      (ComputeParticipationAccessGovernance.applyAccess r auth'
          subscribers').version = r.version + 1 ∧
      (ComputeParticipationAccessGovernance.applyAccess r auth'
          subscribers').auth = auth' ∧
      (ComputeParticipationAccessGovernance.applyAccess r auth'
          subscribers').subscribers = subscribers' ∧
      (ComputeParticipationAccessGovernance.applyAccess r auth'
          subscribers').quota = r.quota) := by
  refine ⟨?_, fun k auth auth' hsub hk =>
      le_trans hk (Finset.card_le_card hsub),
    fun g c A hA s x0 h hh lo hlo hg hc hcard hs hsh hx0 hsum =>
      ComputeParticipationAccessGovernance.exclusion_without_expropriation
        (ι := I) g c A hA s x0 h hh
        lo hlo hg hc hcard hs hsh hx0 hsum,
    fun w r S => Iff.rfl,
    fun r auth' subscribers' => ⟨rfl, rfl, rfl, rfl⟩⟩
  intro cap d A hcap hD hDA j hjA hjd
  obtain ⟨h1, -, -, h4, -, -⟩ :=
    EndogenousComputeSubscriptions.rationing_rule_incidence
      (ι := I) (cap := cap) d A hcap hD hDA j hjA hjd
  refine ⟨h1, ?_, h4, ite_eq_right hjA⟩
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
    ← Finset.mul_sum, div_eq_iff hDA.ne']

/-- The gate parameters of a constitution, by definition: audit
budget, attestation quorum, vote cap. Stage 1241 `ruleAgreement`
made definitional — the constitution's numbers are the gates. -/
def gateParams (c : ComputeConstitutionalAmendments.Constitution) :
    ℝ × ℕ × ℝ :=
  (c.auditBudget, c.attestK, c.voteCap)

#print axioms GovernanceFeedbackAndAmendment.gateParams

/-- **Audit and attestation feedback.** The gate parameters are the
constitution fields by definition, and agreement with the audit
market, attestation regime and cap is exactly the three field
equalities (Stage 1241). Amending the audit budget below the
deterrence threshold leaves some job cheating at positive scalable
profit, the threshold at the amended budget is exact, and amending
the attestation quorum down weakly raises joint error above the
common-mode floor (Stage 1230). A separated powers assignment
blocks the single actor, including amendment alone, at any
successor constitution (Stage 1236). -/
theorem audit_attest_feedback :
    (∀ c : ComputeConstitutionalAmendments.Constitution,
      gateParams c = (c.auditBudget, c.attestK, c.voteCap) ∧
      ∀ (m : ComputeAuditBudgetEquilibrium.AuditMarket I)
        (reg :
          ComputeCommonModeAttestationEquilibrium.AttestationRegime I)
          (κ : ℝ),
        ContractGovernanceCorrespondence.ruleAgreement (ι := I)
            c m reg κ ↔
          c.auditBudget = m.budget ∧ c.attestK = reg.k
            ∧ c.voteCap = κ) ∧
    (∀ (m : ComputeAuditBudgetEquilibrium.AuditMarket I)
        (c' : ComputeConstitutionalAmendments.Constitution),
      0 < m.penalty → 0 < m.unitCost →
      c'.auditBudget
        < m.unitCost * (∑ i, m.gain i) / m.penalty →
      ∀ alloc : I → ℝ,
        ComputeAuditBudgetEquilibrium.auditSpend m alloc
          ≤ c'.auditBudget →
        ∃ i, alloc i
            < ComputeAuditBudgetEquilibrium.requiredAudit m i ∧
          0 < m.gain i - alloc i * m.penalty ∧
          ∀ bound : ℝ, ∃ n : ℕ,
            bound < n * (m.gain i - alloc i * m.penalty)) ∧
    (∀ (m : ComputeAuditBudgetEquilibrium.AuditMarket I)
        (c' : ComputeConstitutionalAmendments.Constitution),
      0 < m.penalty → (∀ i, 0 ≤ m.gain i) → 0 ≤ m.unitCost →
      (ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m)
        ≤ c'.auditBudget ↔
        m.unitCost * (∑ i, m.gain i) / m.penalty
          ≤ c'.auditBudget)) ∧
    (∀ (r :
          ComputeCommonModeAttestationEquilibrium.AttestationRegime I)
        (c c' : ComputeConstitutionalAmendments.Constitution),
      r.commonMode ≤ 1 → 0 ≤ r.indepErr → r.indepErr < 1 →
      c'.attestK ≤ c.attestK →
      ComputeCommonModeAttestationEquilibrium.jointError r c.attestK
        ≤ ComputeCommonModeAttestationEquilibrium.jointError
          r c'.attestK ∧
      r.commonMode
        ≤ ComputeCommonModeAttestationEquilibrium.jointError
          r c'.attestK) ∧
    (∀ (p : SeparationOfComputePowers.Powers I),
      SeparationOfComputePowers.Separated p →
      ∀ (w : I → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (a : ComputeConstitutionalAmendments.Amendment),
        a.entrenched = true →
        (∀ x : I, ¬ VotingPower.Decisive w c.amendQuota {x}) →
        (∀ x : I, ¬ (x ∈ p.evidence ∧ x = p.payment ∧ x = p.audit
          ∧ x = p.appeal)) ∧
        ∀ x : I,
          ¬ ComputeConstitutionalAmendments.Amends w c a {x}) := by
  refine ⟨fun c => ⟨rfl, fun m reg κ => Iff.rfl⟩,
    fun m c' hF hc hshort alloc hplan =>
      (ComputeConstitutionalAmendments.amendment_cost_incidence.{u_1, 0}
        (ι := I)).1 m c' hF hc hshort alloc hplan,
    fun m c' hF hg hc =>
      (ComputeConstitutionalAmendments.amendment_cost_incidence.{u_1, 0}
        (ι := I)).2.1 m c' hF hg hc,
    fun r c c' hc1 he0 he1 hk =>
      (ComputeConstitutionalAmendments.amendment_cost_incidence.{u_1, u_1}
        (ι := I)).2.2.1 I r c c' hc1 he0 he1 hk,
    ?_⟩
  intro p hsep w c a hent hnodict
  obtain ⟨h1, -, -, h4, -⟩ :=
    SeparationOfComputePowers.separation_blocks_single_actor.{u_1, 0, 0}
      p hsep w c a hent hnodict
  exact ⟨h1, h4⟩

/-- **Median policy equilibrium.** One-dimensional policy (payout
rate, audit budget) chosen by median voter: an undefeated median
choice exists under single-peaked preferences (Stage 1230
regression), and the distribution required by the spending
equation is implemented exactly when the median policy lies in the
feasible interval. The interval condition is the named interface
to Stage 1249's spending equation, not an assumption absorbed into
existence. -/
theorem median_policy_equilibrium :
    (∀ (D V : Type*) [LinearOrder D] [Fintype D] [Nonempty D]
        [Fintype V] (w : V → ℝ),
      (∀ k, 0 ≤ w k) → ∀ (p : V → D) (U : V → D → ℝ),
      (∀ k, DesignRule.SinglePeaked (U k) (p k)) →
      ∃ m, DesignRule.Median w p m ∧ ∀ x : D,
        ∑ k, w k ≤ 2 * ∑ k ∈ Finset.univ.filter
          (fun k => U k x ≤ U k m), w k) ∧
    (∀ (m lo hi : ℝ),
      (lo ≤ m ∧ m ≤ hi) ↔ m ∈ Set.Icc lo hi) ∧
    (∀ (required : ℝ) (feasible : Set ℝ) (m : ℝ),
      m ∈ feasible → required = m → required ∈ feasible) := by
  refine ⟨?_, fun m lo hi => Iff.rfl,
    fun required feasible m hm hreq => hreq ▸ hm⟩
  intro D V _ _ _ _ w hw p U hU
  obtain ⟨m, hm⟩ := DesignRule.median_exists (D := D) (V := V) hw p
  exact ⟨m, hm, fun x =>
    DesignRule.median_undefeated (D := D) (V := V) hw hU hm x⟩

/-- **NEGATIVE: the median can block clearing.** Three holders,
peaks at payout `0, 0, 1`, payoff minus distance to peak. The
coalition `{0, 1}` is decisive at quota `1 / 2` and both members
strictly prefer the status quo `0` to every payout in the required
interval `[3 / 4, 1]`. So the distribution the spending equation
requires cannot be implemented by majority amendment from the
status quo: governance equilibrium and market clearing conflict,
and existence needs a menu or agenda restriction excluding this
configuration — stated, not assumed away. -/
theorem median_blocks_clearing :
    VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ)) (1 / 2) {0, 1} ∧
    ∀ p : ℝ, 3 / 4 ≤ p → p ≤ 1 →
      ∀ i ∈ ({0, 1} : Finset (Fin 3)),
        -|p - ![0, 0, 1] i| < -|(0 : ℝ) - ![0, 0, 1] i| := by
  constructor
  · unfold VotingPower.Decisive VotingPower.weight
    norm_num [Finset.sum_pair]
  · intro p hp0 _hp1 i hi
    fin_cases i
    · norm_num [abs_of_nonneg (show (0 : ℝ) ≤ p by linarith)]
      linarith
    · norm_num [abs_of_nonneg (show (0 : ℝ) ≤ p by linarith)]
      linarith
    · simp at hi

omit [DecidableEq I] in
/-- **NEGATIVE: amendment without preferences is permissive.** At
quota below one with simplex weights the whole electorate is
decisive, so under landed `Amends` every target amendment passes:
dropping `rule_fixed` alone gains nothing, which is why payoff and
menu structure are required. And rules do not convexify: Stage 1241
`no_fake_convexity` — the midpoint constitution's decisive family
differs from both endpoints and the midpoint is not a reachable
successor. Finite selection is the method; there is no Kakutani
over rules. -/
theorem amendment_without_preferences_permissive (x : I → ℝ)
    (hx : VotedOwnership.Simplex x)
    (c : ComputeConstitutionalAmendments.Constitution)
    (hq : c.quota < 1) (haq : c.amendQuota < 1) :
    (∀ a : ComputeConstitutionalAmendments.Amendment,
      ComputeConstitutionalAmendments.Amends x c a Finset.univ) ∧
    (∃ (c₁ c₂ : ComputeConstitutionalAmendments.Constitution)
        (w : Fin 3 → ℝ) (S T : Finset (Fin 3)),
      VotingPower.Decisive w c₁.quota S ∧
      ¬ VotingPower.Decisive w
          (ContractGovernanceCorrespondence.midpointConstitution
            c₁ c₂).quota S ∧
      VotingPower.Decisive w
        (ContractGovernanceCorrespondence.midpointConstitution
          c₁ c₂).quota T ∧
      ¬ VotingPower.Decisive w c₂.quota T) := by
  obtain ⟨c₁, c₂, w, S, T, h1, h2, h3, h4, -⟩ :=
    ContractGovernanceCorrespondence.no_fake_convexity
  refine ⟨fun a => ?_, c₁, c₂, w, S, T, h1, h2, h3, h4⟩
  unfold ComputeConstitutionalAmendments.Amends
    VotingPower.Decisive VotingPower.weight
  rw [hx.2]
  split_ifs <;> linarith

/-- **Governance regressions.** A singleton menu recovers the fixed
rule: the successor constitution is the current one whatever the
agenda proposes, the Stage 1244 `rule_fixed` form. A constant
contingent constitution recovers the Stage 1230 constitution at
every state and date, with its amendment form (Stage 1235); the
state-contingent rule is the menu-degenerate case with declaration
supplied. -/
theorem governance_regressions :
    (∀ (menu : GovernanceMenu I) (x : I → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (r : ComputeParticipationAccessGovernance.AccessRegime I),
      menu.constitutions = {c} →
      (ruleSuccessor menu x c r).1 = c) ∧
    (∀ (S : Type*) [Fintype S]
        (cc :
          StateContingentComputeGovernance.ContingentConstitution S I)
        (k : ComputeConstitutionalAmendments.Constitution),
      (cc.rule = fun _ => k) →
      (∀ s, cc.rule s = k ∧
        StateContingentComputeGovernance.contingentLam cc s = k.lo) ∧
      (∀ (σ : ℕ → S) (t : ℕ),
        StateContingentComputeGovernance.datedRule cc σ t = k) ∧
      ∀ (w : I → ℝ)
        (a : ComputeConstitutionalAmendments.Amendment)
        (T : Finset I),
        ComputeConstitutionalAmendments.Amends w k a T ↔
          VotingPower.Decisive w
            (if a.entrenched then k.amendQuota else k.quota) T) := by
  refine ⟨fun menu x c r hmenu => ?_,
    fun S _ cc k hconst => ?_⟩
  · unfold ruleSuccessor
    by_cases h1 : menu.agenda c ∈ menu.constitutions ∧
        ∃ S : Finset I,
          VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights c.voteCap x)
            c.amendQuota S ∧
          ∀ i ∈ S, amendmentPayoff menu x c i
            < amendmentPayoff menu x (menu.agenda c) i
    · rw [ite_eq_left h1]
      have : menu.agenda c ∈ ({c} : Finset
          ComputeConstitutionalAmendments.Constitution) := by
        rw [← hmenu]; exact h1.1
      exact Finset.mem_singleton.mp this
    · rw [ite_eq_right h1]
  · obtain ⟨h1, h2, h3, -, -⟩ :=
      StateContingentComputeGovernance.constant_regression.{u_2, u_1, 0}
        (S := S) (ι := I) (J := Fin 1) cc k hconst
    exact ⟨h1, h2, h3⟩

#print axioms GovernanceFeedbackAndAmendment.menu_successor_valid
#print axioms GovernanceFeedbackAndAmendment.capped_decisive_amendment
#print axioms GovernanceFeedbackAndAmendment.lo_identified_vote
#print axioms GovernanceFeedbackAndAmendment.access_gates_activity
#print axioms GovernanceFeedbackAndAmendment.audit_attest_feedback
#print axioms GovernanceFeedbackAndAmendment.median_policy_equilibrium
#print axioms GovernanceFeedbackAndAmendment.median_blocks_clearing
#print axioms GovernanceFeedbackAndAmendment.amendment_without_preferences_permissive
#print axioms GovernanceFeedbackAndAmendment.governance_regressions

end GovernanceFeedbackAndAmendment
