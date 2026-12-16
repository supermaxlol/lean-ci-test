/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RepeatedComputeIssuanceVoting
import ComputeGovernanceCoalitions
import VotingRulesOnMenu
import IssuanceFloorFixedPoint

/-!
# Endogenous participation and voting (Stage 1338)

Milestone 5 (endogenous governance), target 1338. Base per the closure map: Stage 1227--1229
voting and coalitions, Stage 1265 rules, Stage 1285 governance fixed point. Gap: participation
and votes derived from ownership and payoffs on the canonical path, and the endogenous-rule
fixed point. This stage derives participation from payoff gains against a supplied cost, derives
effective (abstention-adjusted) vote weights from ownership through the Stage 1265 rule
interface, and binds the result to Stage 1229 coalitions and the Stage 1285 fixed point. The
canonical state of Stage 1317 is a separate draft and is not imported, so binding the payoff and
cost paths to the canonical equilibrium path is a named supplied interface, never a conclusion.

**Results.** `participates_iff_net_gain`, `participant_prefers`: participation is derived --
cost below the challenger-over-status-quo gain, equivalently positive net gain; at non-negative
cost a participant strictly prefers the challenger. `dated_participation_monotone`: rising gains
and falling costs make the participant set weakly grow date by date.
`effectiveWeights_nonneg`, `effectiveWeights_le_rule`, `effective_total_le`,
`majority_effective_weight`, `patience_effective_weight`: a participant votes its rule weight
at its ownership shares (its share at majority, patience-weighted share at the patience rule),
a non-participant zero; effective weights and total are bounded by the rule weights and total.
`carries_iff`: carrying is Stage 1265 `Beats` at the effective rule, characterised by a decisive
strictly-preferring coalition at effective weights. `supporter_decisive_carries`,
`no_participation_no_carry`, `full_participation_recovers`: a decisive supporter set carries,
no turnout carries nothing, and full turnout recovers `Beats` at the original rule -- abstention
is the only wedge. `opposite_not_both_carry`: at quota at least one half opposite amendments
cannot both carry. `blocking_iff_effective`, `minimal_winning_under_abstention`: Stage 1229
blocking and minimal-winning structure at effective weights. `endogenous_rule_fixed_point`,
`smoothed_rule_fixed_point`: the Stage 1285 fixed point and smoothed leg at this interface.
NEGATIVE `abstention_amplifies_decisiveness`: carrying under participation does not imply
`Beats` at full ownership weights -- abstention shrinks the denominator and a two-fifths holder
carries alone. NEGATIVE `share_alone_not_participation`: same share, rule and payoffs, higher
cost flips participation off. NEGATIVE `pure_fixed_point_may_fail`: the Stage 1285 two-holder
witness restated. `participation_witness`: non-vacuity on `Fin 3`, shares `![2/5, 2/5, 1/5]`,
participant set `{0}`, carries under participation, not at full majority weights.

**Built on.** Stage 1227 `RepeatedComputeIssuanceVoting` (`RepeatedVote`, `votePath`, `lamAt`,
`vote_path_simplex`, `retaken_vote_step`); Stage 1228 `UnequalPatienceComputeVoting`
(`PatienceVote`, `patience_path`, `eventual_rule_capture`,
`no_interior_governance_steady_state`); Stage 1229 `ComputeGovernanceCoalitions` (`Blocking`,
`MinimalWinning`, `blocking_characterisation`, `minimal_winning_exists`,
`blocking_minority_veto`); Stage 1265 `VotingRulesOnMenu` (`VotingRule`, `majorityRule`,
`supermajorityRule`, `cappedRule`, `patienceRule`, `Beats`, `Unbeaten`, `beats_irrefl`,
`supermajority_monotone`, `rule_choice_not_chosen`); Stage 1285 `IssuanceFloorFixedPoint`
(`floorOf`, `governance_fixed_point_iff`, `smoothed_vote_fixed_point`,
`governance_witness_fin3`, `pure_fixed_point_may_not_exist`); Stage 1081 `VotingPower`
(`weight`, `Decisive`, `quota_proper`).

**Status: PARTIAL.** Supplied: the voting rule and quota (rule choice unendogenised, Stage 1265
`rule_choice_not_chosen`), ownership shares, payoff function, participation costs, status quo
and challenger, dated gain and cost paths, patience profile, issue size, ballot low rule, grant
split and uniqueness, any smoothing. Derived here: participation, supporter set, effective
weights and rule, carrying and its characterisation, dated comparative statics, blocking and
minimal-winning structure under abstention, opposite-carry exclusion, fixed-point
characterisation at this interface. Open gap: payoff and cost paths not derived from the
canonical equilibrium path (Stage 1317, Stage 1339 feedback); participation is threshold-rational,
not a strategic turnout equilibrium with pivotality beliefs; the rule is not chosen by the
participation process.

**Not claimed.** Ownership share alone determines participation; carrying under participation
implies beating at full weights; the pure endogenous-rule fixed point always exists; the rule is
endogenised; turnout is strategically optimal rather than threshold-rational at supplied costs.
-/

noncomputable section

namespace EndogenousParticipationAndVoting

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A participation economy at one vote: Stage 1265 rule, ownership shares, payoffs over
constitutions, supplied participation costs, status quo and challenger. Participation is not a
field: it is derived below from payoffs against costs. -/
structure ParticipationEconomy (I : Type*) [Fintype I] [DecidableEq I] where
  rule : VotingRulesOnMenu.VotingRule I
  shares : I → ℝ
  shares_nonneg : ∀ i, 0 ≤ shares i
  payoff : ComputeConstitutionalAmendments.Constitution → I → ℝ
  cost : I → ℝ
  statusQuo : ComputeConstitutionalAmendments.Constitution
  challenger : ComputeConstitutionalAmendments.Constitution

#print axioms EndogenousParticipationAndVoting.ParticipationEconomy

/-- Payoff gain of the challenger over the status quo for owner `i`. -/
def gain (e : ParticipationEconomy I) (i : I) : ℝ :=
  e.payoff e.challenger i - e.payoff e.statusQuo i

#print axioms EndogenousParticipationAndVoting.gain

/-- Net gain from participating: payoff gain less supplied participation cost. -/
def netGain (e : ParticipationEconomy I) (i : I) : ℝ :=
  gain e i - e.cost i

#print axioms EndogenousParticipationAndVoting.netGain

/-- Participation, derived: cost strictly below payoff gain. An indifferent owner abstains,
matching the status-quo tie coherence of Stage 1265 `beats_irrefl`. -/
def participates (e : ParticipationEconomy I) (i : I) : Prop :=
  e.cost i < gain e i

#print axioms EndogenousParticipationAndVoting.participates

instance (e : ParticipationEconomy I) (i : I) : Decidable (participates e i) :=
  inferInstanceAs (Decidable (e.cost i < gain e i))

/-- The derived participant set. -/
def participantSet (e : ParticipationEconomy I) : Finset I :=
  Finset.univ.filter (fun i => participates e i)

#print axioms EndogenousParticipationAndVoting.participantSet

/-- The derived supporter set: participants strictly preferring the challenger. Defined without
a cost hypothesis so the boundary in `participant_prefers` stays visible. -/
def supporterSet (e : ParticipationEconomy I) : Finset I :=
  Finset.univ.filter (fun i => participates e i ∧
    e.payoff e.statusQuo i < e.payoff e.challenger i)

#print axioms EndogenousParticipationAndVoting.supporterSet

/-- Effective vote weights: a participant votes at the Stage 1265 rule weight of its ownership
shares, a non-participant's weight is removed. -/
def effectiveWeights (e : ParticipationEconomy I) (i : I) : ℝ :=
  if participates e i then e.rule.weights e.shares i else 0

#print axioms EndogenousParticipationAndVoting.effectiveWeights

/-- The effective rule: Stage 1265 rule form at effective weights, quota unchanged, so the
Stage 1265 theory applies to participation without restatement. -/
def effectiveRule (e : ParticipationEconomy I) : VotingRulesOnMenu.VotingRule I where
  weights := fun _ i => effectiveWeights e i
  quota := e.rule.quota
  weights_nonneg := fun _ _ i => by
    show 0 ≤ effectiveWeights e i
    unfold effectiveWeights
    split_ifs with h
    · exact e.rule.weights_nonneg e.shares e.shares_nonneg i
    · exact le_refl 0

#print axioms EndogenousParticipationAndVoting.effectiveRule

/-- The challenger carries under participation: Stage 1265 `Beats` at the effective rule. -/
def Carries (e : ParticipationEconomy I) : Prop :=
  VotingRulesOnMenu.Beats (effectiveRule e) e.payoff e.shares e.challenger e.statusQuo

#print axioms EndogenousParticipationAndVoting.Carries

/-- **Participation is positive net gain.** The threshold and net-gain forms coincide. -/
theorem participates_iff_net_gain (e : ParticipationEconomy I) (i : I) :
    participates e i ↔ 0 < netGain e i := by
  unfold participates netGain
  constructor <;> intro h <;> linarith

#print axioms EndogenousParticipationAndVoting.participates_iff_net_gain

/-- **Participants strictly prefer the challenger** at non-negative cost: nobody pays to vote
against their own payoff ranking. -/
theorem participant_prefers (e : ParticipationEconomy I) (i : I)
    (hcost : 0 ≤ e.cost i) (hpart : participates e i) :
    e.payoff e.statusQuo i < e.payoff e.challenger i := by
  unfold participates gain at hpart
  linarith

#print axioms EndogenousParticipationAndVoting.participant_prefers

/-- Membership in the derived participant set is derived participation. -/
theorem mem_participantSet (e : ParticipationEconomy I) (i : I) :
    i ∈ participantSet e ↔ participates e i := by
  unfold participantSet
  simp

#print axioms EndogenousParticipationAndVoting.mem_participantSet

/-- Membership in the derived supporter set is participation with strict preference. -/
theorem mem_supporterSet (e : ParticipationEconomy I) (i : I) :
    i ∈ supporterSet e ↔ participates e i ∧
      e.payoff e.statusQuo i < e.payoff e.challenger i := by
  unfold supporterSet
  simp

#print axioms EndogenousParticipationAndVoting.mem_supporterSet

/-- At non-negative costs every participant supports the challenger, so the supporter set is
the participant set. The cost hypothesis is exactly the named boundary. -/
theorem supporter_eq_participant (e : ParticipationEconomy I)
    (hcost : ∀ i, 0 ≤ e.cost i) :
    supporterSet e = participantSet e := by
  ext i
  rw [mem_supporterSet, mem_participantSet]
  exact ⟨fun h => h.1, fun h => ⟨h, participant_prefers e i (hcost i) h⟩⟩

#print axioms EndogenousParticipationAndVoting.supporter_eq_participant

/-- **Effective weights are non-negative**: participation removes weights, never negates them,
because Stage 1265 rule weights at non-negative shares are non-negative. -/
theorem effectiveWeights_nonneg (e : ParticipationEconomy I) (i : I) :
    0 ≤ effectiveWeights e i := by
  unfold effectiveWeights
  split_ifs with h
  · exact e.rule.weights_nonneg e.shares e.shares_nonneg i
  · exact le_refl 0

#print axioms EndogenousParticipationAndVoting.effectiveWeights_nonneg

/-- A participant's effective weight is its rule weight at the ownership shares. -/
theorem effectiveWeights_of_participates (e : ParticipationEconomy I) (i : I)
    (h : participates e i) :
    effectiveWeights e i = e.rule.weights e.shares i := by
  unfold effectiveWeights
  rw [ite_eq_left h]

#print axioms EndogenousParticipationAndVoting.effectiveWeights_of_participates

/-- A non-participant's effective weight is zero: abstention removes the weight from both sides
of the decisiveness comparison, the mechanism behind the NEGATIVE below. -/
theorem effectiveWeights_of_not_participates (e : ParticipationEconomy I) (i : I)
    (h : ¬ participates e i) :
    effectiveWeights e i = 0 := by
  unfold effectiveWeights
  rw [ite_eq_right h]

#print axioms EndogenousParticipationAndVoting.effectiveWeights_of_not_participates

/-- **Effective weights are bounded by rule weights**, owner by owner. -/
theorem effectiveWeights_le_rule (e : ParticipationEconomy I) (i : I) :
    effectiveWeights e i ≤ e.rule.weights e.shares i := by
  by_cases h : participates e i
  · rw [effectiveWeights_of_participates e i h]
  · rw [effectiveWeights_of_not_participates e i h]
    exact e.rule.weights_nonneg e.shares e.shares_nonneg i

#print axioms EndogenousParticipationAndVoting.effectiveWeights_le_rule

/-- **The effective total is at most the rule total**: the decisiveness denominator under
participation is the turnout-weighted total, never more than the full ownership total. -/
theorem effective_total_le (e : ParticipationEconomy I) :
    ∑ i, effectiveWeights e i ≤ ∑ i, e.rule.weights e.shares i :=
  Finset.sum_le_sum fun i _ => effectiveWeights_le_rule e i

#print axioms EndogenousParticipationAndVoting.effective_total_le

/-- **Majority specialisation**: at Stage 1265 majority rule a participant votes exactly its
ownership share, a non-participant zero. Votes from ownership and turnout jointly. -/
theorem majority_effective_weight (e : ParticipationEconomy I)
    (hrule : e.rule = VotingRulesOnMenu.majorityRule (I := I)) (i : I) :
    effectiveWeights e i = if participates e i then e.shares i else 0 := by
  unfold effectiveWeights
  rw [hrule]
  rfl

#print axioms EndogenousParticipationAndVoting.majority_effective_weight

/-- **Patience specialisation**: at the Stage 1265 patience rule (Stage 1228 weights) a
participant votes its patience-weighted share, patience truncated at zero as landed. -/
theorem patience_effective_weight (e : ParticipationEconomy I) (β : I → ℝ) (q : ℝ)
    (hrule : e.rule = VotingRulesOnMenu.patienceRule (I := I) β q) (i : I) :
    effectiveWeights e i =
      if participates e i then max (β i) 0 * e.shares i else 0 := by
  unfold effectiveWeights
  rw [hrule]
  rfl

#print axioms EndogenousParticipationAndVoting.patience_effective_weight

/-- **Carrying, characterised**: some coalition decisive at the effective weights and rule
quota strictly prefers the challenger. Stage 1265 `Beats` at the effective rule, unfolded. -/
theorem carries_iff (e : ParticipationEconomy I) :
    Carries e ↔ ∃ S : Finset I,
      VotingPower.Decisive (effectiveWeights e) e.rule.quota S ∧
        ∀ i ∈ S, e.payoff e.statusQuo i < e.payoff e.challenger i :=
  Iff.rfl

#print axioms EndogenousParticipationAndVoting.carries_iff

/-- **A decisive supporter set carries**: the derived supporters themselves witness carrying.
Turnout of supporters, not ownership alone, is the sufficient statistic. -/
theorem supporter_decisive_carries (e : ParticipationEconomy I)
    (hdec : VotingPower.Decisive (effectiveWeights e) e.rule.quota (supporterSet e)) :
    Carries e := by
  rw [carries_iff]
  exact ⟨supporterSet e, hdec, fun i hi => ((mem_supporterSet e i).1 hi).2⟩

#print axioms EndogenousParticipationAndVoting.supporter_decisive_carries

/-- **No participation, no carry**: with no participants and non-negative quota every effective
weight is zero and no coalition is decisive. Turnout is necessary for amendment. -/
theorem no_participation_no_carry (e : ParticipationEconomy I)
    (_hq : 0 ≤ e.rule.quota) (hnone : ∀ i, ¬ participates e i) :
    ¬ Carries e := by
  rw [carries_iff]
  rintro ⟨S, hdec, -⟩
  have hzero : ∀ i, effectiveWeights e i = 0 :=
    fun i => effectiveWeights_of_not_participates e i (hnone i)
  unfold VotingPower.Decisive VotingPower.weight at hdec
  simp [hzero] at hdec

#print axioms EndogenousParticipationAndVoting.no_participation_no_carry

/-- **Full participation recovers Stage 1265**: effective weights are the rule weights and
carrying is exactly `Beats` at the original rule. Abstention is the only wedge. -/
theorem full_participation_recovers (e : ParticipationEconomy I)
    (hall : ∀ i, participates e i) :
    Carries e ↔ VotingRulesOnMenu.Beats e.rule e.payoff e.shares
      e.challenger e.statusQuo := by
  have hweights : effectiveWeights e = e.rule.weights e.shares := by
    funext i
    exact effectiveWeights_of_participates e i (hall i)
  simp only [carries_iff, VotingRulesOnMenu.Beats, hweights]

#print axioms EndogenousParticipationAndVoting.full_participation_recovers

/-- **Opposite amendments do not both carry** at quota at least one half: supporting coalitions
are disjoint by strict preference and disjoint coalitions are never both decisive (Stage 1081
`quota_proper` arithmetic at effective weights). -/
theorem opposite_not_both_carry (e : ParticipationEconomy I)
    (hq : 1 / 2 ≤ e.rule.quota) (hcarry : Carries e) :
    ¬ VotingRulesOnMenu.Beats (effectiveRule e) e.payoff e.shares
      e.statusQuo e.challenger := by
  rw [carries_iff] at hcarry
  obtain ⟨S, hdecS, hprefS⟩ := hcarry
  rintro ⟨T, hdecT, hprefT⟩
  have hdecT' : VotingPower.Decisive (effectiveWeights e) e.rule.quota T := hdecT
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    exact absurd (hprefT i hiT) (not_lt_of_gt (hprefS i hiS))
  have hsum : VotingPower.weight (effectiveWeights e) S +
        VotingPower.weight (effectiveWeights e) T ≤
      VotingPower.weight (effectiveWeights e) Finset.univ := by
    unfold VotingPower.weight
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => effectiveWeights_nonneg e i)
  have htotal : 0 ≤ VotingPower.weight (effectiveWeights e) Finset.univ := by
    unfold VotingPower.weight
    exact Finset.sum_nonneg fun i _ => effectiveWeights_nonneg e i
  have hhalf : (1 / 2) * VotingPower.weight (effectiveWeights e) Finset.univ ≤
      e.rule.quota * VotingPower.weight (effectiveWeights e) Finset.univ :=
    mul_le_mul_of_nonneg_right hq htotal
  unfold VotingPower.Decisive at hdecS hdecT'
  linarith

#print axioms EndogenousParticipationAndVoting.opposite_not_both_carry

/-- **Blocking under abstention**: Stage 1229 `blocking_characterisation` at effective weights.
A coalition blocks exactly when its effective weight is at least `1 - quota` of the total. -/
theorem blocking_iff_effective (e : ParticipationEconomy I) (S : Finset I) :
    ComputeGovernanceCoalitions.Blocking (effectiveWeights e) e.rule.quota S ↔
      (1 - e.rule.quota) * VotingPower.weight (effectiveWeights e) Finset.univ ≤
        VotingPower.weight (effectiveWeights e) S :=
  (ComputeGovernanceCoalitions.blocking_characterisation
    (ι := I) (w := effectiveWeights e) (q := e.rule.quota) (S := S)
    (effectiveWeights_nonneg e)).1

#print axioms EndogenousParticipationAndVoting.blocking_iff_effective

/-- **Minimal winning coalitions under abstention**: every decisive coalition contains a
Stage 1229 minimal winning sub-coalition, a minimal turnout core. -/
theorem minimal_winning_under_abstention (e : ParticipationEconomy I) (S : Finset I)
    (hdec : VotingPower.Decisive (effectiveWeights e) e.rule.quota S) :
    ∃ T : Finset I, T ⊆ S ∧
      ComputeGovernanceCoalitions.MinimalWinning (effectiveWeights e) e.rule.quota T :=
  (ComputeGovernanceCoalitions.minimal_winning_exists
    (ι := I) (w := effectiveWeights e) (q := e.rule.quota) (S := S)
    (effectiveWeights_nonneg e) hdec).1

#print axioms EndogenousParticipationAndVoting.minimal_winning_under_abstention

/-- Dated participation along supplied gain and cost paths. The paths are supplied; deriving
them from the canonical path (Stage 1227 `votePath` shares) is the named open gap. -/
def participatesAtDate (gainPath costPath : ℕ → I → ℝ) (t : ℕ) (i : I) : Prop :=
  costPath t i < gainPath t i

#print axioms EndogenousParticipationAndVoting.participatesAtDate

instance (gainPath costPath : ℕ → I → ℝ) (t : ℕ) (i : I) :
    Decidable (participatesAtDate gainPath costPath t i) :=
  inferInstanceAs (Decidable (costPath t i < gainPath t i))

/-- The dated participant set. -/
def participantSetAt (gainPath costPath : ℕ → I → ℝ) (t : ℕ) : Finset I :=
  Finset.univ.filter (fun i => participatesAtDate gainPath costPath t i)

#print axioms EndogenousParticipationAndVoting.participantSetAt

omit [DecidableEq I] in
/-- **Dated participation is monotone under improving terms**: gains weakly rising and costs
weakly falling make the participant set weakly grow. Composes the threshold statics only. -/
theorem dated_participation_monotone (gainPath costPath : ℕ → I → ℝ)
    (hgain : ∀ t i, gainPath t i ≤ gainPath (t + 1) i)
    (hcost : ∀ t i, costPath (t + 1) i ≤ costPath t i) (t : ℕ) :
    participantSetAt gainPath costPath t ⊆ participantSetAt gainPath costPath (t + 1) := by
  intro i hi
  unfold participantSetAt at hi ⊢
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  unfold participatesAtDate at hi ⊢
  exact lt_of_le_of_lt (hcost t i) (lt_of_lt_of_le hi.2 (hgain t i))

#print axioms EndogenousParticipationAndVoting.dated_participation_monotone

/-- An endogenous-rule steady state: interior simplex shares stationary under the rule those
same shares vote for. The fixed point Stage 1228 left open and Stage 1285 characterised. -/
def EndogenousRuleSteadyState [Nonempty I] (γ low : ℝ) (β x : I → ℝ) : Prop :=
  VotedOwnership.Simplex x ∧ (∀ i, 0 < x i) ∧
    ConstrainedShares.stepK γ (VotedOwnership.votedRule low x x) β x = x

#print axioms EndogenousParticipationAndVoting.EndogenousRuleSteadyState

omit [DecidableEq I] in
/-- **The endogenous-rule fixed point at this interface**: with unequal patience, positive issue
size, low rule below one and `ss` the unique grant split, a steady state exists exactly when
`ss` votes for the grant rule, and any steady state is `ss`. Stage 1285 restated. -/
theorem endogenous_rule_fixed_point [Nonempty I] (γ low : ℝ) (β ss : I → ℝ)
    (hγ : 0 < γ) (hlow0 : 0 ≤ low) (hlow1 : low < 1) (hβ : ∀ i, 0 < β i)
    (huneq : ∃ i j, β i ≠ β j) (hss : VotedOwnership.Simplex ss)
    (hfix : ConstrainedShares.stepK γ low β ss = ss)
    (huniq : ∀ x : I → ℝ, VotedOwnership.Simplex x →
      ConstrainedShares.stepK γ low β x = x → x = ss) :
    ((∃ x : I → ℝ, EndogenousRuleSteadyState γ low β x) ↔
      VotedOwnership.above ss ss < VotedOwnership.below ss ss) ∧
    ∀ x : I → ℝ, EndogenousRuleSteadyState γ low β x → x = ss := by
  have h := IssuanceFloorFixedPoint.governance_fixed_point_iff
    (I := I) γ low β ss hγ hlow0 hlow1 hβ huneq hss hfix huniq
  refine ⟨h.1, fun x hx => h.2 x hx.1 hx.2.1 hx.2.2⟩

#print axioms EndogenousParticipationAndVoting.endogenous_rule_fixed_point

omit [DecidableEq I] in
/-- **The smoothed leg**: a supplied continuous rule map into the ballot interval has a simplex
split stationary under its own smoothed rule, interior when the grant leg is active there.
Stage 1285 `smoothed_vote_fixed_point` restated; smoothing is a supplied design choice. -/
theorem smoothed_rule_fixed_point [Nonempty I] (γ low : ℝ) (β : I → ℝ)
    (ruleOf : (I → ℝ) → ℝ) (hγ : 0 ≤ γ) (hlow0 : 0 ≤ low) (hβ : ∀ i, 0 < β i)
    (hcont : Continuous ruleOf) (hrange : ∀ x, low ≤ ruleOf x ∧ ruleOf x ≤ 1) :
    ∃ x : I → ℝ, VotedOwnership.Simplex x ∧
      ConstrainedShares.stepK γ (ruleOf x) β x = x ∧
      (0 < γ → ruleOf x < 1 → ∀ i, 0 < x i) :=
  IssuanceFloorFixedPoint.smoothed_vote_fixed_point
    (I := I) γ low β ruleOf hγ hlow0 hβ hcont hrange

#print axioms EndogenousParticipationAndVoting.smoothed_rule_fixed_point

/-- NEGATIVE, restated from Stage 1285: **the pure fixed point may not exist.** Two holders,
patience `![1/2, 5/6]`, issue size `1/3`, low rule `0`: the grant split `![1/4, 3/4]` votes
pro rata, so no interior steady state exists although the grant leg is active and the floor
`1/8` is below every grant share. Exact-ballot rule choice is not always consistent. -/
theorem pure_fixed_point_may_fail :
    ConstrainedShares.stepK (1 / 3) 0 ![1 / 2, 5 / 6] ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4] ∧
    VotedOwnership.above ![1 / 4, 3 / 4] ![1 / 4, 3 / 4] = 3 / 4 ∧
    VotedOwnership.below ![1 / 4, 3 / 4] ![1 / 4, 3 / 4] = 1 / 4 ∧
    IssuanceFloorFixedPoint.floorOf (I := Fin 2) (1 / 3) 0 = 1 / 8 ∧
    ¬ ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧ (∀ i, 0 < x i) ∧
      ConstrainedShares.stepK (1 / 3) (VotedOwnership.votedRule 0 x x)
        ![1 / 2, 5 / 6] x = x :=
  IssuanceFloorFixedPoint.pure_fixed_point_may_not_exist

#print axioms EndogenousParticipationAndVoting.pure_fixed_point_may_fail

/-- The witness status quo: version zero. -/
def witnessStatusQuo : ComputeConstitutionalAmendments.Constitution where
  lo := 0
  quota := 1 / 2
  amendQuota := 2 / 3
  voteCap := 1
  auditBudget := 0
  attestK := 0
  attestWindow := 0
  version := 0

#print axioms EndogenousParticipationAndVoting.witnessStatusQuo

/-- The witness challenger: version one. -/
def witnessChallenger : ComputeConstitutionalAmendments.Constitution where
  lo := 0
  quota := 1 / 2
  amendQuota := 2 / 3
  voteCap := 1
  auditBudget := 0
  attestK := 0
  attestWindow := 0
  version := 1

#print axioms EndogenousParticipationAndVoting.witnessChallenger

/-- The witness payoff: under the challenger owner `0` gains and the others lose relative to
the status quo, so only owner `0` strictly prefers the challenger. -/
def witnessPayoff : ComputeConstitutionalAmendments.Constitution → Fin 3 → ℝ :=
  fun c i => if c.version = 1 then ![1, 0, 0] i else ![0, 1, 1] i

#print axioms EndogenousParticipationAndVoting.witnessPayoff

/-- The witness economy: majority rule, shares `![2/5, 2/5, 1/5]`, witness payoff, small costs
for the two losing owners. Derived participation is `{0}`: gain `1` at cost `0` for owner `0`,
gain `-1` at cost `1/10` for owners `1` and `2`. -/
def witnessEconomy : ParticipationEconomy (Fin 3) where
  rule := VotingRulesOnMenu.majorityRule (I := Fin 3)
  shares := ![2 / 5, 2 / 5, 1 / 5]
  shares_nonneg := by
    intro i
    fin_cases i <;> norm_num
  payoff := witnessPayoff
  cost := ![0, 1 / 10, 1 / 10]
  statusQuo := witnessStatusQuo
  challenger := witnessChallenger

#print axioms EndogenousParticipationAndVoting.witnessEconomy

/-- The same economy with owner `0` facing a prohibitive cost; shares, rule and payoffs are
unchanged, isolating the cost threshold in `share_alone_not_participation`. -/
def witnessEconomyHighCost : ParticipationEconomy (Fin 3) where
  rule := VotingRulesOnMenu.majorityRule (I := Fin 3)
  shares := ![2 / 5, 2 / 5, 1 / 5]
  shares_nonneg := by
    intro i
    fin_cases i <;> norm_num
  payoff := witnessPayoff
  cost := ![2, 1 / 10, 1 / 10]
  statusQuo := witnessStatusQuo
  challenger := witnessChallenger

#print axioms EndogenousParticipationAndVoting.witnessEconomyHighCost

/-- Owner `0` participates in the witness economy: cost `0` below gain `1`. -/
theorem witness_participates_zero : participates witnessEconomy 0 := by
  unfold participates gain witnessEconomy witnessPayoff witnessChallenger witnessStatusQuo
  norm_num

#print axioms EndogenousParticipationAndVoting.witness_participates_zero

/-- Owner `1` abstains in the witness economy: cost `1/10` above gain `-1`. -/
theorem witness_not_participates_one : ¬ participates witnessEconomy 1 := by
  unfold participates gain witnessEconomy witnessPayoff witnessChallenger witnessStatusQuo
  norm_num

#print axioms EndogenousParticipationAndVoting.witness_not_participates_one

/-- Owner `2` abstains in the witness economy: cost `1/10` above gain `-1`. -/
theorem witness_not_participates_two : ¬ participates witnessEconomy 2 := by
  unfold participates gain witnessEconomy witnessPayoff witnessChallenger witnessStatusQuo
  norm_num

#print axioms EndogenousParticipationAndVoting.witness_not_participates_two

/-- Every index of `Fin 3` is `0`, `1` or `2`. -/
theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

#print axioms EndogenousParticipationAndVoting.fin3_cases

/-- The witness participant set is exactly `{0}`. -/
theorem witness_participantSet : participantSet witnessEconomy = {0} := by
  ext i
  rw [mem_participantSet, Finset.mem_singleton]
  rcases fin3_cases i with rfl | rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => witness_participates_zero⟩
  · exact ⟨fun h => absurd h witness_not_participates_one, fun h => by norm_num at h⟩
  · exact ⟨fun h => absurd h witness_not_participates_two, fun h => by norm_num at h⟩

#print axioms EndogenousParticipationAndVoting.witness_participantSet

/-- Witness effective weights total `2/5` with owner `0` voting `2/5`: abstainers' weights are
removed against a full ownership total of `1`. -/
theorem witness_effective_total :
    ∑ i, effectiveWeights witnessEconomy i = 2 / 5 ∧
    effectiveWeights witnessEconomy 0 = 2 / 5 := by
  have h0 : effectiveWeights witnessEconomy 0 = 2 / 5 := by
    rw [effectiveWeights_of_participates witnessEconomy 0 witness_participates_zero]
    norm_num [witnessEconomy, VotingRulesOnMenu.majorityRule]
  have h1 : effectiveWeights witnessEconomy 1 = 0 :=
    effectiveWeights_of_not_participates witnessEconomy 1 witness_not_participates_one
  have h2 : effectiveWeights witnessEconomy 2 = 0 :=
    effectiveWeights_of_not_participates witnessEconomy 2 witness_not_participates_two
  refine ⟨?_, h0⟩
  rw [Fin.sum_univ_three, h0, h1, h2]
  norm_num

#print axioms EndogenousParticipationAndVoting.witness_effective_total

/-- The challenger carries in the witness economy: `{0}` is decisive at effective weights,
`2/5` exceeding half of the effective total `2/5`. -/
theorem witness_carries : Carries witnessEconomy := by
  rw [carries_iff]
  refine ⟨{0}, ?_, ?_⟩
  · unfold VotingPower.Decisive VotingPower.weight
    rw [witness_effective_total.1, Finset.sum_singleton,
      witness_effective_total.2]
    norm_num [witnessEconomy, VotingRulesOnMenu.majorityRule]
  · intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    norm_num [witnessEconomy, witnessPayoff, witnessChallenger, witnessStatusQuo]

#print axioms EndogenousParticipationAndVoting.witness_carries

/-- The challenger does not beat the status quo at full majority weights in the witness
economy: strictly preferring coalitions lie in `{0}`, full weight `2/5` below half of `1`. -/
theorem witness_not_beats_full :
    ¬ VotingRulesOnMenu.Beats (VotingRulesOnMenu.majorityRule (I := Fin 3))
      witnessEconomy.payoff witnessEconomy.shares
      witnessEconomy.challenger witnessEconomy.statusQuo := by
  rintro ⟨S, hdec, hpref⟩
  have hdec' : VotingPower.Decisive witnessEconomy.shares (1 / 2) S := hdec
  have hsub : S ⊆ {0} := by
    intro i hi
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Finset.mem_singleton_self 0
    · exfalso
      have h := hpref 1 hi
      norm_num [witnessEconomy, witnessPayoff, witnessChallenger, witnessStatusQuo] at h
    · exfalso
      have h := hpref 2 hi
      norm_num [witnessEconomy, witnessPayoff, witnessChallenger, witnessStatusQuo] at h
  have hweightS : VotingPower.weight witnessEconomy.shares S ≤ 2 / 5 := by
    have hle : VotingPower.weight witnessEconomy.shares S ≤
        VotingPower.weight witnessEconomy.shares {0} := by
      unfold VotingPower.weight
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => witnessEconomy.shares_nonneg i)
    have hsingle : VotingPower.weight witnessEconomy.shares {0} = 2 / 5 := by
      unfold VotingPower.weight
      simp only [Finset.sum_singleton]
      norm_num [witnessEconomy]
    linarith
  have htotal : VotingPower.weight witnessEconomy.shares Finset.univ = 1 := by
    unfold VotingPower.weight
    rw [Fin.sum_univ_three]
    norm_num [witnessEconomy]
  unfold VotingPower.Decisive at hdec'
  rw [htotal] at hdec'
  linarith

#print axioms EndogenousParticipationAndVoting.witness_not_beats_full

/-- NEGATIVE: **abstention amplifies decisiveness.** Carrying under derived participation does
not imply beating at full ownership weights: the challenger carries once the two losing owners
abstain, although no strictly preferring coalition is decisive at full majority weights.
Participation-weighted and ownership-weighted verdicts must not be conflated outside full
participation (`full_participation_recovers`). -/
theorem abstention_amplifies_decisiveness :
    Carries witnessEconomy ∧
    ¬ VotingRulesOnMenu.Beats (VotingRulesOnMenu.majorityRule (I := Fin 3))
      witnessEconomy.payoff witnessEconomy.shares
      witnessEconomy.challenger witnessEconomy.statusQuo :=
  ⟨witness_carries, witness_not_beats_full⟩

#print axioms EndogenousParticipationAndVoting.abstention_amplifies_decisiveness

/-- NEGATIVE: **ownership share alone does not determine participation.** Owner `0` holds the
same two-fifths share under the same rule and payoffs, participates at cost `0`, abstains at
cost `2` against the same gain `1`. The cost side is essential. -/
theorem share_alone_not_participation :
    witnessEconomy.shares 0 = witnessEconomyHighCost.shares 0 ∧
    participates witnessEconomy 0 ∧ ¬ participates witnessEconomyHighCost 0 := by
  refine ⟨rfl, witness_participates_zero, ?_⟩
  unfold participates gain witnessEconomyHighCost witnessPayoff
    witnessChallenger witnessStatusQuo
  norm_num

#print axioms EndogenousParticipationAndVoting.share_alone_not_participation

/-- **Non-vacuity witness**: shares on the simplex, participant set `{0}`, effective total
`2/5` against full total `1`, carries under participation and not at full majority weights,
owner `0` gain `1` at cost `0`. All hypothesis shapes inhabited non-degenerately. -/
theorem participation_witness :
    VotedOwnership.Simplex witnessEconomy.shares ∧
    participantSet witnessEconomy = {0} ∧
    ∑ i, effectiveWeights witnessEconomy i = 2 / 5 ∧
    ∑ i, witnessEconomy.shares i = 1 ∧
    Carries witnessEconomy ∧
    ¬ VotingRulesOnMenu.Beats (VotingRulesOnMenu.majorityRule (I := Fin 3))
      witnessEconomy.payoff witnessEconomy.shares
      witnessEconomy.challenger witnessEconomy.statusQuo ∧
    gain witnessEconomy 0 = 1 ∧ witnessEconomy.cost 0 = 0 := by
  refine ⟨⟨witnessEconomy.shares_nonneg, ?_⟩, witness_participantSet,
    witness_effective_total.1, ?_, witness_carries, witness_not_beats_full, ?_,
    by norm_num [witnessEconomy]⟩
  · rw [Fin.sum_univ_three]
    norm_num [witnessEconomy]
  · rw [Fin.sum_univ_three]
    norm_num [witnessEconomy]
  · unfold gain witnessEconomy witnessPayoff witnessChallenger witnessStatusQuo
    norm_num

#print axioms EndogenousParticipationAndVoting.participation_witness

end EndogenousParticipationAndVoting

end
