/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VotingPower
import DynamicOwnershipVoteCaps
import UnequalPatienceComputeVoting
import RepeatedComputeIssuanceVoting
import ComputeGovernanceCoalitions
import GovernanceFeedbackAndAmendment

/-!
# Voting rules on a menu (Stage 1265)

Stage 1253 gave the governance successor: an agenda proposal is
adopted when it lies in the menu and some coalition decisive at
capped weights strictly prefers it to the status quo. That adoption
condition is one rule, hard-wired. This stage extracts the rule as
an interface — weights as a function of shares, plus a quota — and
defines the menu comparison each rule induces: `Beats rule pay x c' c`
holds when some coalition decisive under the rule strictly prefers
constitution `c'` to constitution `c` at payoff function `pay` and
shares `x`. Majority, status-quo supermajority, capped votes
(Stage 1231) and patience-weighted votes (Stage 1228) are instances
of the one interface. Backward induction (Stage 1266) consumes
`Beats` at continuation payoffs; nothing here chooses among rules.

**Results.**

* `beats_irrefl`: no constitution beats itself, under any rule.
  Strict preference in the definition is what makes the status-quo
  tie rule coherent: indifference never amends.
* `majority_beats_characterisation`: at `majorityRule`, `Beats` is
  exactly a share-weight coalition above one half strictly
  preferring; and Stage 1253's successor at vote cap at least one
  and amendment quota one half adopts the agenda proposal exactly
  when it is in the menu and either equals the status quo or beats
  it at the Stage 1253 payoff channels.
* `supermajority_monotone`: raising the quota shrinks `Beats`, and
  at quota at least one half two disjoint coalitions cannot both
  be decisive (Stage 1081 `quota_proper`), so opposite amendments
  cannot both carry at the same date.
* `capped_rule_bounds`: under the Stage 1231 cap condition no
  singleton beats anything at the capped rule; cap at least one
  recovers majority `Beats` on the simplex.
* `patience_rule_capture`: along Stage 1228's patience path, once
  the most patient type holds more than half the shares it alone
  beats every constitution it strictly prefers to the status quo
  at the patience-weighted rule, at every later date; equal
  patience recovers share weights up to the common scale and every
  type is patient.
* NEGATIVE `rule_choice_not_chosen`: the beat relation depends on
  the rule — one menu, one payoff, opposite verdicts under
  majority and supermajority — and the transported boundaries:
  capped decisiveness still has a veto player (Stage 1231), a
  blocking minority vetoes without enacting (Stage 1229), and
  patience captures the rule (Stage 1228). Choosing the rule is a
  constitutional act this stage does not endogenise.
* `voting_rules_witness`: the non-vacuity instance, computed in
  full: three holders, shares `![3/5, 1/5, 1/5]`, two
  constitutions, only the large holder preferring the challenger;
  majority beats challenger over status quo only, supermajority
  at quota `3/4` beats neither way (both constitutions unbeaten
  on the two-item menu), and capped at `1/4` beats the reverse
  way only — three rules, three verdicts on one menu.

**Built on.** Stage 1081 `VotingPower.Decisive`/`weight`/
`quota_proper`; Stage 1231 `cappedWeights`/`CapHolds` and its
veto-player NEGATIVE; Stage 1228 `PatienceVote`,
`eventual_rule_capture`, `equal_patience_regression` and its
capture NEGATIVE, over Stage 1227 `votePath`; Stage 1229
blocking-minority NEGATIVE; Stage 1253 `GovernanceMenu`,
`amendmentPayoff`, `ruleSuccessor`. `Beats` is new: Stage 1241
`governanceBR` is preference-free reachability and Stage 1253
adoption is agenda-bound and myopic.

**Status.** PARTIAL. The rule, the payoff function and the shares
are supplied; the beat relation and its rule-dependence are
derived. Two design corrections are recorded. First, the
non-negativity field of `VotingRule` is conditioned on
non-negative shares, and the capped and patience weights use
`max κ 0` / `max (β i) 0`, so the instances are total functions
agreeing with Stage 1231 capped weights and patience-weighted
shares whenever the cap and patience are non-negative, as they are
in every cited result. Second, the design's witness shares
`![1/2, 1/4, 1/4]` do not exhibit the claimed verdicts under
strict decisiveness: a holder at exactly one half is not decisive
at quota one half, a unanimously preferred constitution beats at
quota three quarters through the whole electorate, and capped
weights there let the two small holders beat in reverse. The
witness below uses shares `![3/5, 1/5, 1/5]` and a payoff only
the large holder prefers, and all three verdicts are computed.
Third, `beats_irrefl` needs quota non-negative: at a negative
quota the empty coalition is decisive and vacuously prefers, so
irreflexivity as designed is false without it.

**Not claimed.** That any rule is the right rule, that the menu
prefers anything independently of a named rule, that agenda power
is derived, or that a beat relation has a maximal element —
cycles are Stage 1267's subject. Payoff channels remain supplied,
as in Stage 1253.
-/

namespace VotingRulesOnMenu

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A voting rule: vote weights as a function of shares, a quota,
and non-negativity of weights at non-negative shares. The rule is
supplied; this stage derives the comparison it induces, not the
rule. -/
structure VotingRule (I : Type*) [Fintype I] [DecidableEq I] where
  weights : (I → ℝ) → I → ℝ
  quota : ℝ
  weights_nonneg : ∀ x : I → ℝ, (∀ i, 0 ≤ x i) → ∀ i,
    0 ≤ weights x i

#print axioms VotingRulesOnMenu.VotingRule

/-- Majority rule: share weights, quota one half. Decisiveness is
strict (Stage 1081), so exactly half does not carry. -/
noncomputable def majorityRule : VotingRule I where
  weights := id
  quota := 1 / 2
  weights_nonneg := fun _ hx i => hx i

#print axioms VotingRulesOnMenu.majorityRule

/-- Status-quo supermajority: share weights at quota `q`. -/
def supermajorityRule (q : ℝ) : VotingRule I where
  weights := id
  quota := q
  weights_nonneg := fun _ hx i => hx i

#print axioms VotingRulesOnMenu.supermajorityRule

/-- Capped rule (Stage 1231): weights capped at `κ`, quota `q`.
The cap enters as `max κ 0` so the rule is total; at `0 ≤ κ` the
weights are exactly Stage 1231 `cappedWeights κ x`. -/
def cappedRule (κ q : ℝ) : VotingRule I where
  weights := fun x i => min (x i) (max κ 0)
  quota := q
  weights_nonneg := fun _ hx i =>
    le_min (hx i) (le_max_right κ 0)

#print axioms VotingRulesOnMenu.cappedRule

/-- Patience-weighted rule (Stage 1228): weights `β i * x i`,
quota `q`. Patience enters as `max (β i) 0` so the rule is total;
at non-negative patience the weights are patience-weighted shares. -/
def patienceRule (β : I → ℝ) (q : ℝ) : VotingRule I where
  weights := fun x i => max (β i) 0 * x i
  quota := q
  weights_nonneg := fun _ hx i =>
    mul_nonneg (le_max_right (β i) 0) (hx i)

#print axioms VotingRulesOnMenu.patienceRule

/-- Constitution `c'` beats constitution `c` under `rule` at payoff
`pay` and shares `x` when some coalition decisive under the rule
strictly prefers `c'` to `c`, member by member. -/
def Beats (rule : VotingRule I)
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (x : I → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution) : Prop :=
  ∃ S : Finset I,
    VotingPower.Decisive (rule.weights x) rule.quota S ∧
      ∀ i ∈ S, pay c i < pay c' i

#print axioms VotingRulesOnMenu.Beats

/-- A constitution unbeaten on a menu: in the menu, and no menu
member beats it under the rule. Existence is not claimed; cycles
(Stage 1267) are exactly its failure. -/
def Unbeaten (rule : VotingRule I)
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (x : I → ℝ)
    (menu : Finset ComputeConstitutionalAmendments.Constitution)
    (c : ComputeConstitutionalAmendments.Constitution) : Prop :=
  c ∈ menu ∧ ∀ c' ∈ menu, ¬ Beats rule pay x c' c

#print axioms VotingRulesOnMenu.Unbeaten

/-- **No constitution beats itself.** Strict preference member by
member makes self-amendment impossible under every rule; this is
the coherence of the status-quo tie rule. -/
theorem beats_irrefl (rule : VotingRule I)
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (x : I → ℝ) (hq : 0 ≤ rule.quota) (hx : ∀ i, 0 ≤ x i)
    (c : ComputeConstitutionalAmendments.Constitution) :
    ¬ Beats rule pay x c c := by
  rintro ⟨S, hdec, hpref⟩
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    exact lt_irrefl _ (hpref i hi)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    unfold VotingPower.Decisive VotingPower.weight at hdec
    simp only [Finset.sum_empty] at hdec
    have hW : 0 ≤ ∑ i, rule.weights x i :=
      Finset.sum_nonneg fun i _ => rule.weights_nonneg x hx i
    exact absurd hdec (not_lt_of_ge (mul_nonneg hq hW))

#print axioms VotingRulesOnMenu.beats_irrefl

/-- **Majority beats, characterised, and joined to Stage 1253.**
At `majorityRule`, `Beats` is a share-weight coalition above one
half strictly preferring. And the Stage 1253 successor at vote cap
at least one and amendment quota one half, at simplex shares,
adopts the agenda proposal exactly when it lies in the menu and
either is the status quo or beats it at the Stage 1253 payoff
channels: the hard-wired adoption condition is `Beats` at
`majorityRule`. -/
theorem majority_beats_characterisation
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (x : I → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (hx : VotedOwnership.Simplex x) (hcap : 1 ≤ c.voteCap)
    (hq : c.amendQuota = 1 / 2) (hc : c ∈ menu.constitutions) :
    (Beats majorityRule pay x c' c ↔
      ∃ S : Finset I,
        1 / 2 * VotingPower.weight x Finset.univ
            < VotingPower.weight x S ∧
          ∀ i ∈ S, pay c i < pay c' i) ∧
    ((GovernanceFeedbackAndAmendment.ruleSuccessor menu x c r).1
        = menu.agenda c ↔
      menu.agenda c ∈ menu.constitutions ∧
        (menu.agenda c = c ∨
          Beats majorityRule
            (GovernanceFeedbackAndAmendment.amendmentPayoff menu x)
            x (menu.agenda c) c)) := by
  have hwx : DynamicOwnershipVoteCaps.cappedWeights c.voteCap x
      = x := by
    funext i
    unfold DynamicOwnershipVoteCaps.cappedWeights
      UnilateralControl.capped
    have hxi : x i ≤ 1 := by
      have h := Finset.single_le_sum
        (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)
      rw [hx.2] at h
      exact h
    exact min_eq_left (le_trans hxi hcap)
  constructor
  · exact Iff.rfl
  · unfold GovernanceFeedbackAndAmendment.ruleSuccessor
    by_cases h1 : menu.agenda c ∈ menu.constitutions ∧
        ∃ S : Finset I,
          VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights c.voteCap x)
            c.amendQuota S ∧
          ∀ i ∈ S,
            GovernanceFeedbackAndAmendment.amendmentPayoff menu x c i
              < GovernanceFeedbackAndAmendment.amendmentPayoff
                  menu x (menu.agenda c) i
    · rw [if_pos h1]
      constructor
      · intro _
        refine ⟨h1.1, ?_⟩
        by_cases hcc : menu.agenda c = c
        · exact Or.inl hcc
        · refine Or.inr ?_
          obtain ⟨S, hdec, hpref⟩ := h1.2
          exact ⟨S, by rwa [hwx, hq] at hdec, hpref⟩
      · intro _
        rfl
    · rw [if_neg h1]
      constructor
      · intro hsucc
        exact ⟨by rw [← hsucc]; exact hc, Or.inl hsucc.symm⟩
      · rintro ⟨hmem, hcc | hbeats⟩
        · exact hcc.symm
        · exfalso
          apply h1
          refine ⟨hmem, ?_⟩
          obtain ⟨S, hdec, hpref⟩ := hbeats
          exact ⟨S, by rwa [hwx, hq], hpref⟩

#print axioms VotingRulesOnMenu.majority_beats_characterisation

/-- **Supermajority shrinks beats.** Raising the quota can only
destroy beat relations, never create them; and at quota at least
one half two disjoint coalitions cannot both be decisive
(Stage 1081 `quota_proper`), so opposite amendments cannot both
carry at the same date — the status-quo bias is priced, not
hidden. -/
theorem supermajority_monotone
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (c' c : ComputeConstitutionalAmendments.Constitution)
    {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    (Beats (supermajorityRule q₂) pay x c' c →
      Beats (supermajorityRule q₁) pay x c' c) ∧
    (1 / 2 ≤ q₂ → ∀ S T : Finset I, Disjoint S T →
      ¬ (VotingPower.Decisive x q₂ S ∧
        VotingPower.Decisive x q₂ T)) := by
  constructor
  · rintro ⟨S, hdec, hpref⟩
    refine ⟨S, ?_, hpref⟩
    unfold VotingPower.Decisive at hdec ⊢
    have hW : 0 ≤ VotingPower.weight x Finset.univ := by
      unfold VotingPower.weight
      exact Finset.sum_nonneg fun i _ => hx i
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq hW) hdec
  · intro hq2 S T hdisj
    exact VotingPower.quota_proper hx hq2 hdisj

#print axioms VotingRulesOnMenu.supermajority_monotone

/-- **Capped rule bounds.** Under the Stage 1231 cap condition no
singleton beats anything at the capped rule — decisiveness there
is capped decisiveness, and the cap is no larger than quota times
the capped total. At cap at least one, on the simplex, capped
beats are majority beats: the cap stops binding exactly where
Stage 1253 recovers uncapped amendment. -/
theorem capped_rule_bounds
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (x : I → ℝ) {κ q : ℝ} (hκ : 0 ≤ κ)
    (c' c : ComputeConstitutionalAmendments.Constitution) :
    (DynamicOwnershipVoteCaps.CapHolds κ q x →
      ∀ i : I, ∀ S : Finset I, S = {i} →
        ¬ (VotingPower.Decisive
            ((cappedRule κ q : VotingRule I).weights x)
            (cappedRule κ q : VotingRule I).quota S ∧
          ∀ j ∈ S, pay c j < pay c' j)) ∧
    (1 ≤ κ → VotedOwnership.Simplex x →
      (Beats (cappedRule κ (1 / 2)) pay x c' c ↔
        Beats majorityRule pay x c' c)) := by
  have hw : (cappedRule κ q : VotingRule I).weights x
      = DynamicOwnershipVoteCaps.cappedWeights κ x := by
    funext i
    show min (x i) (max κ 0) = _
    unfold DynamicOwnershipVoteCaps.cappedWeights
      UnilateralControl.capped
    rw [max_eq_left hκ]
  have hsingle : DynamicOwnershipVoteCaps.CapHolds κ q x →
      ∀ i : I, ¬ VotingPower.Decisive
        ((cappedRule κ q : VotingRule I).weights x)
        (cappedRule κ q : VotingRule I).quota {i} := by
    intro hcap i hdec
    unfold DynamicOwnershipVoteCaps.CapHolds at hcap
    change VotingPower.Decisive
      ((cappedRule κ q : VotingRule I).weights x) q {i} at hdec
    rw [hw] at hdec
    unfold VotingPower.Decisive VotingPower.weight at hdec
    rw [Finset.sum_singleton] at hdec
    have hle : DynamicOwnershipVoteCaps.cappedWeights κ x i ≤ κ := by
      unfold DynamicOwnershipVoteCaps.cappedWeights
        UnilateralControl.capped
      exact min_le_right _ _
    unfold VotingPower.weight at hcap
    linarith
  refine ⟨fun hcap i S hS h => ?_, fun hκ1 hx => ?_⟩
  · subst hS
    exact hsingle hcap i h.1
  · have hwx : (cappedRule κ (1 / 2) : VotingRule I).weights x = x := by
      funext i
      show min (x i) (max κ 0) = x i
      have hxi : x i ≤ 1 := by
        have h := Finset.single_le_sum
          (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)
        rw [hx.2] at h
        exact h
      exact min_eq_left (le_trans hxi (le_trans hκ1 (le_max_left κ 0)))
    constructor
    · rintro ⟨S, hdec, hpref⟩
      exact ⟨S, by rwa [hwx] at hdec, hpref⟩
    · rintro ⟨S, hdec, hpref⟩
      exact ⟨S, by rwa [hwx], hpref⟩

#print axioms VotingRulesOnMenu.capped_rule_bounds

/-- **Patience captures the beat relation.** Along Stage 1228's
patience path, once the most patient type holds more than half
the shares (`eventual_rule_capture` keeps it there), that type
alone is decisive at the patience-weighted rule at quota one
half — patience-weighted total is at most its patience, its own
weight exceeds half of that — so it beats every constitution it
strictly prefers to the status quo, at every later date. Equal
patience recovers share weights up to the common scale: patience
beats are majority beats, and every type is patient. -/
theorem patience_rule_capture [Nonempty I]
    (p : UnequalPatienceComputeVoting.PatienceVote I)
    (hγ : 0 ≤ p.γ) (hlo0 : 0 ≤ p.lo) (hlo1 : p.lo ≤ 1)
    (hβ : ∀ i, 0 < p.β i) (hx0 : VotedOwnership.Simplex p.x0)
    {i : I} (hi0 : 0 < p.x0 i)
    (hmax : ∀ j, j ≠ i → p.β j < p.β i)
    (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution)
    (hpref : pay c i < pay c' i) :
    (∀ T : ℕ, 1 / 2 <
        RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) T i →
      ∀ t : ℕ, T ≤ t →
        Beats (patienceRule p.β (1 / 2)) pay
          (RepeatedComputeIssuanceVoting.votePath
            (UnequalPatienceComputeVoting.toRepeated p) t) c' c) ∧
    (∀ cc : ℝ, 0 < cc → (∀ j, p.β j = cc) →
      (∀ x : I → ℝ,
        Beats (patienceRule p.β (1 / 2)) pay x c' c ↔
          Beats majorityRule pay x c' c) ∧
      UnequalPatienceComputeVoting.patientSet p = Finset.univ) := by
  have hcap := (UnequalPatienceComputeVoting.eventual_rule_capture
    p hγ hlo0 hlo1 hβ hx0 hi0 hmax).1
  have hsimplex := (UnequalPatienceComputeVoting.patience_path
    p hγ hlo0 hlo1 hβ hx0).1
  constructor
  · intro T hT t ht
    have hshare : 1 / 2 <
        RepeatedComputeIssuanceVoting.votePath
          (UnequalPatienceComputeVoting.toRepeated p) t i :=
      ((hcap T hT).1 t ht).2
    set x := RepeatedComputeIssuanceVoting.votePath
      (UnequalPatienceComputeVoting.toRepeated p) t with hxdef
    refine ⟨{i}, ?_, fun j hj => ?_⟩
    · have hw : (patienceRule p.β (1 / 2)).weights x
          = fun j => p.β j * x j := by
        funext j
        show max (p.β j) 0 * x j = p.β j * x j
        rw [max_eq_left (le_of_lt (hβ j))]
      rw [hw]
      change VotingPower.Decisive (fun j => p.β j * x j) (1 / 2) {i}
      unfold VotingPower.Decisive VotingPower.weight
      rw [Finset.sum_singleton]
      have htot : ∑ j, p.β j * x j ≤ p.β i := by
        calc ∑ j, p.β j * x j
            ≤ ∑ j, p.β i * x j := by
              apply Finset.sum_le_sum
              intro j _
              apply mul_le_mul_of_nonneg_right _ ((hsimplex t).1 j)
              by_cases hji : j = i
              · subst hji; exact le_refl _
              · exact le_of_lt (hmax j hji)
          _ = p.β i := by
              rw [← Finset.mul_sum, (hsimplex t).2, mul_one]
      have hown : p.β i / 2 < p.β i * x i := by
        have h := mul_lt_mul_of_pos_left hshare (hβ i)
        linarith
      linarith
    · rw [Finset.mem_singleton] at hj
      subst hj
      exact hpref
  · intro cc hcc hβeq
    constructor
    · intro x
      have hw : (patienceRule p.β (1 / 2)).weights x
          = fun j => cc * x j := by
        funext j
        show max (p.β j) 0 * x j = cc * x j
        rw [hβeq j, max_eq_left (le_of_lt hcc)]
      have key : ∀ a b : ℝ,
          (1 / 2) * (cc * a) < cc * b ↔ 1 / 2 * a < b := by
        intro a b
        have heq : (1 / 2 : ℝ) * (cc * a) = cc * (1 / 2 * a) := by
          ring
        rw [heq]
        exact ⟨fun h => lt_of_mul_lt_mul_left h hcc.le,
          fun h => mul_lt_mul_of_pos_left h hcc⟩
      constructor <;> rintro ⟨S, hdec, hprefS⟩
      · refine ⟨S, ?_, hprefS⟩
        rw [hw] at hdec
        change VotingPower.Decisive (fun j => cc * x j) (1 / 2) S
          at hdec
        unfold VotingPower.Decisive VotingPower.weight at hdec ⊢
        rw [← Finset.mul_sum, ← Finset.mul_sum] at hdec
        exact (key _ _).1 hdec
      · refine ⟨S, ?_, hprefS⟩
        rw [hw]
        change VotingPower.Decisive (fun j => cc * x j) (1 / 2) S
        unfold VotingPower.Decisive VotingPower.weight at hdec ⊢
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        exact (key _ _).2 hdec
    · exact (UnequalPatienceComputeVoting.equal_patience_regression
        p hγ hlo0 hlo1 hβ hx0 hcc hβeq).2.2.1

#print axioms VotingRulesOnMenu.patience_rule_capture

/-- Witness status quo: `lo = 0`, quota and amendment quota one
half, vote cap one. -/
noncomputable def witnessStatusQuo :
    ComputeConstitutionalAmendments.Constitution :=
  ⟨0, 1 / 2, 1 / 2, 1, 0, 0, 0, 0⟩

#print axioms VotingRulesOnMenu.witnessStatusQuo

/-- Witness challenger: differs from the status quo only in
`lo = 1`. -/
noncomputable def witnessChallenger :
    ComputeConstitutionalAmendments.Constitution :=
  ⟨1, 1 / 2, 1 / 2, 1, 0, 0, 0, 0⟩

#print axioms VotingRulesOnMenu.witnessChallenger

/-- Witness payoff: holder `0` gains `c.lo`, the others lose it,
so only the large holder prefers the challenger. -/
def witnessPay :
    ComputeConstitutionalAmendments.Constitution → Fin 3 → ℝ :=
  fun c i => if i = 0 then c.lo else -c.lo

#print axioms VotingRulesOnMenu.witnessPay

/-- Witness shares: one large holder, two small. -/
noncomputable def witnessShares : Fin 3 → ℝ := ![3 / 5, 1 / 5, 1 / 5]

#print axioms VotingRulesOnMenu.witnessShares

open Classical in
/-- **Non-vacuity witness, computed.** At the witness instance:
shares on the simplex, cap condition at `κ = 1/4`, `q = 1/2`;
majority beats challenger over status quo only (`{0}` weighs
`3/5 > 1/2`, preferring coalitions conversely weigh at most
`2/5`); supermajority at `3/4` beats neither way, both
constitutions unbeaten on the two-item menu; capped at `1/4`
(weights `![1/4, 1/5, 1/5]`, total `13/20`) challenger does not
beat (`1/4 ≤ 13/40`) but status quo beats challenger through
`{1, 2}` (`2/5 > 13/40`). -/
theorem voting_rules_witness :
    VotedOwnership.Simplex witnessShares ∧
    DynamicOwnershipVoteCaps.CapHolds (1 / 4) (1 / 2)
      witnessShares ∧
    Beats majorityRule witnessPay witnessShares
      witnessChallenger witnessStatusQuo ∧
    ¬ Beats majorityRule witnessPay witnessShares
      witnessStatusQuo witnessChallenger ∧
    ¬ Beats (supermajorityRule (3 / 4)) witnessPay witnessShares
      witnessChallenger witnessStatusQuo ∧
    ¬ Beats (supermajorityRule (3 / 4)) witnessPay witnessShares
      witnessStatusQuo witnessChallenger ∧
    Unbeaten (supermajorityRule (3 / 4)) witnessPay witnessShares
      ({witnessStatusQuo, witnessChallenger} :
        Finset ComputeConstitutionalAmendments.Constitution)
      witnessStatusQuo ∧
    Unbeaten (supermajorityRule (3 / 4)) witnessPay witnessShares
      ({witnessStatusQuo, witnessChallenger} :
        Finset ComputeConstitutionalAmendments.Constitution)
      witnessChallenger ∧
    ¬ Beats (cappedRule (1 / 4) (1 / 2)) witnessPay witnessShares
      witnessChallenger witnessStatusQuo ∧
    Beats (cappedRule (1 / 4) (1 / 2)) witnessPay witnessShares
      witnessStatusQuo witnessChallenger := by
  have hxnn : ∀ i, 0 ≤ witnessShares i := by
    intro i
    fin_cases i <;> norm_num [witnessShares]
  have htot : VotingPower.weight witnessShares Finset.univ = 1 := by
    norm_num [VotingPower.weight, Fin.sum_univ_three, witnessShares]
  have hw0 : VotingPower.weight witnessShares {0} = 3 / 5 := by
    norm_num [VotingPower.weight, witnessShares]
  have hw12 : VotingPower.weight witnessShares {1, 2} = 2 / 5 := by
    norm_num [VotingPower.weight, Finset.sum_pair, witnessShares]
  have hcapw : (cappedRule (1 / 4) (1 / 2) :
        VotingRule (Fin 3)).weights witnessShares
      = ![1 / 4, 1 / 5, 1 / 5] := by
    funext i
    fin_cases i <;>
      norm_num [cappedRule, witnessShares, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
  have hctot : VotingPower.weight
      ((cappedRule (1 / 4) (1 / 2) :
        VotingRule (Fin 3)).weights witnessShares)
      Finset.univ = 13 / 20 := by
    rw [hcapw]
    norm_num [VotingPower.weight, Fin.sum_univ_three]
  have hc0 : VotingPower.weight
      ((cappedRule (1 / 4) (1 / 2) :
        VotingRule (Fin 3)).weights witnessShares)
      {0} = 1 / 4 := by
    rw [hcapw]
    norm_num [VotingPower.weight]
  have hc12 : VotingPower.weight
      ((cappedRule (1 / 4) (1 / 2) :
        VotingRule (Fin 3)).weights witnessShares)
      {1, 2} = 2 / 5 := by
    rw [hcapw]
    norm_num [VotingPower.weight, Finset.sum_pair]
  have hsub1 : ∀ S : Finset (Fin 3),
      (∀ i ∈ S, witnessPay witnessStatusQuo i
        < witnessPay witnessChallenger i) → S ⊆ {0} := by
    intro S hS i hi
    have h := hS i hi
    by_contra hne
    rw [Finset.mem_singleton] at hne
    simp only [witnessPay, witnessStatusQuo, witnessChallenger,
      if_neg hne] at h
    norm_num at h
  have hsub0 : ∀ S : Finset (Fin 3),
      (∀ i ∈ S, witnessPay witnessChallenger i
        < witnessPay witnessStatusQuo i) → S ⊆ {1, 2} := by
    intro S hS i hi
    have h := hS i hi
    by_cases hi0 : i = 0
    · subst hi0
      simp only [witnessPay, witnessStatusQuo, witnessChallenger,
        if_pos rfl] at h
      norm_num at h
    · fin_cases i
      · exact absurd rfl hi0
      · simp
      · simp
  have hbound : ∀ (w : Fin 3 → ℝ) (S T : Finset (Fin 3)),
      (∀ i, 0 ≤ w i) → S ⊆ T →
      VotingPower.weight w S ≤ VotingPower.weight w T := by
    intro w S T hw hST
    unfold VotingPower.weight
    exact Finset.sum_le_sum_of_subset_of_nonneg hST
      fun i _ _ => hw i
  have hcnn : ∀ i, 0 ≤ (cappedRule (1 / 4) (1 / 2) :
        VotingRule (Fin 3)).weights witnessShares i :=
    fun i => (cappedRule (1 / 4) (1 / 2) : VotingRule (Fin 3)).weights_nonneg
      witnessShares hxnn i
  have hnot1 : ∀ q : ℝ, 3 / 5 ≤ q →
      ¬ Beats (supermajorityRule q) witnessPay witnessShares
        witnessChallenger witnessStatusQuo := by
    intro q hq ⟨S, hdec, hpref⟩
    change q * VotingPower.weight witnessShares Finset.univ
      < VotingPower.weight witnessShares S at hdec
    rw [htot] at hdec
    have hle := hbound witnessShares S {0} hxnn (hsub1 S hpref)
    rw [hw0] at hle
    linarith
  have hnot0 : ∀ q : ℝ, 2 / 5 ≤ q →
      ¬ Beats (supermajorityRule q) witnessPay witnessShares
        witnessStatusQuo witnessChallenger := by
    intro q hq ⟨S, hdec, hpref⟩
    change q * VotingPower.weight witnessShares Finset.univ
      < VotingPower.weight witnessShares S at hdec
    rw [htot] at hdec
    have hle := hbound witnessShares S {1, 2} hxnn (hsub0 S hpref)
    rw [hw12] at hle
    linarith
  refine ⟨⟨hxnn, by norm_num [Fin.sum_univ_three, witnessShares]⟩,
    ?_, ?_, ?_, hnot1 (3 / 4) (by norm_num),
    hnot0 (3 / 4) (by norm_num),
    ⟨by simp, fun c' hc' => ?_⟩, ⟨by simp, fun c' hc' => ?_⟩, ?_, ?_⟩
  · unfold DynamicOwnershipVoteCaps.CapHolds
    have hcapw' : DynamicOwnershipVoteCaps.cappedWeights (1 / 4)
          witnessShares
        = (cappedRule (1 / 4) (1 / 2) :
            VotingRule (Fin 3)).weights witnessShares := by
      funext i
      show min (witnessShares i) (1 / 4)
        = min (witnessShares i) (max (1 / 4) 0)
      norm_num
    rw [hcapw', hctot]
    norm_num
  · refine ⟨{0}, ?_, fun i hi => ?_⟩
    · change 1 / 2 * VotingPower.weight witnessShares Finset.univ
        < VotingPower.weight witnessShares {0}
      rw [htot, hw0]
      norm_num
    · rw [Finset.mem_singleton] at hi
      subst hi
      simp only [witnessPay, witnessStatusQuo, witnessChallenger,
        if_pos rfl]
      norm_num
  · exact hnot0 (1 / 2) (by norm_num)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with rfl | rfl
    · exact beats_irrefl (supermajorityRule (3 / 4) : VotingRule (Fin 3))
        witnessPay witnessShares
        (by show (0 : ℝ) ≤ 3 / 4; norm_num) hxnn witnessStatusQuo
    · exact hnot1 (3 / 4) (by norm_num)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
    rcases hc' with rfl | rfl
    · exact hnot0 (3 / 4) (by norm_num)
    · exact beats_irrefl (supermajorityRule (3 / 4) : VotingRule (Fin 3))
        witnessPay witnessShares
        (by show (0 : ℝ) ≤ 3 / 4; norm_num) hxnn witnessChallenger
  · rintro ⟨S, hdec, hpref⟩
    change 1 / 2 * VotingPower.weight
        ((cappedRule (1 / 4) (1 / 2) :
          VotingRule (Fin 3)).weights witnessShares) Finset.univ
      < VotingPower.weight
        ((cappedRule (1 / 4) (1 / 2) :
          VotingRule (Fin 3)).weights witnessShares) S at hdec
    rw [hctot] at hdec
    have hle := hbound _ S {0} hcnn (hsub1 S hpref)
    rw [hc0] at hle
    linarith
  · refine ⟨{1, 2}, ?_, fun i hi => ?_⟩
    · change 1 / 2 * VotingPower.weight
          ((cappedRule (1 / 4) (1 / 2) :
            VotingRule (Fin 3)).weights witnessShares) Finset.univ
        < VotingPower.weight
          ((cappedRule (1 / 4) (1 / 2) :
            VotingRule (Fin 3)).weights witnessShares) {1, 2}
      rw [hctot, hc12]
      norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;>
        simp only [witnessPay, witnessStatusQuo, witnessChallenger] <;>
        norm_num

#print axioms VotingRulesOnMenu.voting_rules_witness

/-- **NEGATIVE: the rule is not chosen.** One menu, one payoff,
one share profile, three verdicts: majority carries the
challenger, supermajority carries neither, capped carries the
status quo — "the menu prefers" is meaningless without naming the
rule. Transported boundaries: capped decisiveness still has a
veto player every decisive coalition contains (Stage 1231
`cap_not_decentralisation`); a blocking minority vetoes without
enacting at supermajority quota (Stage 1229
`blocking_minority_veto`); patience captures the rule although
every date's vote is sincere and share-weighted (Stage 1228
`patience_captures_rule`). Stage 1269 constrains the rule;
nothing here derives it. -/
theorem rule_choice_not_chosen :
    (Beats majorityRule witnessPay witnessShares
        witnessChallenger witnessStatusQuo ∧
      ¬ Beats (supermajorityRule (3 / 4)) witnessPay witnessShares
        witnessChallenger witnessStatusQuo ∧
      ¬ Beats (supermajorityRule (3 / 4)) witnessPay witnessShares
        witnessStatusQuo witnessChallenger ∧
      Beats (cappedRule (1 / 4) (1 / 2)) witnessPay witnessShares
        witnessStatusQuo witnessChallenger ∧
      ¬ Beats (cappedRule (1 / 4) (1 / 2)) witnessPay witnessShares
        witnessChallenger witnessStatusQuo) ∧
    (∀ S : Finset (Fin 3),
      VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) S →
      (0 : Fin 3) ∈ S) ∧
    (ComputeGovernanceCoalitions.Blocking ![2, 2, 3] (2 / 3) {2} ∧
      ¬ VotingPower.Decisive ![2, 2, 3] (2 / 3) {2} ∧
      ¬ VotingPower.Decisive ![2, 2, 3] (2 / 3)
        ({2} : Finset (Fin 3))ᶜ) ∧
    (∃ p : UnequalPatienceComputeVoting.PatienceVote (Fin 3),
      p.γ = 1 ∧ p.lo = 0 ∧ p.β = ![1, 1, 3] ∧
      p.x0 = ![3 / 10, 3 / 10, 2 / 5] ∧
      (∀ t, 1 ≤ t →
        RepeatedComputeIssuanceVoting.lamAt
          (UnequalPatienceComputeVoting.toRepeated p) t = 1)) := by
  obtain ⟨-, -, h1, -, h2, h3, -, -, h4, h5⟩ := voting_rules_witness
  refine ⟨⟨h1, h2, h3, h5, h4⟩,
    DynamicOwnershipVoteCaps.cap_not_decentralisation.2.2.2.2.1,
    ⟨(ComputeGovernanceCoalitions.blocking_minority_veto
        (ι := Fin 3)).2.1,
      (ComputeGovernanceCoalitions.blocking_minority_veto
        (ι := Fin 3)).2.2.1,
      (ComputeGovernanceCoalitions.blocking_minority_veto
        (ι := Fin 3)).2.2.2.1⟩,
    ?_⟩
  obtain ⟨p, hγ, hlo, hβ, hx0, -, -, hlam, -⟩ :=
    UnequalPatienceComputeVoting.patience_captures_rule
  exact ⟨p, hγ, hlo, hβ, hx0, hlam⟩

#print axioms VotingRulesOnMenu.rule_choice_not_chosen

end VotingRulesOnMenu
