/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VotingRulesOnMenu
import GovernanceFeedbackAndAmendment
import ComputeConstitutionalAmendments
import ContractGovernanceCorrespondence
import RepeatedComputeIssuanceVoting

/-!
# Amendment backward induction (Stage 1266)

Stage 1253's successor is one-step and myopic: the agenda proposal
is adopted when a decisive coalition strictly prefers its
current-date payoff, and the access successor is preference-blind.
Stage 1265 extracted the voting rule and the `Beats` comparison.
This stage is the milestone's engine: continuation values by
backward recursion over a finite horizon, adoption exactly when a
decisive coalition strictly prefers the proposal's continuation
payoff, status quo on indifference. Existence is by construction —
finite menu, finite horizon, deterministic transition given menu,
agenda, rule, share path and discount — and no fixed-point theorem
is invoked. That is what the finite horizon buys, and Stage 1241
`no_fake_convexity` is the boundary it respects: selection over a
finite menu, no convexification of rules.

**Timing convention, recorded.** An amendment adopted at date `t`
determines the date-`t` payoff: the continuation payoff of a
constitution `c'` at date `t` with `k` dates remaining after today
is today's Stage 1253 payoff under `c'` plus discounted
`govValue` at `k` from tomorrow. The terminal value at zero dates
remaining is zero. Constitution and access successors are chosen
simultaneously, each test holding the other component at its
current value. The access test is preference-based — a decisive
coalition must strictly prefer the proposed regime's continuation
— repairing Stage 1253's preference-blind access step; that change
is flagged here and in `myopic_regression`, whose exact recovery
of Stage 1253 is for the constitution component.

**Results.**

* `govValue_equations`: the recursion interface later stages
  cite — zero at zero remaining dates, and the successor form at
  `k + 1`.
* `adoption_iff_beats_continuation`: the successor adopts the
  agenda proposal exactly when it is in-menu and either is the
  status quo or `Beats` it in continuation payoff (Stage 1265
  `Beats` at the continuation payoff function); indifference
  keeps the status quo. The access component is the same statement
  at `AccessBeats`. The tie rule is a theorem, not a convention
  buried in a definition.
* `backward_induction_exists` (principal): for every initial
  in-menu constitution and access regime, the constructed path
  stays in-menu at every date, is `SubgamePerfect` in the
  agenda-bound sense defined here, and its discounted payoff sum
  equals `govValue` at the horizon. Agenda-bound means: at every
  date the successor is the adoption-test successor of the agenda
  proposal. It does not mean no in-menu constitution beats the
  status quo — the agenda may never propose the beating
  constitution, and `agenda_dependence` exhibits the gap. The
  open-menu notion is Stage 1267's `Unbeaten`, distinguished, not
  conflated.
* `myopic_regression`: at zero remaining dates the adoption test
  is Stage 1253's myopic condition, and at the capped rule with
  non-negative cap it is exactly Stage 1253 `ruleSuccessor`
  adoption for the constitution component — Stage 1253 is the
  one-date special case, proved. A singleton menu recovers the
  fixed rule. Stage 1227 `retaken_vote_not_stable` is transported:
  forward-looking adoption does not stabilise the constitution
  either, and the witness exhibits a flip `c0 → c1 → c0` under
  stated payoff channels and concentrating shares.
* NEGATIVE `agenda_dependence`: one menu, one rule, one payoff
  assignment, two agendas — swap versus identity — give different
  subgame-perfect paths and different values. Backward induction
  selects given agenda power; it does not dissolve it. Stage 1241
  `no_fake_convexity` is bundled: the midpoint rule is not a
  reachable successor, so no convex-valued existence argument
  repairs this.
* NEGATIVE `spe_not_unique_off_path`: with the identity agenda,
  changing the payoff channel at a constitution the agenda never
  proposes leaves the path and the value from the status quo
  unchanged and changes the value at that constitution. On-path
  play does not pin off-path values; no uniqueness is claimed
  anywhere in this stage.
* `backward_induction_witness`: the non-vacuity instance,
  computed in full. Two holders, equal shares, majority rule,
  discount one, horizon two. Game A: distribution channel `2 * lo`
  pays `1` per holder under the challenger and `0` under the
  status quo; the swap agenda adopts at date zero and the value
  is `2`. Game B: the challenger is myopically attractive at
  date zero (`5 / 2` against `2` per holder) but tomorrow's
  shares concentrate on the holder it hurts and the agenda never
  proposes a return, so forward-looking play refuses it — the
  horizon actually bites, which is what distinguishes this stage
  from Stage 1253. Game C: concentrating shares flip the
  constitution `c0 → c1 → c0`.

**Built on.** Stage 1265 `VotingRule`, `Beats`, `majorityRule`,
`cappedRule`, `beats_irrefl`; Stage 1253 `GovernanceMenu`,
`amendmentPayoff`, `ruleSuccessor`, `menu_successor_valid` (the
in-menu transport here is its successor argument at continuation
payoffs); Stage 1230 `Constitution`; Stage 1233 `AccessRegime`;
Stage 1241 `no_fake_convexity`; Stage 1227
`retaken_vote_not_stable`. No backward-induction or
continuation-value object existed in the base; Stages 1227/1228
are share-path dynamics under a fixed ballot rule, cited as
regressions only.

**Status.** PARTIAL. Menu, agenda, rule, share path, discount,
horizon and payoff channels are supplied; continuation values,
successor, path and subgame perfection are derived. The share
path is a named interface (Milestone 2's share map generates it
in Stage 1270), payoff channels remain supplied as in Stage 1253,
and the discount may be one: a finite horizon needs no
contraction, which is exactly why the infinite-horizon version is
harder. Two design forms were fixed at drafting and are recorded:
`govValue` takes the date explicitly (shares and payoffs are
dated, so a remaining-dates-only value would need the date
recovered by subtraction), and `SubgamePerfect` is the
agenda-bound notion, with the open-menu notion left to Stage 1267.

**Not claimed.** That the agenda, rule or channels are right;
that subgame-perfect play is unique, stable or unbeaten; that
governance equilibrium implies market clearing (Stage 1253
`median_blocks_clearing` stands); or anything about infinite
horizons.
-/

namespace AmendmentBackwardInduction

open Finset
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A governance game: the Stage 1253 menu (constitutions, access
regimes, agenda, payoff channels), the Stage 1265 voting rule, the
dated share path as a named interface, the discount factor and the
finite horizon. All supplied; what is derived is the play. -/
structure GovernanceGame (I : Type*) [Fintype I] [DecidableEq I] where
  menu : GovernanceFeedbackAndAmendment.GovernanceMenu I
  rule : VotingRulesOnMenu.VotingRule I
  shares : ℕ → I → ℝ
  discount : ℝ
  horizon : ℕ

#print axioms AmendmentBackwardInduction.GovernanceGame

/-- Access regime `r'` beats access regime `r` under `rule` at
continuation payoff `cont` and shares `x` when some decisive
coalition strictly prefers `r'`, member by member. The access
analogue of Stage 1265 `Beats`; Stage 1253's access successor had
no preference test at all. -/
def AccessBeats (rule : VotingRulesOnMenu.VotingRule I)
    (cont : ComputeParticipationAccessGovernance.AccessRegime I →
      I → ℝ)
    (x : I → ℝ)
    (r' r : ComputeParticipationAccessGovernance.AccessRegime I) :
    Prop :=
  ∃ S : Finset I,
    VotingPower.Decisive (rule.weights x) rule.quota S ∧
      ∀ i ∈ S, cont r i < cont r' i

#print axioms AmendmentBackwardInduction.AccessBeats

/-- One adoption step at continuation payoff `cont` and shares
`x`: the agenda proposal is adopted when it lies in the menu and
beats the status quo in continuation payoff; otherwise the status
quo stands. Constitution and access tests are simultaneous, each
holding the other component at its current value. Indifference
keeps the status quo — the tie rule. -/
noncomputable def adoptStep (game : GovernanceGame I)
    (cont : ComputeConstitutionalAmendments.Constitution →
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    ComputeConstitutionalAmendments.Constitution ×
      ComputeParticipationAccessGovernance.AccessRegime I :=
  (if game.menu.agenda c ∈ game.menu.constitutions ∧
      VotingRulesOnMenu.Beats game.rule (fun c' i => cont c' r i) x
        (game.menu.agenda c) c
    then game.menu.agenda c else c,
   if game.menu.agendaAccess r ∈ game.menu.accessRegimes ∧
      AccessBeats game.rule (fun r' i => cont c r' i) x
        (game.menu.agendaAccess r) r
    then game.menu.agendaAccess r else r)

#print axioms AmendmentBackwardInduction.adoptStep

/-- Continuation value by backward recursion on remaining dates:
`govValue game k t c r i` is holder `i`'s payoff with `k` dates
remaining from date `t`, current rule `(c, r)`, adoption-test play
thereafter. Zero dates remaining is zero; at `k + 1` the
successor is chosen by the adoption test at continuation payoffs
(today's payoff under the candidate constitution plus discounted
value from tomorrow), and the value is the chosen continuation
payoff. The date is explicit because shares and payoffs are
dated. -/
noncomputable def govValue (game : GovernanceGame I) :
    ℕ → ℕ → ComputeConstitutionalAmendments.Constitution →
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ
  | 0 => fun _ _ _ _ => 0
  | k + 1 => fun t c r i =>
      let cont : ComputeConstitutionalAmendments.Constitution →
          ComputeParticipationAccessGovernance.AccessRegime I →
          I → ℝ :=
        fun c' r' j =>
          GovernanceFeedbackAndAmendment.amendmentPayoff game.menu
              (game.shares t) c' j
            + game.discount * govValue game k (t + 1) c' r' j
      cont (adoptStep game cont (game.shares t) c r).1
        (adoptStep game cont (game.shares t) c r).2 i

#print axioms AmendmentBackwardInduction.govValue

/-- The continuation payoff of candidate rule `(c', r')` at date
`t` with `k` dates remaining after today: today's Stage 1253
payoff under `c'` plus discounted continuation value from
tomorrow. This is the payoff function the adoption test compares. -/
noncomputable def continuationPayoff (game : GovernanceGame I)
    (t k : ℕ)
    (c' : ComputeConstitutionalAmendments.Constitution)
    (r' : ComputeParticipationAccessGovernance.AccessRegime I)
    (i : I) : ℝ :=
  GovernanceFeedbackAndAmendment.amendmentPayoff game.menu
      (game.shares t) c' i
    + game.discount * govValue game k (t + 1) c' r' i

#print axioms AmendmentBackwardInduction.continuationPayoff

/-- The backward-induction successor at date `t` with `k` dates
remaining after today: the adoption step at continuation
payoffs. -/
noncomputable def govSuccessor (game : GovernanceGame I)
    (t k : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    ComputeConstitutionalAmendments.Constitution ×
      ComputeParticipationAccessGovernance.AccessRegime I :=
  adoptStep game (continuationPayoff game t k) (game.shares t) c r

#print axioms AmendmentBackwardInduction.govSuccessor

/-- The constructed governance path from date `t` with `k` dates
remaining, initial rule `(c, r)`: each step is the
backward-induction successor, remaining dates counting down. Past
the horizon the successor is still defined (zero remaining dates,
myopic test), so the path is total. -/
noncomputable def govPathFrom (game : GovernanceGame I)
    (t k : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    ℕ → ComputeConstitutionalAmendments.Constitution ×
      ComputeParticipationAccessGovernance.AccessRegime I
  | 0 => (c, r)
  | s + 1 => govSuccessor game (t + s) (k - s - 1)
      (govPathFrom game t k c r s).1
      (govPathFrom game t k c r s).2

#print axioms AmendmentBackwardInduction.govPathFrom

/-- The constructed governance path from date zero over the game's
horizon. -/
noncomputable def govPath (game : GovernanceGame I)
    (c0 : ComputeConstitutionalAmendments.Constitution)
    (r0 : ComputeParticipationAccessGovernance.AccessRegime I) :
    ℕ → ComputeConstitutionalAmendments.Constitution ×
      ComputeParticipationAccessGovernance.AccessRegime I :=
  govPathFrom game 0 game.horizon c0 r0

#print axioms AmendmentBackwardInduction.govPath

/-- Subgame perfection, agenda-bound form: at every date before
the horizon, the path's successor is the adoption-test successor
of the agenda proposal, with adoption exactly under the
continuation `Beats` test and the status-quo tie rule. This does
not assert that no in-menu constitution beats the status quo —
the agenda may never propose it. The open-menu notion is Stage
1267's `Unbeaten`. -/
def SubgamePerfect (game : GovernanceGame I)
    (path : ℕ → ComputeConstitutionalAmendments.Constitution ×
      ComputeParticipationAccessGovernance.AccessRegime I) : Prop :=
  ∀ t, t < game.horizon →
    path (t + 1) = govSuccessor game t (game.horizon - t - 1)
        (path t).1 (path t).2 ∧
    ((path (t + 1)).1 = game.menu.agenda (path t).1 ↔
      game.menu.agenda (path t).1 ∈ game.menu.constitutions ∧
      (game.menu.agenda (path t).1 = (path t).1 ∨
        VotingRulesOnMenu.Beats game.rule
          (fun c' i => continuationPayoff game t
            (game.horizon - t - 1) c' (path t).2 i)
          (game.shares t) (game.menu.agenda (path t).1)
          (path t).1)) ∧
    ((path (t + 1)).2 = game.menu.agendaAccess (path t).2 ↔
      game.menu.agendaAccess (path t).2 ∈ game.menu.accessRegimes ∧
      (game.menu.agendaAccess (path t).2 = (path t).2 ∨
        AccessBeats game.rule
          (fun r' i => continuationPayoff game t
            (game.horizon - t - 1) (path t).1 r' i)
          (game.shares t) (game.menu.agendaAccess (path t).2)
          (path t).2))

#print axioms AmendmentBackwardInduction.SubgamePerfect

/-- **Recursion equations.** Zero remaining dates is zero; at
`k + 1` the value is the continuation payoff of the
backward-induction successor. These equations are the interface
Stages 1267–1270 cite. -/
theorem govValue_equations (game : GovernanceGame I) (k t : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (i : I) :
    govValue game 0 t c r i = 0 ∧
    govValue game (k + 1) t c r i =
      continuationPayoff game t k
        (govSuccessor game t k c r).1
        (govSuccessor game t k c r).2 i :=
  ⟨rfl, rfl⟩

#print axioms AmendmentBackwardInduction.govValue_equations

/-- **Adoption exactly under the continuation beats test.** The
successor constitution is the agenda proposal exactly when the
proposal is in-menu and either is the status quo or beats it in
continuation payoff; when the proposal does not beat the status
quo the status quo stands, indifference included. The access
component is the same statement at `AccessBeats` — preference-
based, repairing Stage 1253's preference-blind access step. The
in-menu hypotheses are load-bearing: an agenda proposing the
status quo itself outside the menu would make the successor equal
the proposal with the membership clause false. -/
theorem adoption_iff_beats_continuation (game : GovernanceGame I)
    (t k : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (hc : c ∈ game.menu.constitutions)
    (hr : r ∈ game.menu.accessRegimes) :
    ((govSuccessor game t k c r).1 = game.menu.agenda c ↔
      game.menu.agenda c ∈ game.menu.constitutions ∧
      (game.menu.agenda c = c ∨
        VotingRulesOnMenu.Beats game.rule
          (fun c' i => continuationPayoff game t k c' r i)
          (game.shares t) (game.menu.agenda c) c)) ∧
    ((govSuccessor game t k c r).2 = game.menu.agendaAccess r ↔
      game.menu.agendaAccess r ∈ game.menu.accessRegimes ∧
      (game.menu.agendaAccess r = r ∨
        AccessBeats game.rule
          (fun r' i => continuationPayoff game t k c r' i)
          (game.shares t) (game.menu.agendaAccess r) r)) ∧
    (¬ VotingRulesOnMenu.Beats game.rule
        (fun c' i => continuationPayoff game t k c' r i)
        (game.shares t) (game.menu.agenda c) c →
      (govSuccessor game t k c r).1 = c) ∧
    (¬ AccessBeats game.rule
        (fun r' i => continuationPayoff game t k c r' i)
        (game.shares t) (game.menu.agendaAccess r) r →
      (govSuccessor game t k c r).2 = r) := by
  unfold govSuccessor adoptStep
  by_cases h1 : game.menu.agenda c ∈ game.menu.constitutions ∧
      VotingRulesOnMenu.Beats game.rule
        (fun c' i => continuationPayoff game t k c' r i)
        (game.shares t) (game.menu.agenda c) c
  · by_cases h2 : game.menu.agendaAccess r ∈
        game.menu.accessRegimes ∧
        AccessBeats game.rule
          (fun r' i => continuationPayoff game t k c r' i)
          (game.shares t) (game.menu.agendaAccess r) r
    · rw [ite_eq_left h1, ite_eq_left h2]
      exact ⟨⟨fun _ => ⟨h1.1, Or.inr h1.2⟩, fun _ => rfl⟩,
        ⟨fun _ => ⟨h2.1, Or.inr h2.2⟩, fun _ => rfl⟩,
        fun h => absurd h1.2 h, fun h => absurd h2.2 h⟩
    · rw [ite_eq_left h1, ite_eq_right h2]
      refine ⟨⟨fun _ => ⟨h1.1, Or.inr h1.2⟩, fun _ => rfl⟩,
        ⟨fun h => ⟨h ▸ hr, Or.inl h.symm⟩, fun h => ?_⟩,
        fun h => absurd h1.2 h, fun _ => rfl⟩
      obtain ⟨hmem, he | hb⟩ := h
      · exact he.symm
      · exact absurd ⟨hmem, hb⟩ h2
  · by_cases h2 : game.menu.agendaAccess r ∈
        game.menu.accessRegimes ∧
        AccessBeats game.rule
          (fun r' i => continuationPayoff game t k c r' i)
          (game.shares t) (game.menu.agendaAccess r) r
    · rw [ite_eq_right h1, ite_eq_left h2]
      refine ⟨⟨fun h => ⟨h ▸ hc, Or.inl h.symm⟩, fun h => ?_⟩,
        ⟨fun _ => ⟨h2.1, Or.inr h2.2⟩, fun _ => rfl⟩,
        fun _ => rfl, fun h => absurd h2.2 h⟩
      obtain ⟨hmem, he | hb⟩ := h
      · exact he.symm
      · exact absurd ⟨hmem, hb⟩ h1
    · rw [ite_eq_right h1, ite_eq_right h2]
      refine ⟨⟨fun h => ⟨h ▸ hc, Or.inl h.symm⟩, fun h => ?_⟩,
        ⟨fun h => ⟨h ▸ hr, Or.inl h.symm⟩, fun h => ?_⟩,
        fun _ => rfl, fun _ => rfl⟩
      · obtain ⟨hmem, he | hb⟩ := h
        · exact he.symm
        · exact absurd ⟨hmem, hb⟩ h1
      · obtain ⟨hmem, he | hb⟩ := h
        · exact he.symm
        · exact absurd ⟨hmem, hb⟩ h2

#print axioms AmendmentBackwardInduction.adoption_iff_beats_continuation

/-- **Successor stays in-menu.** The backward-induction successor
of an in-menu rule is in-menu, constitution and access regime —
Stage 1253 `menu_successor_valid`'s argument at continuation
payoffs, so governance ranges on the whole menu transport along
the path. -/
theorem successor_in_menu (game : GovernanceGame I) (t k : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (hc : c ∈ game.menu.constitutions)
    (hr : r ∈ game.menu.accessRegimes) :
    (govSuccessor game t k c r).1 ∈ game.menu.constitutions ∧
    (govSuccessor game t k c r).2 ∈ game.menu.accessRegimes := by
  unfold govSuccessor adoptStep
  by_cases h1 : game.menu.agenda c ∈ game.menu.constitutions ∧
      VotingRulesOnMenu.Beats game.rule
        (fun c' i => continuationPayoff game t k c' r i)
        (game.shares t) (game.menu.agenda c) c
  · by_cases h2 : game.menu.agendaAccess r ∈
        game.menu.accessRegimes ∧
        AccessBeats game.rule
          (fun r' i => continuationPayoff game t k c r' i)
          (game.shares t) (game.menu.agendaAccess r) r
    · rw [ite_eq_left h1, ite_eq_left h2]
      exact ⟨h1.1, h2.1⟩
    · rw [ite_eq_left h1, ite_eq_right h2]
      exact ⟨h1.1, hr⟩
  · by_cases h2 : game.menu.agendaAccess r ∈
        game.menu.accessRegimes ∧
        AccessBeats game.rule
          (fun r' i => continuationPayoff game t k c r' i)
          (game.shares t) (game.menu.agendaAccess r) r
    · rw [ite_eq_right h1, ite_eq_left h2]
      exact ⟨hc, h2.1⟩
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact ⟨hc, hr⟩

#print axioms AmendmentBackwardInduction.successor_in_menu

/-- Path shift: stepping once from `k + 1` remaining dates is the
path from tomorrow at `k` remaining dates starting at the
successor. The induction step of the value-sum identity. -/
theorem pathFrom_succ_shift (game : GovernanceGame I) :
    ∀ (s t k : ℕ)
      (c : ComputeConstitutionalAmendments.Constitution)
      (r : ComputeParticipationAccessGovernance.AccessRegime I),
      s ≤ k →
      govPathFrom game t (k + 1) c r (s + 1) =
        govPathFrom game (t + 1) k
          (govSuccessor game t k c r).1
          (govSuccessor game t k c r).2 s := by
  intro s
  induction s with
  | zero =>
    intro t k c r _
    show govSuccessor game t k c r =
      ((govSuccessor game t k c r).1, (govSuccessor game t k c r).2)
    exact (Prod.eta (govSuccessor game t k c r)).symm
  | succ s ih =>
    intro t k c r hs
    have hs' : s ≤ k := by omega
    show govSuccessor game (t + (s + 1)) (k + 1 - (s + 1) - 1)
        (govPathFrom game t (k + 1) c r (s + 1)).1
        (govPathFrom game t (k + 1) c r (s + 1)).2 =
      govSuccessor game (t + 1 + s) (k - s - 1)
        (govPathFrom game (t + 1) k
          (govSuccessor game t k c r).1
          (govSuccessor game t k c r).2 s).1
        (govPathFrom game (t + 1) k
          (govSuccessor game t k c r).1
          (govSuccessor game t k c r).2 s).2
    rw [ih t k c r hs',
      show t + (s + 1) = t + 1 + s from by omega,
      show k + 1 - (s + 1) - 1 = k - s - 1 from by omega]

#print axioms AmendmentBackwardInduction.pathFrom_succ_shift

/-- **Value is the discounted payoff sum along the path.** With
`k` dates remaining from date `t`, `govValue` is the discounted
sum of date payoffs under the successor constitution each date —
the amendment adopted at a date determines that date's payoff,
per the timing convention. -/
theorem value_eq_sum (game : GovernanceGame I) :
    ∀ (k t : ℕ)
      (c : ComputeConstitutionalAmendments.Constitution)
      (r : ComputeParticipationAccessGovernance.AccessRegime I)
      (i : I),
      govValue game k t c r i =
        ∑ s ∈ Finset.range k, game.discount ^ s *
          GovernanceFeedbackAndAmendment.amendmentPayoff game.menu
            (game.shares (t + s))
            (govPathFrom game t k c r (s + 1)).1 i := by
  intro k
  induction k with
  | zero =>
    intro t c r i
    rw [(govValue_equations game 0 t c r i).1]
    simp
  | succ k ih =>
    intro t c r i
    rw [(govValue_equations game k t c r i).2]
    unfold continuationPayoff
    rw [ih (t + 1) (govSuccessor game t k c r).1
      (govSuccessor game t k c r).2 i,
      Finset.sum_range_succ', Finset.mul_sum]
    conv_rhs => rw [add_comm]
    congr 1
    · show GovernanceFeedbackAndAmendment.amendmentPayoff game.menu
          (game.shares t) (govSuccessor game t k c r).1 i =
        game.discount ^ 0 *
          GovernanceFeedbackAndAmendment.amendmentPayoff game.menu
            (game.shares (t + 0))
            (govPathFrom game t (k + 1) c r (0 + 1)).1 i
      have hpath1 : govPathFrom game t (k + 1) c r (0 + 1) =
          govSuccessor game t k c r := rfl
      rw [hpath1]
      simp
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_range] at hs
      rw [pathFrom_succ_shift game (s + 1) t k c r (by omega),
        show t + (s + 1) = t + 1 + s from by omega, pow_succ']
      ring

#print axioms AmendmentBackwardInduction.value_eq_sum

/-- **Backward induction exists (principal).** For every initial
in-menu constitution and access regime, the constructed path
stays in-menu at every date, is subgame-perfect in the
agenda-bound sense, and its discounted payoff sum equals
`govValue` at the horizon. Existence by construction: finite
menu, finite horizon, deterministic adoption test — no fixed-point
theorem, no convexification. Agenda, rule, channels and share
path remain supplied, and the path is the one those supplied
objects select, not a uniqueness claim. -/
theorem backward_induction_exists (game : GovernanceGame I)
    (c0 : ComputeConstitutionalAmendments.Constitution)
    (r0 : ComputeParticipationAccessGovernance.AccessRegime I)
    (hc0 : c0 ∈ game.menu.constitutions)
    (hr0 : r0 ∈ game.menu.accessRegimes) :
    (∀ t, (govPath game c0 r0 t).1 ∈ game.menu.constitutions ∧
      (govPath game c0 r0 t).2 ∈ game.menu.accessRegimes) ∧
    SubgamePerfect game (govPath game c0 r0) ∧
    ∀ i, govValue game game.horizon 0 c0 r0 i =
      ∑ s ∈ Finset.range game.horizon, game.discount ^ s *
        GovernanceFeedbackAndAmendment.amendmentPayoff game.menu
          (game.shares s) (govPath game c0 r0 (s + 1)).1 i := by
  have hmenu : ∀ t, (govPath game c0 r0 t).1 ∈
        game.menu.constitutions ∧
      (govPath game c0 r0 t).2 ∈ game.menu.accessRegimes := by
    intro t
    induction t with
    | zero => exact ⟨hc0, hr0⟩
    | succ t ih =>
      show (govSuccessor game (0 + t) (game.horizon - t - 1)
          (govPath game c0 r0 t).1 (govPath game c0 r0 t).2).1 ∈
            game.menu.constitutions ∧
        (govSuccessor game (0 + t) (game.horizon - t - 1)
          (govPath game c0 r0 t).1 (govPath game c0 r0 t).2).2 ∈
            game.menu.accessRegimes
      exact successor_in_menu game (0 + t) (game.horizon - t - 1)
        (govPath game c0 r0 t).1 (govPath game c0 r0 t).2 ih.1 ih.2
  refine ⟨hmenu, ?_, ?_⟩
  · intro t ht
    have hstep : govPath game c0 r0 (t + 1) =
        govSuccessor game t (game.horizon - t - 1)
          (govPath game c0 r0 t).1 (govPath game c0 r0 t).2 := by
      show govSuccessor game (0 + t) (game.horizon - t - 1)
          (govPath game c0 r0 t).1 (govPath game c0 r0 t).2 =
        govSuccessor game t (game.horizon - t - 1)
          (govPath game c0 r0 t).1 (govPath game c0 r0 t).2
      rw [zero_add]
    have hadopt := adoption_iff_beats_continuation game t
      (game.horizon - t - 1) (govPath game c0 r0 t).1
      (govPath game c0 r0 t).2 (hmenu t).1 (hmenu t).2
    refine ⟨hstep, ?_, ?_⟩
    · rw [hstep]
      exact hadopt.1
    · rw [hstep]
      exact hadopt.2.1
  · intro i
    rw [value_eq_sum game game.horizon 0 c0 r0 i]
    apply Finset.sum_congr rfl
    intro s _
    simp only [zero_add, govPath]

#print axioms AmendmentBackwardInduction.backward_induction_exists

/-- **Myopic regression.** At zero remaining dates the adoption
test is the current-date payoff test; at the capped rule with
non-negative cap that test is exactly Stage 1253 `ruleSuccessor`
adoption for the constitution component, so Stage 1253 is the
one-date special case. The access component differs by design:
preference-based here, preference-blind in Stage 1253. A
singleton menu recovers the fixed rule at every remaining
horizon. Stage 1227's retaken-vote flip transports: sincere
date-by-date voting does not stabilise the rule, and the witness
below exhibits the constitution flipping under forward-looking
play. -/
theorem myopic_regression :
    (∀ (game : GovernanceGame I) (t : ℕ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (r : ComputeParticipationAccessGovernance.AccessRegime I),
      c ∈ game.menu.constitutions →
      r ∈ game.menu.accessRegimes →
      ((govSuccessor game t 0 c r).1 = game.menu.agenda c ↔
        game.menu.agenda c ∈ game.menu.constitutions ∧
        (game.menu.agenda c = c ∨
          VotingRulesOnMenu.Beats game.rule
            (fun c' i =>
              GovernanceFeedbackAndAmendment.amendmentPayoff
                game.menu (game.shares t) c' i)
            (game.shares t) (game.menu.agenda c) c))) ∧
    (∀ (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
        (x : I → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (r : ComputeParticipationAccessGovernance.AccessRegime I),
      0 ≤ c.voteCap → c ∈ menu.constitutions →
      ((GovernanceFeedbackAndAmendment.ruleSuccessor menu x c r).1 =
          menu.agenda c ↔
        menu.agenda c ∈ menu.constitutions ∧
        (menu.agenda c = c ∨
          VotingRulesOnMenu.Beats
            (VotingRulesOnMenu.cappedRule c.voteCap c.amendQuota)
            (fun c' i =>
              GovernanceFeedbackAndAmendment.amendmentPayoff
                menu x c' i)
            x (menu.agenda c) c))) ∧
    (∀ (game : GovernanceGame I) (t k : ℕ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (r : ComputeParticipationAccessGovernance.AccessRegime I),
      game.menu.constitutions = {c} →
      (govSuccessor game t k c r).1 = c) ∧
    (∃ v : RepeatedComputeIssuanceVoting.RepeatedVote (Fin 3),
      RepeatedComputeIssuanceVoting.lamAt v 0 = 0 ∧
      RepeatedComputeIssuanceVoting.lamAt v 1 = 1 ∧
      RepeatedComputeIssuanceVoting.lamAt v 2 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro game t c r hc hr
    have h := (adoption_iff_beats_continuation game t 0 c r hc hr).1
    have hpay : (fun c' i => continuationPayoff game t 0 c' r i) =
        fun c' i =>
          GovernanceFeedbackAndAmendment.amendmentPayoff game.menu
            (game.shares t) c' i := by
      funext c' i
      unfold continuationPayoff
      rw [show govValue game 0 (t + 1) c' r i = 0 from rfl]
      simp
    rwa [hpay] at h
  · intro menu x c r hcap hc
    unfold GovernanceFeedbackAndAmendment.ruleSuccessor
      VotingRulesOnMenu.Beats VotingRulesOnMenu.cappedRule
    have hweights :
        (fun i => min (x i) (max c.voteCap 0)) =
          DynamicOwnershipVoteCaps.cappedWeights c.voteCap x := by
      funext i
      unfold DynamicOwnershipVoteCaps.cappedWeights
        UnilateralControl.capped
      rw [max_eq_left hcap]
    by_cases h1 : menu.agenda c ∈ menu.constitutions ∧
        ∃ S : Finset I,
          VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights c.voteCap x)
            c.amendQuota S ∧
          ∀ i ∈ S,
            GovernanceFeedbackAndAmendment.amendmentPayoff menu x
                c i
              < GovernanceFeedbackAndAmendment.amendmentPayoff
                menu x (menu.agenda c) i
    · rw [ite_eq_left h1]
      refine ⟨fun _ => ⟨h1.1, Or.inr ?_⟩, fun _ => rfl⟩
      obtain ⟨S, hdec, hpref⟩ := h1.2
      exact ⟨S, by simpa [hweights] using hdec, hpref⟩
    · rw [ite_eq_right h1]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact ⟨h ▸ hc, Or.inl h.symm⟩
      · obtain ⟨hmem, he | hb⟩ := h
        · exact he.symm
        · obtain ⟨S, hdec, hpref⟩ := hb
          exact absurd ⟨hmem, S, by simpa [hweights] using hdec,
            hpref⟩ h1
  · intro game t k c r hmenu
    unfold govSuccessor adoptStep
    by_cases h1 : game.menu.agenda c ∈ game.menu.constitutions ∧
        VotingRulesOnMenu.Beats game.rule
          (fun c' i => continuationPayoff game t k c' r i)
          (game.shares t) (game.menu.agenda c) c
    · rw [ite_eq_left h1]
      have : game.menu.agenda c = c := by
        have hmem := h1.1
        rw [hmenu] at hmem
        exact Finset.mem_singleton.mp hmem
      exact this
    · rw [ite_eq_right h1]
  · obtain ⟨v, -, -, -, -, -, h0, h1, h2, -, -⟩ :=
      RepeatedComputeIssuanceVoting.retaken_vote_not_stable
    exact ⟨v, h0, h1, h2⟩

#print axioms AmendmentBackwardInduction.myopic_regression

/-- Witness status quo: `lo = 0`, quotas one half, vote cap one. -/
noncomputable def witnessC0 : ComputeConstitutionalAmendments.Constitution :=
  ⟨0, 1 / 2, 1 / 2, 1, 0, 0, 0, 0⟩

#print axioms AmendmentBackwardInduction.witnessC0

/-- Witness challenger: differs from the status quo only in
`lo = 1`, which the payoff channels read. -/
noncomputable def witnessC1 : ComputeConstitutionalAmendments.Constitution :=
  ⟨1, 1 / 2, 1 / 2, 1, 0, 0, 0, 0⟩

#print axioms AmendmentBackwardInduction.witnessC1

/-- Witness access regime: nobody authorised, quota one half. -/
noncomputable def witnessR :
    ComputeParticipationAccessGovernance.AccessRegime (Fin 2) :=
  ⟨∅, ∅, 1 / 2, 0⟩

#print axioms AmendmentBackwardInduction.witnessR

/-- Witness menu: two constitutions, one access regime, agenda
and channels as parameters so the witness games differ only in
what the theorems say they differ in. -/
noncomputable def witnessMenu
    (agenda : ComputeConstitutionalAmendments.Constitution →
      ComputeConstitutionalAmendments.Constitution)
    (dist accessVal :
      ComputeConstitutionalAmendments.Constitution → ℝ) :
    GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 2) where
  constitutions := {witnessC0, witnessC1}
  accessRegimes := {witnessR}
  agenda := agenda
  agendaAccess := id
  distribution := dist
  auditIncidence := fun _ => 0
  accessValue := accessVal

#print axioms AmendmentBackwardInduction.witnessMenu

/-- Swap agenda: always proposes the other witness constitution. -/
noncomputable def swapAgenda :
    ComputeConstitutionalAmendments.Constitution →
      ComputeConstitutionalAmendments.Constitution :=
  fun c => if c = witnessC0 then witnessC1 else witnessC0

#print axioms AmendmentBackwardInduction.swapAgenda

/-- Witness game A: distribution channel `2 * lo`, so the
challenger pays each holder `1` at equal shares and the status
quo pays `0`; swap agenda, majority rule, discount one, horizon
two. -/
noncomputable def witnessGameA : GovernanceGame (Fin 2) where
  menu := witnessMenu swapAgenda (fun c => 2 * c.lo) (fun _ => 0)
  rule := VotingRulesOnMenu.majorityRule
  shares := fun _ => ![1 / 2, 1 / 2]
  discount := 1
  horizon := 2

#print axioms AmendmentBackwardInduction.witnessGameA

/-- Witness game B: distribution channel `4 * (1 - lo)` and
access value `(5 / 2) * lo`, so at equal shares the challenger
pays `5 / 2` against the status quo's `2` per holder, but at
shares `![1, 0]` it pays `5 / 2` against `4` to the holder who
then decides alone. Agenda always proposes the challenger — no
return is ever proposed. Shares concentrate after date zero. -/
noncomputable def witnessGameB : GovernanceGame (Fin 2) where
  menu := witnessMenu (fun _ => witnessC1)
    (fun c => 4 * (1 - c.lo)) (fun c => 5 / 2 * c.lo)
  rule := VotingRulesOnMenu.majorityRule
  shares := fun t => if t = 0 then ![1 / 2, 1 / 2] else ![1, 0]
  discount := 1
  horizon := 2

#print axioms AmendmentBackwardInduction.witnessGameB

/-- Witness game C: game B's channels, swap agenda, shares
flipping between the two holders. The constitution flips with
them. -/
noncomputable def witnessGameC : GovernanceGame (Fin 2) where
  menu := witnessMenu swapAgenda
    (fun c => 4 * (1 - c.lo)) (fun c => 5 / 2 * c.lo)
  rule := VotingRulesOnMenu.majorityRule
  shares := fun t => if t = 0 then ![1 / 2, 1 / 2] else ![1, 0]
  discount := 1
  horizon := 2

#print axioms AmendmentBackwardInduction.witnessGameC

/-- Witness game A with the identity agenda: the challenger is
never proposed. -/
noncomputable def witnessGameAId : GovernanceGame (Fin 2) where
  menu := witnessMenu id (fun c => 2 * c.lo) (fun _ => 0)
  rule := VotingRulesOnMenu.majorityRule
  shares := fun _ => ![1 / 2, 1 / 2]
  discount := 1
  horizon := 2

#print axioms AmendmentBackwardInduction.witnessGameAId

/-- Witness game A with identity agenda and doubled distribution
channel at the challenger: the off-path value moves, on-path play
does not. -/
noncomputable def witnessGameAId' : GovernanceGame (Fin 2) where
  menu := witnessMenu id (fun c => 4 * c.lo) (fun _ => 0)
  rule := VotingRulesOnMenu.majorityRule
  shares := fun _ => ![1 / 2, 1 / 2]
  discount := 1
  horizon := 2

#print axioms AmendmentBackwardInduction.witnessGameAId'

/-- At equal shares under majority rule, a constitution preferred
by every holder beats the status quo: the whole electorate is
decisive. -/
theorem beats_majority_half_of_forall
    (pay : ComputeConstitutionalAmendments.Constitution →
      Fin 2 → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution)
    (h : ∀ i, pay c i < pay c' i) :
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule pay
      ![1 / 2, 1 / 2] c' c := by
  refine ⟨Finset.univ, ?_, fun i _ => h i⟩
  unfold VotingPower.Decisive VotingPower.weight
    VotingRulesOnMenu.majorityRule
  norm_num [Fin.sum_univ_two]

#print axioms AmendmentBackwardInduction.beats_majority_half_of_forall

/-- At equal shares under majority rule, only the whole
electorate is decisive, so one holder not strictly preferring the
challenger blocks the beat. -/
theorem not_beats_majority_half
    (pay : ComputeConstitutionalAmendments.Constitution →
      Fin 2 → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution)
    (h : ¬ pay c 0 < pay c' 0 ∨ ¬ pay c 1 < pay c' 1) :
    ¬ VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule pay
      ![1 / 2, 1 / 2] c' c := by
  rintro ⟨S, hdec, hpref⟩
  have hS : S = Finset.univ := by
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_of_forall hall)
    have hsub : S ⊆ Finset.univ \ {i} := by
      intro j hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact fun hji => hi (hji ▸ hj)
    have hweight : VotingPower.weight ![1 / 2, 1 / 2] S ≤ 1 / 2 := by
      have hle : ∑ j ∈ S, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j ≤
          ∑ j ∈ Finset.univ \ {i}, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ => by fin_cases j <;> norm_num)
      have hcompl : ∑ j ∈ Finset.univ \ {i},
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 1 / 2 := by
        have hsdiff := Finset.sum_sdiff
          (Finset.subset_univ {i})
          (f := (![1 / 2, 1 / 2] : Fin 2 → ℝ))
        have huniv : ∑ j ∈ Finset.univ,
            (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 1 := by
          norm_num [Fin.sum_univ_two]
        have hsing : ∑ j ∈ {i}, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j
            = 1 / 2 := by
          rw [Finset.sum_singleton]
          fin_cases i <;> norm_num
        rw [huniv, hsing] at hsdiff
        linarith
      unfold VotingPower.weight
      rw [hcompl] at hle
      exact hle
    unfold VotingPower.Decisive VotingPower.weight
      VotingRulesOnMenu.majorityRule at hdec
    norm_num [Fin.sum_univ_two] at hdec
    unfold VotingPower.weight at hweight
    linarith
  subst hS
  cases h with
  | inl h0 => exact h0 (hpref 0 (Finset.mem_univ 0))
  | inr h1 => exact h1 (hpref 1 (Finset.mem_univ 1))

#print axioms AmendmentBackwardInduction.not_beats_majority_half

/-- At shares `![1, 0]` under majority rule, holder `0` alone
decides: the challenger beats the status quo exactly through
holder `0`'s strict preference. -/
theorem beats_majority_one_zero_iff
    (pay : ComputeConstitutionalAmendments.Constitution →
      Fin 2 → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution) :
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule pay
        ![1, 0] c' c ↔
      pay c 0 < pay c' 0 := by
  constructor
  · rintro ⟨S, hdec, hpref⟩
    have h0 : (0 : Fin 2) ∈ S := by
      by_contra h0
      have hsub : S ⊆ {1} := by
        intro j hj
        fin_cases j
        · exact absurd hj h0
        · exact Finset.mem_singleton_self 1
      have hweight : VotingPower.weight ![1, 0] S ≤ 0 := by
        have hle : ∑ j ∈ S, (![1, 0] : Fin 2 → ℝ) j ≤
            ∑ j ∈ {1}, (![1, 0] : Fin 2 → ℝ) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ => by fin_cases j <;> norm_num)
        unfold VotingPower.weight
        calc ∑ j ∈ S, (![1, 0] : Fin 2 → ℝ) j
            ≤ ∑ j ∈ {1}, (![1, 0] : Fin 2 → ℝ) j := hle
          _ = 0 := by norm_num
      unfold VotingPower.Decisive VotingPower.weight
        VotingRulesOnMenu.majorityRule at hdec
      norm_num [Fin.sum_univ_two] at hdec
      unfold VotingPower.weight at hweight
      linarith
    exact hpref 0 h0
  · intro h
    refine ⟨{0}, ?_, ?_⟩
    · unfold VotingPower.Decisive VotingPower.weight
        VotingRulesOnMenu.majorityRule
      norm_num [Fin.sum_univ_two]
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      exact h

#print axioms AmendmentBackwardInduction.beats_majority_one_zero_iff

/-- At shares `![0, 1]` under majority rule, holder `1` alone
decides. -/
theorem beats_majority_zero_one_iff
    (pay : ComputeConstitutionalAmendments.Constitution →
      Fin 2 → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution) :
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule pay
        ![0, 1] c' c ↔
      pay c 1 < pay c' 1 := by
  constructor
  · rintro ⟨S, hdec, hpref⟩
    have h1 : (1 : Fin 2) ∈ S := by
      by_contra h1
      have hsub : S ⊆ {0} := by
        intro j hj
        fin_cases j
        · exact Finset.mem_singleton_self 0
        · exact absurd hj h1
      have hweight : VotingPower.weight ![0, 1] S ≤ 0 := by
        have hle : ∑ j ∈ S, (![0, 1] : Fin 2 → ℝ) j ≤
            ∑ j ∈ {0}, (![0, 1] : Fin 2 → ℝ) j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun j _ _ => by fin_cases j <;> norm_num)
        unfold VotingPower.weight
        calc ∑ j ∈ S, (![0, 1] : Fin 2 → ℝ) j
            ≤ ∑ j ∈ {0}, (![0, 1] : Fin 2 → ℝ) j := hle
          _ = 0 := by norm_num
      unfold VotingPower.Decisive VotingPower.weight
        VotingRulesOnMenu.majorityRule at hdec
      norm_num [Fin.sum_univ_two] at hdec
      unfold VotingPower.weight at hweight
      linarith
    exact hpref 1 h1
  · intro h
    refine ⟨{1}, ?_, ?_⟩
    · unfold VotingPower.Decisive VotingPower.weight
        VotingRulesOnMenu.majorityRule
      norm_num [Fin.sum_univ_two]
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      exact h

#print axioms AmendmentBackwardInduction.beats_majority_zero_one_iff

/-- Successor constitution when the agenda proposes the status quo
itself: it stands, whatever the payoff. -/
theorem successor_fst_of_agenda_eq (game : GovernanceGame I)
    (t k : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (h : game.menu.agenda c = c) :
    (govSuccessor game t k c r).1 = c := by
  unfold govSuccessor adoptStep
  split_ifs <;> simp [h]

#print axioms AmendmentBackwardInduction.successor_fst_of_agenda_eq

/-- Successor access regime when the agenda proposes the current
regime itself: it stands. -/
theorem successor_snd_of_agendaAccess_eq (game : GovernanceGame I)
    (t k : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (h : game.menu.agendaAccess r = r) :
    (govSuccessor game t k c r).2 = r := by
  unfold govSuccessor adoptStep
  split_ifs <;> simp [h]

#print axioms AmendmentBackwardInduction.successor_snd_of_agendaAccess_eq

/-- **Non-vacuity witness, computed.** Game A adopts the
challenger at date zero and keeps it, value `2` per holder, path
subgame-perfect. Game B's challenger beats the status quo
myopically at date zero yet forward-looking play refuses it,
because tomorrow's decisive holder is hurt by it and no return is
ever proposed; values `6` and `2`. Game C flips the constitution
`c0 → c1 → c0` as shares concentrate. Every hypothesis of
`backward_induction_exists` is discharged at these instances. -/
theorem backward_induction_witness :
    (govPath witnessGameA witnessC0 witnessR 1).1 = witnessC1 ∧
    (govPath witnessGameA witnessC0 witnessR 2).1 = witnessC1 ∧
    (∀ i, govValue witnessGameA 2 0 witnessC0 witnessR i = 2) ∧
    SubgamePerfect witnessGameA
      (govPath witnessGameA witnessC0 witnessR) ∧
    VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
      (fun c' i =>
        GovernanceFeedbackAndAmendment.amendmentPayoff
          witnessGameB.menu (witnessGameB.shares 0) c' i)
      (witnessGameB.shares 0) witnessC1 witnessC0 ∧
    (govSuccessor witnessGameB 0 1 witnessC0 witnessR).1 =
      witnessC0 ∧
    govValue witnessGameB 2 0 witnessC0 witnessR 0 = 6 ∧
    govValue witnessGameB 2 0 witnessC0 witnessR 1 = 2 ∧
    (govPath witnessGameC witnessC0 witnessR 1).1 = witnessC1 ∧
    (govPath witnessGameC witnessC0 witnessR 2).1 = witnessC0 := by
  have hc0A : witnessC0 ∈ witnessGameA.menu.constitutions := by
    simp [witnessGameA, witnessMenu]
  have hc1A : witnessC1 ∈ witnessGameA.menu.constitutions := by
    simp [witnessGameA, witnessMenu]
  have hrA : witnessR ∈ witnessGameA.menu.accessRegimes := by
    simp [witnessGameA, witnessMenu]
  have hA := backward_induction_exists witnessGameA witnessC0
    witnessR hc0A hrA
  have hsucc_snd : ∀ (game : GovernanceGame (Fin 2)) (t k : ℕ)
      (c : ComputeConstitutionalAmendments.Constitution),
      game.menu.agendaAccess witnessR = witnessR →
      (govSuccessor game t k c witnessR).2 = witnessR :=
    fun game t k c h =>
      successor_snd_of_agendaAccess_eq game t k c witnessR h
  -- Game A, last date.
  have hsuccA1c1 : govSuccessor witnessGameA 1 0 witnessC1
      witnessR = (witnessC1, witnessR) := by
    apply Prod.ext
    · apply (adoption_iff_beats_continuation witnessGameA 1 0
        witnessC1 witnessR hc1A hrA).2.2.1
      apply not_beats_majority_half
      left
      norm_num [continuationPayoff, govValue, witnessGameA, witnessMenu,
        swapAgenda, witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
    · exact hsucc_snd witnessGameA 1 0 witnessC1 rfl
  have hsuccA1c0 : govSuccessor witnessGameA 1 0 witnessC0
      witnessR = (witnessC1, witnessR) := by
    apply Prod.ext
    · show (govSuccessor witnessGameA 1 0 witnessC0 witnessR).1 =
        witnessC1
      have hadopt := (adoption_iff_beats_continuation
        witnessGameA 1 0 witnessC0 witnessR hc0A hrA).1
      have hagenda : witnessGameA.menu.agenda witnessC0 =
          witnessC1 := by
        simp [witnessGameA, witnessMenu, swapAgenda]
      rw [hagenda] at hadopt
      rw [hadopt]
      refine ⟨hc1A, Or.inr ?_⟩
      apply beats_majority_half_of_forall
      intro i
      fin_cases i <;>
        norm_num [continuationPayoff, govValue, witnessGameA, witnessMenu,
          witnessC0, witnessC1,
          GovernanceFeedbackAndAmendment.amendmentPayoff]
    · exact hsucc_snd witnessGameA 1 0 witnessC0 rfl
  have hvalA1c1 : ∀ i, govValue witnessGameA 1 1 witnessC1
      witnessR i = 1 := by
    intro i
    rw [(govValue_equations witnessGameA 0 1 witnessC1 witnessR
      i).2, hsuccA1c1]
    fin_cases i <;>
      norm_num [continuationPayoff, govValue, witnessGameA, witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  have hvalA1c0 : ∀ i, govValue witnessGameA 1 1 witnessC0
      witnessR i = 1 := by
    intro i
    rw [(govValue_equations witnessGameA 0 1 witnessC0 witnessR
      i).2, hsuccA1c0]
    fin_cases i <;>
      norm_num [continuationPayoff, govValue, witnessGameA, witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  -- Game A, date zero.
  have hsuccA0 : govSuccessor witnessGameA 0 1 witnessC0
      witnessR = (witnessC1, witnessR) := by
    apply Prod.ext
    · show (govSuccessor witnessGameA 0 1 witnessC0 witnessR).1 =
        witnessC1
      have hadopt := (adoption_iff_beats_continuation
        witnessGameA 0 1 witnessC0 witnessR hc0A hrA).1
      have hagenda : witnessGameA.menu.agenda witnessC0 =
          witnessC1 := by
        simp [witnessGameA, witnessMenu, swapAgenda]
      rw [hagenda] at hadopt
      rw [hadopt]
      refine ⟨hc1A, Or.inr ?_⟩
      apply beats_majority_half_of_forall
      intro i
      show continuationPayoff witnessGameA 0 1 witnessC0 witnessR
          i <
        continuationPayoff witnessGameA 0 1 witnessC1 witnessR i
      unfold continuationPayoff
      rw [hvalA1c0 i, hvalA1c1 i]
      fin_cases i <;>
        norm_num [witnessGameA, witnessMenu, witnessC0, witnessC1,
          GovernanceFeedbackAndAmendment.amendmentPayoff]
    · exact hsucc_snd witnessGameA 0 1 witnessC0 rfl
  have hpathA1 : govPath witnessGameA witnessC0 witnessR 1 =
      (witnessC1, witnessR) := hsuccA0
  have hvalA : ∀ i, govValue witnessGameA 2 0 witnessC0 witnessR
      i = 2 := by
    intro i
    rw [(govValue_equations witnessGameA 1 0 witnessC0 witnessR
      i).2, hsuccA0]
    unfold continuationPayoff
    rw [hvalA1c1 i]
    fin_cases i <;>
      norm_num [witnessGameA, witnessMenu, witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  -- Game B.
  have hc0B : witnessC0 ∈ witnessGameB.menu.constitutions := by
    simp [witnessGameB, witnessMenu]
  have hc1B : witnessC1 ∈ witnessGameB.menu.constitutions := by
    simp [witnessGameB, witnessMenu]
  have hrB : witnessR ∈ witnessGameB.menu.accessRegimes := by
    simp [witnessGameB, witnessMenu]
  have hmyopicB : VotingRulesOnMenu.Beats
      VotingRulesOnMenu.majorityRule
      (fun c' i =>
        GovernanceFeedbackAndAmendment.amendmentPayoff
          witnessGameB.menu (witnessGameB.shares 0) c' i)
      (witnessGameB.shares 0) witnessC1 witnessC0 := by
    apply beats_majority_half_of_forall
    intro i
    fin_cases i <;>
      norm_num [witnessGameB, witnessMenu, witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  have hsuccB1c0 : govSuccessor witnessGameB 1 0 witnessC0
      witnessR = (witnessC0, witnessR) := by
    apply Prod.ext
    · apply (adoption_iff_beats_continuation witnessGameB 1 0
        witnessC0 witnessR hc0B hrB).2.2.1
      show ¬ VotingRulesOnMenu.Beats
        VotingRulesOnMenu.majorityRule
        (fun c' i => continuationPayoff witnessGameB 1 0 c'
          witnessR i) ![1, 0] witnessC1 witnessC0
      rw [beats_majority_one_zero_iff]
      norm_num [continuationPayoff, govValue, witnessGameB, witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
    · exact hsucc_snd witnessGameB 1 0 witnessC0 rfl
  have hsuccB1c1 : govSuccessor witnessGameB 1 0 witnessC1
      witnessR = (witnessC1, witnessR) := by
    apply Prod.ext
    · apply successor_fst_of_agenda_eq
      rfl
    · exact hsucc_snd witnessGameB 1 0 witnessC1 rfl
  have hvalB1c0 : ∀ i, govValue witnessGameB 1 1 witnessC0
      witnessR i = ![4, 0] i := by
    intro i
    rw [(govValue_equations witnessGameB 0 1 witnessC0 witnessR
      i).2, hsuccB1c0]
    fin_cases i <;>
      norm_num [continuationPayoff, govValue, witnessGameB, witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  have hvalB1c1 : ∀ i, govValue witnessGameB 1 1 witnessC1
      witnessR i = 5 / 2 := by
    intro i
    rw [(govValue_equations witnessGameB 0 1 witnessC1 witnessR
      i).2, hsuccB1c1]
    fin_cases i <;>
      norm_num [continuationPayoff, govValue, witnessGameB, witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  have hrefuseB : (govSuccessor witnessGameB 0 1 witnessC0
      witnessR).1 = witnessC0 := by
    apply (adoption_iff_beats_continuation witnessGameB 0 1
      witnessC0 witnessR hc0B hrB).2.2.1
    apply not_beats_majority_half
    left
    show ¬ continuationPayoff witnessGameB 0 1 witnessC0 witnessR
        0 <
      continuationPayoff witnessGameB 0 1 witnessC1 witnessR 0
    unfold continuationPayoff
    rw [hvalB1c0 0, hvalB1c1 0]
    norm_num [witnessGameB, witnessMenu, witnessC0, witnessC1,
      GovernanceFeedbackAndAmendment.amendmentPayoff]
  have hsuccB0 : govSuccessor witnessGameB 0 1 witnessC0
      witnessR = (witnessC0, witnessR) :=
    Prod.ext hrefuseB (hsucc_snd witnessGameB 0 1 witnessC0 rfl)
  have hvalB : ∀ i, govValue witnessGameB 2 0 witnessC0 witnessR
      i = ![6, 2] i := by
    intro i
    rw [(govValue_equations witnessGameB 1 0 witnessC0 witnessR
      i).2, hsuccB0]
    unfold continuationPayoff
    rw [hvalB1c0 i]
    fin_cases i <;>
      norm_num [witnessGameB, witnessMenu, witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  -- Game C.
  have hc0C : witnessC0 ∈ witnessGameC.menu.constitutions := by
    simp [witnessGameC, witnessMenu]
  have hc1C : witnessC1 ∈ witnessGameC.menu.constitutions := by
    simp [witnessGameC, witnessMenu]
  have hrC : witnessR ∈ witnessGameC.menu.accessRegimes := by
    simp [witnessGameC, witnessMenu]
  have hsuccC1c1 : govSuccessor witnessGameC 1 0 witnessC1
      witnessR = (witnessC0, witnessR) := by
    apply Prod.ext
    · show (govSuccessor witnessGameC 1 0 witnessC1 witnessR).1 =
        witnessC0
      have hadopt := (adoption_iff_beats_continuation
        witnessGameC 1 0 witnessC1 witnessR hc1C hrC).1
      have hagenda : witnessGameC.menu.agenda witnessC1 =
          witnessC0 := by
        norm_num [witnessGameC, witnessMenu, swapAgenda, witnessC0,
          witnessC1]
      rw [hagenda] at hadopt
      rw [hadopt]
      refine ⟨hc0C, Or.inr ?_⟩
      show VotingRulesOnMenu.Beats
        VotingRulesOnMenu.majorityRule
        (fun c' i => continuationPayoff witnessGameC 1 0 c'
          witnessR i) ![1, 0] witnessC0 witnessC1
      rw [beats_majority_one_zero_iff]
      norm_num [continuationPayoff, govValue, witnessGameC, witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
    · exact hsucc_snd witnessGameC 1 0 witnessC1 rfl
  have hsuccC1c0 : govSuccessor witnessGameC 1 0 witnessC0
      witnessR = (witnessC0, witnessR) := by
    apply Prod.ext
    · apply (adoption_iff_beats_continuation witnessGameC 1 0
        witnessC0 witnessR hc0C hrC).2.2.1
      have hagenda : witnessGameC.menu.agenda witnessC0 =
          witnessC1 := by
        simp [witnessGameC, witnessMenu, swapAgenda]
      rw [hagenda]
      show ¬ VotingRulesOnMenu.Beats
        VotingRulesOnMenu.majorityRule
        (fun c' i => continuationPayoff witnessGameC 1 0 c'
          witnessR i) ![1, 0] witnessC1 witnessC0
      rw [beats_majority_one_zero_iff]
      norm_num [continuationPayoff, govValue, witnessGameC, witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
    · exact hsucc_snd witnessGameC 1 0 witnessC0 rfl
  have hvalC1 : ∀ c i, c = witnessC0 ∨ c = witnessC1 →
      govValue witnessGameC 1 1 c witnessR i = ![4, 0] i := by
    intro c i hc
    cases hc with
    | inl hc =>
      subst hc
      rw [(govValue_equations witnessGameC 0 1 witnessC0 witnessR
        i).2, hsuccC1c0]
      fin_cases i <;>
        norm_num [continuationPayoff, govValue, witnessGameC, witnessMenu,
          witnessC0, witnessC1,
          GovernanceFeedbackAndAmendment.amendmentPayoff]
    | inr hc =>
      subst hc
      rw [(govValue_equations witnessGameC 0 1 witnessC1 witnessR
        i).2, hsuccC1c1]
      fin_cases i <;>
        norm_num [continuationPayoff, govValue, witnessGameC, witnessMenu,
          witnessC0, witnessC1,
          GovernanceFeedbackAndAmendment.amendmentPayoff]
  have hsuccC0 : govSuccessor witnessGameC 0 1 witnessC0
      witnessR = (witnessC1, witnessR) := by
    apply Prod.ext
    · show (govSuccessor witnessGameC 0 1 witnessC0 witnessR).1 =
        witnessC1
      have hadopt := (adoption_iff_beats_continuation
        witnessGameC 0 1 witnessC0 witnessR hc0C hrC).1
      have hagenda : witnessGameC.menu.agenda witnessC0 =
          witnessC1 := by
        simp [witnessGameC, witnessMenu, swapAgenda]
      rw [hagenda] at hadopt
      rw [hadopt]
      refine ⟨hc1C, Or.inr ?_⟩
      apply beats_majority_half_of_forall
      intro i
      show continuationPayoff witnessGameC 0 1 witnessC0 witnessR
          i <
        continuationPayoff witnessGameC 0 1 witnessC1 witnessR i
      unfold continuationPayoff
      rw [hvalC1 witnessC0 i (Or.inl rfl),
        hvalC1 witnessC1 i (Or.inr rfl)]
      fin_cases i <;>
        norm_num [witnessGameC, witnessMenu, witnessC0, witnessC1,
          GovernanceFeedbackAndAmendment.amendmentPayoff]
    · exact hsucc_snd witnessGameC 0 1 witnessC0 rfl
  have hpathC1 : govPath witnessGameC witnessC0 witnessR 1 =
      (witnessC1, witnessR) := hsuccC0
  refine ⟨congrArg Prod.fst hpathA1, ?_, hvalA, hA.2.1, hmyopicB,
    hrefuseB, hvalB 0, hvalB 1, congrArg Prod.fst hpathC1, ?_⟩
  · show (govSuccessor witnessGameA 1 0
        (govPath witnessGameA witnessC0 witnessR 1).1
        (govPath witnessGameA witnessC0 witnessR 1).2).1 =
      witnessC1
    rw [hpathA1]
    exact congrArg Prod.fst hsuccA1c1
  · show (govSuccessor witnessGameC 1 0
        (govPath witnessGameC witnessC0 witnessR 1).1
        (govPath witnessGameC witnessC0 witnessR 1).2).1 =
      witnessC0
    rw [hpathC1]
    exact congrArg Prod.fst hsuccC1c1

#print axioms AmendmentBackwardInduction.backward_induction_witness

/-- **Agenda dependence (NEGATIVE).** One menu, one rule, one
payoff assignment: the swap agenda adopts the challenger and the
value is `2`; the identity agenda never proposes it, the path
stays at the status quo and the value is `0`. Backward induction
selects given agenda power, it does not dissolve it — and Stage
1241 `no_fake_convexity` is bundled: the midpoint rule is not a
reachable successor, so no convex-valued existence argument
repairs the dependence. -/
theorem agenda_dependence :
    (govPath witnessGameA witnessC0 witnessR 1).1 = witnessC1 ∧
    (govPath witnessGameAId witnessC0 witnessR 1).1 =
      witnessC0 ∧
    (∀ i, govValue witnessGameA 2 0 witnessC0 witnessR i = 2) ∧
    (∀ i, govValue witnessGameAId 2 0 witnessC0 witnessR i =
      0) ∧
    witnessC1 ≠ witnessC0 ∧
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
  have hw := backward_induction_witness
  have hsuccId : ∀ t k,
      govSuccessor witnessGameAId t k witnessC0 witnessR =
        (witnessC0, witnessR) := by
    intro t k
    apply Prod.ext
    · apply successor_fst_of_agenda_eq
      rfl
    · apply successor_snd_of_agendaAccess_eq
      rfl
  have hvalId : ∀ i, govValue witnessGameAId 2 0 witnessC0
      witnessR i = 0 := by
    intro i
    rw [(govValue_equations witnessGameAId 1 0 witnessC0 witnessR
      i).2, hsuccId 0 1]
    unfold continuationPayoff
    rw [(govValue_equations witnessGameAId 0 1 witnessC0 witnessR
      i).2, hsuccId 1 0]
    fin_cases i <;>
      norm_num [continuationPayoff, govValue, witnessGameAId, witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  obtain ⟨c₁, c₂, w, S, T, h1, h2, h3, h4, -⟩ :=
    ContractGovernanceCorrespondence.no_fake_convexity
  refine ⟨hw.1, ?_, hw.2.2.1, hvalId, ?_, c₁, c₂, w, S, T, h1, h2,
    h3, h4⟩
  · show (govSuccessor witnessGameAId 0 1 witnessC0 witnessR).1 =
      witnessC0
    rw [hsuccId 0 1]
  · intro h
    have hlo := congrArg
      ComputeConstitutionalAmendments.Constitution.lo h
    norm_num [witnessC0, witnessC1] at hlo

#print axioms AmendmentBackwardInduction.agenda_dependence

/-- **Off-path values are not pinned (NEGATIVE).** With the
identity agenda the challenger is never proposed: doubling its
distribution channel leaves the path from the status quo and the
value there unchanged, and doubles the value at the challenger
itself. On-path subgame-perfect play does not determine off-path
values; uniqueness is not claimed anywhere in this stage. -/
theorem spe_not_unique_off_path :
    (govPath witnessGameAId witnessC0 witnessR 1).1 =
      witnessC0 ∧
    (govPath witnessGameAId' witnessC0 witnessR 1).1 =
      witnessC0 ∧
    (∀ i, govValue witnessGameAId 2 0 witnessC0 witnessR i =
      0) ∧
    (∀ i, govValue witnessGameAId' 2 0 witnessC0 witnessR i =
      0) ∧
    (∀ i, govValue witnessGameAId 2 0 witnessC1 witnessR i =
      2) ∧
    (∀ i, govValue witnessGameAId' 2 0 witnessC1 witnessR i =
      4) := by
  have hsuccId : ∀ t k,
      govSuccessor witnessGameAId t k witnessC0 witnessR =
        (witnessC0, witnessR) := by
    intro t k
    apply Prod.ext
    · apply successor_fst_of_agenda_eq
      rfl
    · apply successor_snd_of_agendaAccess_eq
      rfl
  have hsuccId' : ∀ t k,
      govSuccessor witnessGameAId' t k witnessC0 witnessR =
        (witnessC0, witnessR) := by
    intro t k
    apply Prod.ext
    · apply successor_fst_of_agenda_eq
      rfl
    · apply successor_snd_of_agendaAccess_eq
      rfl
  have hsuccId1 : ∀ t k,
      govSuccessor witnessGameAId t k witnessC1 witnessR =
        (witnessC1, witnessR) := by
    intro t k
    apply Prod.ext
    · apply successor_fst_of_agenda_eq
      rfl
    · apply successor_snd_of_agendaAccess_eq
      rfl
  have hsuccId1' : ∀ t k,
      govSuccessor witnessGameAId' t k witnessC1 witnessR =
        (witnessC1, witnessR) := by
    intro t k
    apply Prod.ext
    · apply successor_fst_of_agenda_eq
      rfl
    · apply successor_snd_of_agendaAccess_eq
      rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (govSuccessor witnessGameAId 0 1 witnessC0 witnessR).1 =
      witnessC0
    rw [hsuccId 0 1]
  · show (govSuccessor witnessGameAId' 0 1 witnessC0 witnessR).1 =
      witnessC0
    rw [hsuccId' 0 1]
  · intro i
    rw [(govValue_equations witnessGameAId 1 0 witnessC0 witnessR
      i).2, hsuccId 0 1]
    unfold continuationPayoff
    rw [(govValue_equations witnessGameAId 0 1 witnessC0 witnessR
      i).2, hsuccId 1 0]
    fin_cases i <;>
      norm_num [continuationPayoff, govValue, witnessGameAId, witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  · intro i
    rw [(govValue_equations witnessGameAId' 1 0 witnessC0 witnessR
      i).2, hsuccId' 0 1]
    unfold continuationPayoff
    rw [(govValue_equations witnessGameAId' 0 1 witnessC0 witnessR
      i).2, hsuccId' 1 0]
    fin_cases i <;>
      norm_num [continuationPayoff, govValue, witnessGameAId', witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  · intro i
    rw [(govValue_equations witnessGameAId 1 0 witnessC1 witnessR
      i).2, hsuccId1 0 1]
    unfold continuationPayoff
    rw [(govValue_equations witnessGameAId 0 1 witnessC1 witnessR
      i).2, hsuccId1 1 0]
    fin_cases i <;>
      norm_num [continuationPayoff, govValue, witnessGameAId, witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]
  · intro i
    rw [(govValue_equations witnessGameAId' 1 0 witnessC1 witnessR
      i).2, hsuccId1' 0 1]
    unfold continuationPayoff
    rw [(govValue_equations witnessGameAId' 0 1 witnessC1 witnessR
      i).2, hsuccId1' 1 0]
    fin_cases i <;>
      norm_num [continuationPayoff, govValue, witnessGameAId', witnessMenu,
        witnessC0, witnessC1,
        GovernanceFeedbackAndAmendment.amendmentPayoff]

#print axioms AmendmentBackwardInduction.spe_not_unique_off_path

end AmendmentBackwardInduction
