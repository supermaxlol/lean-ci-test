/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import VotingRulesOnMenu
import ComputeParticipationAccessGovernance
import GovernanceFeedbackAndAmendment

/-!
# Endogenous access (Stage 1268)

Access rules are chosen inside the governance loop, by the same
finite-menu, agenda-and-decisive-coalition method as the rest of
Milestone 3, and the access successor is preference-based. This
repairs Stage 1253's access step, which was preference-blind:
`ruleSuccessor` adopts the agenda access regime whenever *some*
`AdmitsVote` coalition exists, regardless of anyone's payoff
(`preference_blind_superseded` exhibits the difference and states
plainly that the Stage 1253 form is superseded for the loop, not
recovered as a special case). Here the agenda regime is adopted
exactly when it is in the menu and a coalition decisive at
auth-gated weights strictly prefers its continuation payoff;
otherwise the status quo stands (the tie rule, named).

**Deviation recorded.** The design imports Stage 1266
`AmendmentBackwardInduction`; that module has not landed, so the
continuation-value recursion for the access margin is defined
here (`accessValue`, recursion on remaining dates, discount
supplied, `β = 1` allowed because the horizon is finite). When
Stage 1266 lands its value function and this one must be
identified, not left as rivals. Shares are a fixed interface
`x : I → ℝ` at this stage (Milestone 2's share map generates the
path in Stage 1270); the agenda is Stage 1253's
`menu.agendaAccess`, supplied agenda power, named.

**What binds voting.** In Stage 1233 `AdmitsVote w r S` is
decisiveness at supplied weights `w`; exclusion from `auth` does
not by itself zero a weight there. This stage therefore defines
the successor's weights explicitly as `gatedWeights r x` — share
weight inside `auth`, zero outside — so closure binds voting by
construction of the successor, and says so rather than reading
it into Stage 1233. Excluded holders keep their shares and
cash-flow (Stage 1233 `exclusion_without_expropriation`); what
they lose here is the vote that could reopen access.

**Results.**

* `access_successor_preference_based`: adoption iff in-menu
  agenda regime plus a decisive coalition strictly preferring
  its continuation payoff; status quo otherwise, and on
  indifference (constant continuation payoff) under non-negative
  quota and shares.
* `preference_blind_superseded`: where an `AdmitsVote` coalition
  exists but no decisive coalition strictly prefers the agenda
  regime, Stage 1253's successor adopts it and this successor
  keeps the status quo. The preference-blind form is a
  correction target, not a regression.
* `closed_no_reopening`: if a regime is closed to the complement
  of an incumbent set `S` (`auth ⊆ S`, `subscribers ⊆ S`) and no
  incumbent strictly prefers the agenda proposal, the successor
  keeps the closed regime — any decisive coalition must meet
  `S`, because gated weight outside `auth` is zero.
* NEGATIVE `access_closure_absorbing` (principal): under that
  incumbent condition at every remaining horizon, the access
  path stays at the closed regime at every date. An incumbent
  majority can close access and keep it closed; closure is
  self-enforcing. Transported Stage 1233 content:
  `access_control_is_control` and the subscription rationing leg
  of Stage 1253 `access_gates_activity` are in
  `access_regressions`; excluded holders keep shares, lose the
  reopening vote.
* `closure_incidence`: when both a closed and a comparison
  regime are absorbing under the successor, the excluded
  holder's continuation payoff difference is the per-date regime
  value difference times the discount factor sum
  `∑ j ∈ range (k+1), β ^ j` — who pays, stated through the
  channel, with sign following the per-date difference.
* NEGATIVE `openness_not_self_enforcing`: an open regime whose
  agenda proposal is in-menu and strictly preferred by a decisive
  coalition is not unbeaten and is replaced at the next step.
  Openness survives only if incumbents gain nothing from closure,
  the agenda never proposes it (agenda power, named), or the
  safeguards of Stage 1269 constrain the menu.
* `endogenous_access_witness`: the non-vacuity instance computed
  in full — `Fin 3`, shares `(2/5, 2/5, 1/5)`, incumbents
  `{0, 1}` decisive at majority, open versus closed regimes,
  regime values stated so incumbents gain from closure, horizon
  two: closure adopted at the first step, no reopening at the
  second, continuation values and the excluded holder's drop
  computed, open regime not unbeaten, closed path absorbing.

**Built on.** Stage 1233 `AccessRegime`, `AdmitsVote`,
`applyAccess`, `access_control_is_control`,
`exclusion_without_expropriation` (cited boundary); Stage 1253
`GovernanceMenu`, `ruleSuccessor`, `access_gates_activity`;
Stage 1265 `VotingRule` family (the rule notion this successor's
decisiveness instantiates at regime quota); Stage 1081
`VotingPower.Decisive`, `weight`. Stage 1266 is designed, not
landed; see the deviation above.

**Status: PARTIAL.** Menu, agenda, regime values, shares and
discount are supplied; the successor, absorption and incidence
are derived. Regime value is a supplied channel (the
regime-indexed companion of Stage 1253's constitution-indexed
`accessValue`, flagged as an extension). No claim that a
decisive coalition forms, that closure is welfare-reducing in
aggregate, or that safeguards work — that is Stage 1269.

**Not claimed.** That auth-gating is how any real system weights
votes, that the agenda is legitimate, or anything about a real
economy.
-/

namespace EndogenousAccess

open Finset
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Access payoff channel: value of regime `r` to holder `i`.
The regime-indexed companion of Stage 1253's constitution-indexed
`accessValue`; the function is supplied and labelled, the menu
argument records which menu the channel belongs to. -/
def accessPayoff (_menu :
    GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (i : I) : ℝ :=
  regimeValue r i

#print axioms EndogenousAccess.accessPayoff

/-- A regime closed to the complement of the incumbent set `S`:
authorised and subscriber sets both inside `S`. -/
def ClosedRegime
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (S : Finset I) : Prop :=
  r.auth ⊆ S ∧ r.subscribers ⊆ S

#print axioms EndogenousAccess.ClosedRegime

/-- Auth-gated vote weights: share weight inside `auth`, zero
outside. This is the successor's weight definition, stated here
because Stage 1233 decisiveness takes weights as supplied;
closure binds voting through this definition. -/
def gatedWeights
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (x : I → ℝ) (i : I) : ℝ :=
  if i ∈ r.auth then x i else 0

#print axioms EndogenousAccess.gatedWeights

/-- The preference-based access successor: adopt the agenda
regime exactly when it is in the menu and a coalition decisive
at auth-gated weights and the regime quota strictly prefers its
continuation payoff `pay`; otherwise keep the status quo. -/
noncomputable def accessSuccessor
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (pay :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    ComputeParticipationAccessGovernance.AccessRegime I :=
  if menu.agendaAccess r ∈ menu.accessRegimes ∧
      ∃ S : Finset I,
        VotingPower.Decisive (gatedWeights r x) r.quota S ∧
          ∀ i ∈ S, pay r i < pay (menu.agendaAccess r) i
    then menu.agendaAccess r else r

#print axioms EndogenousAccess.accessSuccessor

/-- Continuation value of the access margin with `k` dates
remaining after the current one: current regime value plus
discounted value at the preference-based successor. Recursion on
remaining dates; existence is construction, no fixed point. -/
noncomputable def accessValue
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ) (β : ℝ) :
    ℕ → ComputeParticipationAccessGovernance.AccessRegime I →
      I → ℝ :=
  fun k => Nat.rec (fun r i => regimeValue r i)
    (fun _ ih r i => regimeValue r i +
      β * ih (accessSuccessor menu ih x r) i) k

#print axioms EndogenousAccess.accessValue

theorem accessValue_zero
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ) (β : ℝ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (i : I) :
    accessValue menu regimeValue x β 0 r i = regimeValue r i :=
  rfl

#print axioms EndogenousAccess.accessValue_zero

theorem accessValue_succ
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ) (β : ℝ) (k : ℕ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (i : I) :
    accessValue menu regimeValue x β (k + 1) r i =
      regimeValue r i + β * accessValue menu regimeValue x β k
        (accessSuccessor menu
          (accessValue menu regimeValue x β k) x r) i :=
  rfl

#print axioms EndogenousAccess.accessValue_succ

/-- The access path over a horizon of `k` remaining dates: at
step `t` the successor is chosen against continuation values
with `k - (t + 1)` dates remaining after it. -/
noncomputable def accessPath
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ) (β : ℝ) (k : ℕ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    ℕ → ComputeParticipationAccessGovernance.AccessRegime I :=
  fun t => Nat.rec r
    (fun t prev => accessSuccessor menu
      (accessValue menu regimeValue x β (k - (t + 1))) x prev) t

#print axioms EndogenousAccess.accessPath

theorem accessPath_zero
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ) (β : ℝ) (k : ℕ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    accessPath menu regimeValue x β k r 0 = r :=
  rfl

#print axioms EndogenousAccess.accessPath_zero

theorem accessPath_succ
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ) (β : ℝ) (k : ℕ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (t : ℕ) :
    accessPath menu regimeValue x β k r (t + 1) =
      accessSuccessor menu
        (accessValue menu regimeValue x β (k - (t + 1))) x
        (accessPath menu regimeValue x β k r t) :=
  rfl

#print axioms EndogenousAccess.accessPath_succ

/-- An access regime unbeaten on the menu at continuation payoff
`pay`: in the menu, and no menu regime is strictly preferred to
it by a decisive coalition at its gated weights. -/
def AccessUnbeaten
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (pay :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    Prop :=
  r ∈ menu.accessRegimes ∧
    ∀ r' ∈ menu.accessRegimes,
      ¬ ∃ S : Finset I,
        VotingPower.Decisive (gatedWeights r x) r.quota S ∧
          ∀ i ∈ S, pay r i < pay r' i

#print axioms EndogenousAccess.AccessUnbeaten

/-- **The access successor is preference-based.** Adoption holds
exactly under in-menu agenda plus decisive strict preference for
the proposal's continuation payoff; otherwise the status quo
stands, including on indifference under non-negative quota and
shares — the tie rule as theorem. -/
theorem access_successor_preference_based
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (pay :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    (menu.agendaAccess r ∈ menu.accessRegimes ∧
        (∃ S : Finset I,
          VotingPower.Decisive (gatedWeights r x) r.quota S ∧
            ∀ i ∈ S, pay r i < pay (menu.agendaAccess r) i) →
      accessSuccessor menu pay x r = menu.agendaAccess r) ∧
    (¬ (menu.agendaAccess r ∈ menu.accessRegimes ∧
        ∃ S : Finset I,
          VotingPower.Decisive (gatedWeights r x) r.quota S ∧
            ∀ i ∈ S, pay r i < pay (menu.agendaAccess r) i) →
      accessSuccessor menu pay x r = r) ∧
    (0 ≤ r.quota → (∀ i, 0 ≤ x i) →
      (∀ i, pay r i = pay (menu.agendaAccess r) i) →
      accessSuccessor menu pay x r = r) := by
  refine ⟨fun h => by unfold accessSuccessor; rw [ite_eq_left h],
    fun h => by unfold accessSuccessor; rw [ite_eq_right h],
    fun hq hx hconst => ?_⟩
  unfold accessSuccessor
  rw [ite_eq_right]
  rintro ⟨-, S, hdec, hpref⟩
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi⟩ := hS
    exact lt_irrefl _ (hconst i ▸ hpref i hi)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have htot : 0 ≤ VotingPower.weight (gatedWeights r x)
        Finset.univ := by
      unfold VotingPower.weight
      apply Finset.sum_nonneg
      intro i _
      unfold gatedWeights
      split
      · exact hx i
      · exact le_refl 0
    have hempty : VotingPower.weight (gatedWeights r x)
        (∅ : Finset I) = 0 := by
      simp [VotingPower.weight]
    unfold VotingPower.Decisive at hdec
    rw [hempty] at hdec
    exact not_lt_of_ge (mul_nonneg hq htot) hdec

#print axioms EndogenousAccess.access_successor_preference_based

/-- **Stage 1253's access step is superseded, not recovered.**
Where the agenda regime is in-menu and some `AdmitsVote`
coalition exists, Stage 1253's `ruleSuccessor` adopts it whatever
anyone prefers; where additionally no decisive coalition strictly
prefers it, the preference-based successor keeps the status quo.
The two successors genuinely differ; the loop uses this one. -/
theorem preference_blind_superseded
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (pay :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (hmem : menu.agendaAccess r ∈ menu.accessRegimes)
    (hadmits : ∃ S : Finset I,
      ComputeParticipationAccessGovernance.AdmitsVote x r S)
    (hnopref : ¬ ∃ S : Finset I,
      VotingPower.Decisive (gatedWeights r x) r.quota S ∧
        ∀ i ∈ S, pay r i < pay (menu.agendaAccess r) i) :
    (∀ c : ComputeConstitutionalAmendments.Constitution,
      (GovernanceFeedbackAndAmendment.ruleSuccessor menu x c r).2 =
        menu.agendaAccess r) ∧
    accessSuccessor menu pay x r = r := by
  refine ⟨fun c => ?_,
    (access_successor_preference_based menu pay x r).2.1
      (fun h => hnopref h.2)⟩
  have hcond : menu.agendaAccess r ∈ menu.accessRegimes ∧
      ∃ S : Finset I,
        ComputeParticipationAccessGovernance.AdmitsVote x r S :=
    ⟨hmem, hadmits⟩
  unfold GovernanceFeedbackAndAmendment.ruleSuccessor
  rw [ite_eq_left hcond]

#print axioms EndogenousAccess.preference_blind_superseded

/-- **A closed regime does not reopen against its incumbents.**
If `r` is closed to the complement of `S` and no incumbent
strictly prefers the agenda proposal, the successor keeps `r`:
a decisive coalition at gated weights must meet `S`, since gated
weight outside `auth ⊆ S` is zero, and that member contradicts
the incumbent condition. -/
theorem closed_no_reopening
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (pay :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (S : Finset I)
    (hclosed : ClosedRegime r S)
    (hq : 0 ≤ r.quota)
    (hx : ∀ i, 0 ≤ x i)
    (hinc : ∀ i ∈ S, ¬ pay r i < pay (menu.agendaAccess r) i) :
    accessSuccessor menu pay x r = r := by
  apply (access_successor_preference_based menu pay x r).2.1
  rintro ⟨-, T, hdec, hpref⟩
  by_cases hmeet : ∃ i ∈ T, i ∈ S
  · obtain ⟨i, hiT, hiS⟩ := hmeet
    exact hinc i hiS (hpref i hiT)
  · push Not at hmeet
    have hT : VotingPower.weight (gatedWeights r x) T = 0 := by
      unfold VotingPower.weight
      apply Finset.sum_eq_zero
      intro i hiT
      unfold gatedWeights
      rw [ite_eq_right]
      intro hiauth
      exact hmeet i hiT (hclosed.1 hiauth)
    have htot : 0 ≤ VotingPower.weight (gatedWeights r x)
        Finset.univ := by
      unfold VotingPower.weight
      apply Finset.sum_nonneg
      intro i _
      unfold gatedWeights
      split
      · exact hx i
      · exact le_refl 0
    unfold VotingPower.Decisive at hdec
    rw [hT] at hdec
    exact not_lt_of_ge (mul_nonneg hq htot) hdec

#print axioms EndogenousAccess.closed_no_reopening

/-- **NEGATIVE: access closure is absorbing.** A regime closed
to the complement of an incumbent set whose members never
strictly prefer the agenda proposal, at any remaining horizon,
stays in place at every date of the access path. The incumbent
majority that closed access keeps it closed; excluded holders
keep their shares (Stage 1233) and lose exactly the vote that
could reopen. Openness has no such self-enforcement
(`openness_not_self_enforcing`). -/
theorem access_closure_absorbing
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ) (β : ℝ) (k : ℕ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (S : Finset I)
    (hclosed : ClosedRegime r S)
    (hq : 0 ≤ r.quota)
    (hx : ∀ i, 0 ≤ x i)
    (hinc : ∀ (m : ℕ) (i : I), i ∈ S →
      ¬ accessValue menu regimeValue x β m r i <
        accessValue menu regimeValue x β m
          (menu.agendaAccess r) i) :
    ∀ t : ℕ, accessPath menu regimeValue x β k r t = r ∧
      ClosedRegime (accessPath menu regimeValue x β k r t) S := by
  intro t
  induction t with
  | zero => exact ⟨accessPath_zero menu regimeValue x β k r,
      by rw [accessPath_zero]; exact hclosed⟩
  | succ t ih =>
    rw [accessPath_succ, ih.1]
    have hstep : accessSuccessor menu
        (accessValue menu regimeValue x β (k - (t + 1))) x r = r :=
      closed_no_reopening menu
        (accessValue menu regimeValue x β (k - (t + 1))) x r S
        hclosed hq hx (fun i hi => hinc (k - (t + 1)) i hi)
    exact ⟨hstep, by rw [hstep]; exact hclosed⟩

#print axioms EndogenousAccess.access_closure_absorbing

/-- **Closure incidence.** When a closed regime and a comparison
regime are both absorbing under the successor, a holder's
continuation payoff difference between them is the per-date
regime value difference scaled by the discount sum. The excluded
holder pays exactly this when the per-date difference is
negative; subscription rationing under the closed regime is the
Stage 1253 `access_gates_activity` leg transported in
`access_regressions`. -/
theorem closure_incidence
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (regimeValue :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ) (β : ℝ)
    (r r' : ComputeParticipationAccessGovernance.AccessRegime I)
    (i : I)
    (hstep : ∀ m : ℕ, accessSuccessor menu
      (accessValue menu regimeValue x β m) x r = r)
    (hstep' : ∀ m : ℕ, accessSuccessor menu
      (accessValue menu regimeValue x β m) x r' = r') :
    ∀ k : ℕ,
      accessValue menu regimeValue x β k r i -
          accessValue menu regimeValue x β k r' i =
        (∑ j ∈ Finset.range (k + 1), β ^ j) *
          (regimeValue r i - regimeValue r' i) := by
  intro k
  induction k with
  | zero =>
    rw [accessValue_zero, accessValue_zero]
    simp
  | succ k ih =>
    rw [accessValue_succ, accessValue_succ, hstep k, hstep' k]
    have hsum : ∑ j ∈ Finset.range (k + 1 + 1), β ^ j =
        1 + β * ∑ j ∈ Finset.range (k + 1), β ^ j := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ', Finset.mul_sum]
      ring
    rw [hsum]
    linear_combination β * ih

#print axioms EndogenousAccess.closure_incidence

/-- **NEGATIVE: openness is not self-enforcing.** If the agenda
proposal from an open regime is in-menu and a decisive coalition
strictly prefers its continuation payoff, the open regime is not
unbeaten and the successor replaces it. Whenever incumbents gain
anything from closure and the agenda proposes it, openness falls
under majority rule; entry then requires Stage 1269 safeguards
or an agenda that never proposes closure — agenda power, named. -/
theorem openness_not_self_enforcing
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (pay :
      ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ)
    (x : I → ℝ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (hmem : menu.agendaAccess r ∈ menu.accessRegimes)
    (hbeat : ∃ S : Finset I,
      VotingPower.Decisive (gatedWeights r x) r.quota S ∧
        ∀ i ∈ S, pay r i < pay (menu.agendaAccess r) i) :
    ¬ AccessUnbeaten menu pay x r ∧
      accessSuccessor menu pay x r = menu.agendaAccess r := by
  refine ⟨fun h => h.2 (menu.agendaAccess r) hmem hbeat,
    (access_successor_preference_based menu pay x r).1
      ⟨hmem, hbeat⟩⟩

#print axioms EndogenousAccess.openness_not_self_enforcing

/-- **Regressions transported, not re-derived.** Admission
decisiveness is Stage 1081 decisiveness at the regime quota
(Stage 1233); the Stage 1233 access-control exhibit stands as
landed; subscription rationing under a restricted subscriber set
is the first leg of Stage 1253 `access_gates_activity` — the
excluded holder's rationed allocation is zero while the
unrestricted allocation is positive. -/
theorem access_regressions :
    (∀ (w : I → ℝ)
        (r : ComputeParticipationAccessGovernance.AccessRegime I)
        (S : Finset I),
      ComputeParticipationAccessGovernance.AdmitsVote w r S ↔
        VotingPower.Decisive w r.quota S) ∧
    ((∀ i : Fin 3, ¬ VotingPower.Decisive (fun _ => (1 : ℝ) / 3)
        (1 / 2) {i}) ∧
      DynamicOwnershipVoteCaps.CapHolds (1 / 3) (1 / 2)
        (fun _ : Fin 3 => (1 : ℝ) / 3) ∧
      ComputeParticipationAccessGovernance.AdmitsVote
        (fun _ : Fin 3 => (1 : ℝ) / 3)
        ⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ {0, 1} ∧
      (ComputeParticipationAccessGovernance.applyAccess
        (⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ :
          ComputeParticipationAccessGovernance.AccessRegime
            (Fin 3)) {0, 1} {0, 1}).version = 1 ∧
      (2 : Fin 3) ∉ (ComputeParticipationAccessGovernance.applyAccess
        (⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ :
          ComputeParticipationAccessGovernance.AccessRegime
            (Fin 3)) {0, 1} {0, 1}).auth ∧
      (2 : Fin 3) ∉ (ComputeParticipationAccessGovernance.applyAccess
        (⟨Finset.univ, Finset.univ, 1 / 2, 0⟩ :
          ComputeParticipationAccessGovernance.AccessRegime
            (Fin 3)) {0, 1} {0, 1}).subscribers ∧
      (∀ (K : Type*) (w t : ℕ) (r r' : Fin 3 → Bool)
          (e : EscPrimitives.Event K),
        (∀ a ∈ ({0, 1} : Finset (Fin 3)), r a = r' a) →
          (EvidenceAdmission.Admits {0, 1} 2 w r t e ↔
            EvidenceAdmission.Admits {0, 1} 2 w r' t e)) ∧
      (∀ (K : Type*) (w t : ℕ) (r : Fin 3 → Bool)
          (e : EscPrimitives.Event K),
        r 0 = true → r 1 = true → e.time ≤ t → t ≤ e.time + w →
          EvidenceAdmission.Admits {0, 1} 2 w r t e)) ∧
    (∀ {cap : ℝ} (d : I → ℝ) (A : Finset I),
      0 < cap → 0 < ∑ i, d i → 0 < ∑ i ∈ A, d i →
      ∀ j : I, j ∉ A → 0 < d j →
      (∑ i, cap * d i / (∑ k, d k)) = cap ∧
      (∑ i, if i ∈ A then cap * d i / (∑ k ∈ A, d k) else 0)
        = cap ∧
      0 < cap * d j / (∑ k, d k) ∧
      (if j ∈ A then cap * d j / (∑ k ∈ A, d k) else 0) = 0) := by
  exact ⟨fun w r S => Iff.rfl,
    ComputeParticipationAccessGovernance.access_control_is_control,
    GovernanceFeedbackAndAmendment.access_gates_activity.1⟩

#print axioms EndogenousAccess.access_regressions

/-- Witness open regime: everyone authorised and subscribed,
majority quota. -/
noncomputable def witnessOpen :
    ComputeParticipationAccessGovernance.AccessRegime (Fin 3) where
  auth := Finset.univ
  subscribers := Finset.univ
  quota := 1 / 2
  version := 0

#print axioms EndogenousAccess.witnessOpen

/-- Witness closed regime: incumbents `{0, 1}` only. -/
noncomputable def witnessClosed :
    ComputeParticipationAccessGovernance.AccessRegime (Fin 3) where
  auth := {0, 1}
  subscribers := {0, 1}
  quota := 1 / 2
  version := 1

#print axioms EndogenousAccess.witnessClosed

/-- Witness menu: agenda always proposes closure. -/
noncomputable def witnessMenu :
    GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 3) where
  constitutions := ∅
  accessRegimes := {witnessOpen, witnessClosed}
  agenda := id
  agendaAccess := fun _ => witnessClosed
  distribution := fun _ => 0
  auditIncidence := fun _ => 0
  accessValue := fun _ => 0

#print axioms EndogenousAccess.witnessMenu

/-- Witness shares: incumbents hold four fifths between them. -/
noncomputable def witnessShares : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]

#print axioms EndogenousAccess.witnessShares

/-- Witness regime values: incumbents gain from closure
(`2` against `1`), the excluded holder loses (`0` against `1`). -/
def witnessRegimeValue :
    ComputeParticipationAccessGovernance.AccessRegime (Fin 3) →
      Fin 3 → ℝ :=
  fun r i => if r.auth = {0, 1} then (if i = 2 then 0 else 2)
    else 1

#print axioms EndogenousAccess.witnessRegimeValue

/-- **Non-vacuity witness, computed in full.** Shares on the
simplex; incumbents decisive at majority from the open regime;
closure adopted against one remaining date and against none;
continuation values at one remaining date are `3` (open) against
`4` (closed) for incumbents and `1` against `0` for the excluded
holder; the two-step path from open closes at step one and does
not reopen at step two; the open regime is not unbeaten; the
closed path is absorbing at every date. Every hypothesis of the
principal theorems is discharged on this instance. -/
theorem endogenous_access_witness :
    (∀ i, 0 ≤ witnessShares i) ∧
    (∑ i, witnessShares i = 1) ∧
    ClosedRegime witnessClosed {0, 1} ∧
    VotingPower.Decisive (gatedWeights witnessOpen witnessShares)
      witnessOpen.quota {0, 1} ∧
    accessSuccessor witnessMenu
        (accessValue witnessMenu witnessRegimeValue witnessShares
          1 0) witnessShares witnessOpen = witnessClosed ∧
    accessValue witnessMenu witnessRegimeValue witnessShares 1 1
        witnessOpen 0 = 3 ∧
    accessValue witnessMenu witnessRegimeValue witnessShares 1 1
        witnessClosed 0 = 4 ∧
    accessValue witnessMenu witnessRegimeValue witnessShares 1 1
        witnessOpen 2 = 1 ∧
    accessValue witnessMenu witnessRegimeValue witnessShares 1 1
        witnessClosed 2 = 0 ∧
    accessPath witnessMenu witnessRegimeValue witnessShares 1 2
        witnessOpen 1 = witnessClosed ∧
    accessPath witnessMenu witnessRegimeValue witnessShares 1 2
        witnessOpen 2 = witnessClosed ∧
    ¬ AccessUnbeaten witnessMenu
        (accessValue witnessMenu witnessRegimeValue witnessShares
          1 0) witnessShares witnessOpen ∧
    (∀ t : ℕ, accessPath witnessMenu witnessRegimeValue
        witnessShares 1 2 witnessClosed t = witnessClosed) := by
  have hshares : ∀ i, 0 ≤ witnessShares i := by
    intro i
    fin_cases i <;> norm_num [witnessShares]
  have hsum : ∑ i, witnessShares i = 1 := by
    norm_num [witnessShares, Fin.sum_univ_three]
  have hclosed : ClosedRegime witnessClosed {0, 1} :=
    ⟨le_refl _, le_refl _⟩
  have hdec : VotingPower.Decisive
      (gatedWeights witnessOpen witnessShares) witnessOpen.quota
      {0, 1} := by
    have htot : VotingPower.weight
        (gatedWeights witnessOpen witnessShares) Finset.univ = 1 := by
      norm_num [VotingPower.weight, gatedWeights, witnessOpen,
        witnessShares, Fin.sum_univ_three]
    have hpair : VotingPower.weight
        (gatedWeights witnessOpen witnessShares) {0, 1} = 4 / 5 := by
      norm_num [VotingPower.weight, gatedWeights, witnessOpen,
        witnessShares, Finset.sum_pair]
    show witnessOpen.quota * VotingPower.weight
        (gatedWeights witnessOpen witnessShares) Finset.univ <
      VotingPower.weight (gatedWeights witnessOpen witnessShares)
        {0, 1}
    rw [htot, hpair]
    norm_num [witnessOpen]
  have hmem : witnessMenu.agendaAccess witnessOpen ∈
      witnessMenu.accessRegimes := by
    simp [witnessMenu]
  have hval0 : ∀ (r :
        ComputeParticipationAccessGovernance.AccessRegime (Fin 3))
      (i : Fin 3),
      accessValue witnessMenu witnessRegimeValue witnessShares 1 0
        r i = witnessRegimeValue r i :=
    fun r i => accessValue_zero witnessMenu witnessRegimeValue
      witnessShares 1 r i
  have hrv_open : ∀ i : Fin 3, witnessRegimeValue witnessOpen i
      = 1 := by
    intro i
    unfold witnessRegimeValue
    rw [ite_eq_right (by decide : ¬ witnessOpen.auth = {0, 1})]
  have hrv_closed_inc : ∀ i : Fin 3, i = 0 ∨ i = 1 →
      witnessRegimeValue witnessClosed i = 2 := by
    intro i hi
    have hi2 : i ≠ 2 := by
      rcases hi with rfl | rfl <;> decide
    simp [witnessRegimeValue, witnessClosed, hi2]
  have hrv_closed2 : witnessRegimeValue witnessClosed 2 = 0 := by
    simp [witnessRegimeValue, witnessClosed]
  have hstep_closed : ∀ m : ℕ, accessSuccessor witnessMenu
      (accessValue witnessMenu witnessRegimeValue witnessShares
        1 m) witnessShares witnessClosed = witnessClosed := by
    intro m
    apply closed_no_reopening witnessMenu
      (accessValue witnessMenu witnessRegimeValue witnessShares 1 m)
      witnessShares witnessClosed {0, 1} hclosed
    · norm_num [witnessClosed]
    · exact hshares
    · intro i _
      show ¬ accessValue witnessMenu witnessRegimeValue
          witnessShares 1 m witnessClosed i <
        accessValue witnessMenu witnessRegimeValue witnessShares 1 m
          (witnessMenu.agendaAccess witnessClosed) i
      exact lt_irrefl _
  have hstep_open0 : accessSuccessor witnessMenu
      (accessValue witnessMenu witnessRegimeValue witnessShares 1 0)
      witnessShares witnessOpen = witnessClosed := by
    apply (access_successor_preference_based witnessMenu
      (accessValue witnessMenu witnessRegimeValue witnessShares 1 0)
      witnessShares witnessOpen).1
    refine ⟨hmem, {0, 1}, hdec, fun i hi => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [hval0, hval0]
    show witnessRegimeValue witnessOpen i <
      witnessRegimeValue witnessClosed i
    rw [hrv_open i, hrv_closed_inc i hi]
    norm_num
  have hval1 : ∀ i : Fin 3, i = 0 ∨ i = 1 →
      accessValue witnessMenu witnessRegimeValue witnessShares 1 1
          witnessOpen i = 3 ∧
        accessValue witnessMenu witnessRegimeValue witnessShares 1 1
          witnessClosed i = 4 := by
    intro i hi
    constructor
    · rw [accessValue_succ, hstep_open0, hval0, hrv_open i,
        hrv_closed_inc i hi]
      norm_num
    · rw [accessValue_succ, hstep_closed 0, hval0,
        hrv_closed_inc i hi]
      norm_num
  have hval1_open2 : accessValue witnessMenu witnessRegimeValue
      witnessShares 1 1 witnessOpen 2 = 1 := by
    rw [accessValue_succ, hstep_open0, hval0, hrv_open 2,
      hrv_closed2]
    norm_num
  have hval1_closed2 : accessValue witnessMenu witnessRegimeValue
      witnessShares 1 1 witnessClosed 2 = 0 := by
    rw [accessValue_succ, hstep_closed 0, hval0, hrv_closed2]
    norm_num
  have hstep_open1 : accessSuccessor witnessMenu
      (accessValue witnessMenu witnessRegimeValue witnessShares 1 1)
      witnessShares witnessOpen = witnessClosed := by
    apply (access_successor_preference_based witnessMenu
      (accessValue witnessMenu witnessRegimeValue witnessShares 1 1)
      witnessShares witnessOpen).1
    refine ⟨hmem, {0, 1}, hdec, fun i hi => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    show accessValue witnessMenu witnessRegimeValue witnessShares
        1 1 witnessOpen i <
      accessValue witnessMenu witnessRegimeValue witnessShares 1 1
        witnessClosed i
    rw [(hval1 i hi).1, (hval1 i hi).2]
    norm_num
  have hpath1 : accessPath witnessMenu witnessRegimeValue
      witnessShares 1 2 witnessOpen 1 = witnessClosed := by
    rw [accessPath_succ, accessPath_zero]
    exact hstep_open1
  have hpath2 : accessPath witnessMenu witnessRegimeValue
      witnessShares 1 2 witnessOpen 2 = witnessClosed := by
    rw [accessPath_succ, hpath1]
    exact hstep_closed 0
  have hunbeaten : ¬ AccessUnbeaten witnessMenu
      (accessValue witnessMenu witnessRegimeValue witnessShares 1 0)
      witnessShares witnessOpen := by
    have hbeat : ∃ S : Finset (Fin 3),
        VotingPower.Decisive (gatedWeights witnessOpen witnessShares)
          witnessOpen.quota S ∧
          ∀ i ∈ S, accessValue witnessMenu witnessRegimeValue
              witnessShares 1 0 witnessOpen i <
            accessValue witnessMenu witnessRegimeValue witnessShares
              1 0 (witnessMenu.agendaAccess witnessOpen) i := by
      refine ⟨{0, 1}, hdec, fun i hi => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [hval0, hval0]
      show witnessRegimeValue witnessOpen i <
        witnessRegimeValue witnessClosed i
      rw [hrv_open i, hrv_closed_inc i hi]
      norm_num
    exact (openness_not_self_enforcing witnessMenu
      (accessValue witnessMenu witnessRegimeValue witnessShares 1 0)
      witnessShares witnessOpen hmem hbeat).1
  have habsorb : ∀ t : ℕ, accessPath witnessMenu
      witnessRegimeValue witnessShares 1 2 witnessClosed t =
        witnessClosed := by
    intro t
    exact (access_closure_absorbing witnessMenu witnessRegimeValue
      witnessShares 1 2 witnessClosed {0, 1} hclosed
      (by norm_num [witnessClosed]) hshares
      (fun m i _ => by
        show ¬ accessValue witnessMenu witnessRegimeValue
            witnessShares 1 m witnessClosed i <
          accessValue witnessMenu witnessRegimeValue witnessShares
            1 m (witnessMenu.agendaAccess witnessClosed) i
        exact lt_irrefl _) t).1
  exact ⟨hshares, hsum, hclosed, hdec, hstep_open0,
    (hval1 0 (Or.inl rfl)).1, (hval1 0 (Or.inl rfl)).2,
    hval1_open2, hval1_closed2, hpath1, hpath2, hunbeaten,
    habsorb⟩

#print axioms EndogenousAccess.endogenous_access_witness

end EndogenousAccess
