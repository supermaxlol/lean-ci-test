/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GovernedEconomyFinite
import EndogenousAccess
import GovernanceFeedbackAndAmendment

/-!
# Governance production feedback (Stage 1339)

Stage 1270 supplied `GovernedCompatibility`: a production path in
the invariant domain, at derived regime and step, whose constitution
and access successors are the governance successors of the realised
game. This stage decomposes it into local feedback conditions,
derives compatibility from them, states necessary conditions back
on production, and names the remainder. Paper track P1 consumer.

**Results.** `FeedbackClosure` is the one-step condition: from any
good state carrying prescribed shares `game.shares t`, a derived
step lands in the good set with constitution/access exactly the
Stage 1266 `govSuccessor` and next prescribed shares.
`realisedGame_eq_of_shares`: generating exactly the prescribed
shares makes the realised game the supplied game, resolving the
apparent fixed point. `compatibility_of_feedback_closure`
(principal) derives Stage 1270 compatibility by recursion; `governed_equilibrium_of_feedback_closure` and
`feedback_identification` give the equilibrium, subgame perfection,
value-sum, spending equation at positive output, unit-cost price
and viability floors. `compatibility_necessary_conditions`: any
compatible path has successor constitution status quo or decisive
amendment, access status quo or `AdmitsVote` application, shares by
`ConstrainedShares.stepK`, issuance rule `par.lam` or ballot at
`par.lo`. `step_constitution_version`/`step_access_version` and
NEGATIVE `negative_version_mismatch_blocks`: changed rule lands at
version current + 1, so agenda targets at other versions are
unrealisable however decisive. `successor_production_channels`:
successor in menu, `GovRanges`, `lamUsed` is successor `lo` or 1 in
[0,1], `gateParams` are successor fields. `issuance_identification`:
`lamUsed c x = votedRule par.lo x x` under `c.lo = par.lo`, cap at
least one, simplex shares. `constitution_successor_bridge`: zero
discount, rule weights = capped weights, quota = amendment quota
identify 1266 and 1253 constitution successors.
`access_successor_bridge`/`closed_access_persists`: rule weights =
1268 gated weights, quota = regime quota identify governed and
preference-based access successors; closed access persists.
NEGATIVE `access_preference_blind_negative`: 1253 access successor
adopts without strict preference where 1268 keeps status quo.
NEGATIVE `negative_constant_governance`: every compatible path at
the 1270 witness adopts the challenger; median coalition refuses
clearing distributions in [3/4, 1]. Witnesses:
`feedback_closure_witness` (1256 stationary economy, singleton menu,
agenda outside menu, degenerate and labelled; compatibility derived)
and `governed_feedback_witness` (1270 witness, adoption happens).

**Built on.** Stage 1253 `GovernanceMenu`, `amendmentPayoff`,
`ruleSuccessor`, `lamUsed`, `gateParams`, `menu_successor_valid`,
`median_blocks_clearing`, `access_gates_activity`; Stage 1268
`gatedWeights`, `accessSuccessor`, `ClosedRegime`, `closed_no_reopening`, `preference_blind_superseded`,
`access_closure_absorbing`; Stage 1270 `realisedGame`, `GovernedCompatibility`, `GovernedEquilibrium`,
`governed_equilibrium_exists`, `governed_identification`,
`govSuccessor_witness`, `governed_clearing_can_fail`,
`governed_witness`; Stage 1266 `GovernanceGame`, `govSuccessor`,
`adoptStep`, `continuationPayoff`, `AccessBeats`,
`adoption_iff_beats_continuation`, `successor_in_menu`; Stage 1256
`Step'`, `GoodStates`, `equilibrium_witness`; Stage 1255
`DerivedRegime`, `DerivedSelection`, `outputAt`, `expenditureAt`;
Stage 1254 `InvariantStates`, `DomainBounds`.

**Status: PARTIAL.** Derived: compatibility from local closure plus
prescribed shares; equilibrium/identification consequences; necessary
production constraints; version obstruction; 1253/1268 bridges under
named identifications. Supplied: menu, agenda, rule, channels,
discount; prescribed share path; `FeedbackClosure` itself. Proving
closure from menu alone is false in general (version obstruction,
median refusal). Identifications `c.lo = par.lo`, cap at least one,
rule weights = capped/gated weights, zero discount are hypotheses.

**Not claimed.** Closure for arbitrary menus/agendas/parameters;
prescribed shares generated without closure; governance implying
clearing against median refusal; uniqueness; welfare optimality; any number about a real economy. -/

noncomputable section

namespace GovernanceProductionFeedback

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- **Local feedback closure.** From any good state carrying the
prescribed shares `game.shares t`, production can take one
derived step landing in the good set at the governance successor. -/
def FeedbackClosure (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds) (game : AmendmentBackwardInduction.GovernanceGame I)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J)) : Prop := ∀ (t : ℕ)
    (s : ESCBookBudgetDynamics.EndogenousState I P J), s ∈ Good → s.x = game.shares t →
    ∃ (sel : EndogenousDateConsistency.DerivedSelection J)
      (s' : ESCBookBudgetDynamics.EndogenousState I P J),
      EndogenousDateConsistency.DerivedRegime (I := I) (κ := κ) (J := J) (P := P) par b s sel ∧
        EndogenousFiniteHorizonExistence.Step' (I := I) (κ := κ) (J := J) (P := P) par sel s s' ∧
        s' ∈ Good ∧ s'.constitution = (AmendmentBackwardInduction.govSuccessor (I := I) game t
              (game.horizon - t - 1) s.constitution s.access).1 ∧ s'.access
          = (AmendmentBackwardInduction.govSuccessor (I := I) game t
              (game.horizon - t - 1) s.constitution s.access).2 ∧ s'.x = game.shares (t + 1)

#print axioms GovernanceProductionFeedback.FeedbackClosure

/-- Singleton menu at constitution `c` and access regime `r`,
whose agenda proposes the version successor of each — outside
the menu, so no proposal is ever adopted; degenerate, labelled. -/
def singletonMenu (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) :
    GovernanceFeedbackAndAmendment.GovernanceMenu I where
  constitutions := {c}
  accessRegimes := {r}
  agenda := fun _ => { c with version := c.version + 1 }
  agendaAccess := fun _ => { r with version := r.version + 1 }
  distribution := fun _ => 0
  auditIncidence := fun _ => 0
  accessValue := fun _ => 0

#print axioms GovernanceProductionFeedback.singletonMenu

/-- Governance game on the singleton menu: majority rule,
constant prescribed shares `x`, zero discount, horizon two.
Each field carries its own type on its own line. -/
def singletonGame (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) (x : I → ℝ) :
    AmendmentBackwardInduction.GovernanceGame I where
  menu := singletonMenu c r
  rule := VotingRulesOnMenu.majorityRule
  shares := fun _ => x
  discount := 0
  horizon := 2

#print axioms GovernanceProductionFeedback.singletonGame

omit [Nonempty I] in
/-- The governance successor on the singleton menu is the status
quo: both agenda proposals lie outside the menu, so neither
adoption test can fire, whatever the payoffs. -/
theorem govSuccessor_singletonGame (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) (x : I → ℝ) (t k : ℕ) :
    AmendmentBackwardInduction.govSuccessor (I := I) (singletonGame c r x) t k c r = (c, r) := by
  have hcnot : ({ c with version := c.version + 1 } : ComputeConstitutionalAmendments.Constitution)
        ∉ ({c} : Finset ComputeConstitutionalAmendments.Constitution) := by
    rw [Finset.mem_singleton]
    intro h
    have hv := congrArg ComputeConstitutionalAmendments.Constitution.version h
    simp at hv
  have hrnot : ({ r with version := r.version + 1 } :
        ComputeParticipationAccessGovernance.AccessRegime I) ∉ ({r} : Finset
          (ComputeParticipationAccessGovernance.AccessRegime I)) := by
    rw [Finset.mem_singleton]
    intro h
    have hv := congrArg (ComputeParticipationAccessGovernance.AccessRegime.version) h
    simp at hv
  simp [AmendmentBackwardInduction.govSuccessor, AmendmentBackwardInduction.adoptStep, singletonGame,
    singletonMenu, hcnot, hrnot]

#print axioms GovernanceProductionFeedback.govSuccessor_singletonGame

omit [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Share prescription closes the realised game.** If the
production path generates exactly the prescribed shares at
every date, the Stage 1270 realised game is the supplied game. -/
theorem realisedGame_eq_of_shares (game : AmendmentBackwardInduction.GovernanceGame I)
    (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
    (hx : ∀ t : ℕ, (state t).x = game.shares t) :
    GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J) game state = game := by
  obtain ⟨menu, rule, shares, discount, horizon⟩ := game
  have hshares : (fun t => (state t).x) = shares := funext hx
  simp [GovernedEconomyFinite.realisedGame, hshares]

#print axioms GovernanceProductionFeedback.realisedGame_eq_of_shares

omit [DecidableEq J] [Nonempty I] in
/-- **Principal theorem: compatibility derived from local
feedback closure.** If the good set lies in the Stage 1254
invariant domain and the initial state is good, compatibility follows. -/
theorem compatibility_of_feedback_closure (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J) (b : InvariantDomainAndTruncation.DomainBounds)
    (game : AmendmentBackwardInduction.GovernanceGame I)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J) (hGood : Good ⊆
      InvariantDomainAndTruncation.InvariantStates (I := I) (κ := κ) (J := J) (P := P) par game.menu b)
    (hs0 : s0 ∈ Good) (hx0 : s0.x = game.shares 0)
    (hclose : FeedbackClosure (I := I) (κ := κ) (J := J) (P := P) par b game Good) :
    GovernedEconomyFinite.GovernedCompatibility (I := I) (κ := κ) (J := J) (P := P) par b game s0 := by
  have hstep : ∀ (t : ℕ) (s : ESCBookBudgetDynamics.EndogenousState I P J),
      ∃ (sel : EndogenousDateConsistency.DerivedSelection J)
        (s' : ESCBookBudgetDynamics.EndogenousState I P J), s ∈ Good → s.x = game.shares t →
        EndogenousDateConsistency.DerivedRegime (I := I) (κ := κ) (J := J) (P := P) par b s sel ∧
          EndogenousFiniteHorizonExistence.Step' (I := I) (κ := κ) (J := J) (P := P) par sel s s' ∧
          s' ∈ Good ∧ s'.constitution = (AmendmentBackwardInduction.govSuccessor (I := I)
                game t (game.horizon - t - 1) s.constitution s.access).1 ∧ s'.access
            = (AmendmentBackwardInduction.govSuccessor (I := I)
                game t (game.horizon - t - 1) s.constitution s.access).2 ∧
          s'.x = game.shares (t + 1) := by
    intro t s
    by_cases hs : s ∈ Good ∧ s.x = game.shares t
    · obtain ⟨sel, s', h⟩ := hclose t s hs.1 hs.2
      exact ⟨sel, s', fun _ _ => h⟩
    · exact ⟨⟨0, 0, 0, fun _ => 0, 0, 0, 0⟩, s, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  choose selOf nextOf hnext using hstep
  set state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J :=
    fun t => Nat.rec s0 (fun t prev => nextOf t prev) t with hstate
  have hstate0 : state 0 = s0 := rfl
  have hstatesucc : ∀ t : ℕ, state (t + 1) = nextOf t (state t) := fun _ => rfl
  have hmem : ∀ t : ℕ, state t ∈ Good ∧ (state t).x = game.shares t := by
    intro t
    induction t with
    | zero => exact ⟨hs0, hx0⟩
    | succ t ih =>
      have h := hnext t (state t) ih.1 ih.2
      rw [hstatesucc t]
      exact ⟨h.2.2.1, h.2.2.2.2.2⟩
  refine ⟨state, fun t => selOf t (state t), hstate0, fun t => ?_⟩
  have h := hnext t (state t) (hmem t).1 (hmem t).2
  refine ⟨hGood (hmem t).1, h.1, ?_, fun _ => ?_⟩
  · rw [hstatesucc t]
    exact h.2.1
  · have hreal : GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J) game state = game :=
        realisedGame_eq_of_shares game state (fun t => (hmem t).2)
    rw [hreal, hstatesucc t]
    exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

#print axioms GovernanceProductionFeedback.compatibility_of_feedback_closure

omit [DecidableEq J] [Nonempty I] in
/-- **Governed equilibrium from feedback closure.** Stage 1270
`governed_equilibrium_exists` with its supplied compatibility
hypothesis replaced by the local closure condition. -/
theorem governed_equilibrium_of_feedback_closure
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid (I := I) (κ := κ) (J := J) par)
    (b : InvariantDomainAndTruncation.DomainBounds) (game : AmendmentBackwardInduction.GovernanceGame I)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J) (hGood : Good ⊆
      InvariantDomainAndTruncation.InvariantStates (I := I) (κ := κ) (J := J) (P := P) par game.menu b)
    (hs0 : s0 ∈ Good) (hx0 : s0.x = game.shares 0)
    (hclose : FeedbackClosure (I := I) (κ := κ) (J := J) (P := P) par b game Good)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) : ∃ ge : GovernedEconomyFinite.GovernedEquilibrium (I := I)
        (κ := κ) (J := J) (P := P) par b game, ge.eq.state 0 = s0 ∧
      AmendmentBackwardInduction.SubgamePerfect (I := I)
        (GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J) game ge.eq.state)
        (AmendmentBackwardInduction.govPath (I := I)
          (GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J) game ge.eq.state)
          (ge.eq.state 0).constitution (ge.eq.state 0).access) ∧
      ∀ i : I, AmendmentBackwardInduction.govValue (I := I)
          (GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J) game ge.eq.state)
          game.horizon 0 (ge.eq.state 0).constitution (ge.eq.state 0).access i
        = ∑ s ∈ Finset.range game.horizon, game.discount ^ s
              * GovernanceFeedbackAndAmendment.amendmentPayoff (I := I) game.menu (ge.eq.state s).x
                  (AmendmentBackwardInduction.govPath (I := I)
                    (GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J) game ge.eq.state)
                    (ge.eq.state 0).constitution (ge.eq.state 0).access (s + 1)).1 i :=
  GovernedEconomyFinite.governed_equilibrium_exists (I := I)
    (κ := κ) (J := J) (P := P) par V b game s0 hbK hbKc
    (compatibility_of_feedback_closure par b game Good s0 hGood hs0 hx0 hclose)

#print axioms GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure

omit [Nonempty I] in
/-- **Production identification along the governed path.** At
every date before the horizon the equilibrium derived from
feedback closure satisfies the spending equation at positive output. -/
theorem feedback_identification (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid (I := I) (κ := κ) (J := J) par)
    (b : InvariantDomainAndTruncation.DomainBounds) (game : AmendmentBackwardInduction.GovernanceGame I)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J) (hGood : Good ⊆
      InvariantDomainAndTruncation.InvariantStates (I := I) (κ := κ) (J := J) (P := P) par game.menu b)
    (hs0 : s0 ∈ Good) (hx0 : s0.x = game.shares 0)
    (hclose : FeedbackClosure (I := I) (κ := κ) (J := J) (P := P) par b game Good)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) (hcashMin0 : 0 ≤ b.cashMin) (t : ℕ) (ht : t < game.horizon) :
    ∃ ge : GovernedEconomyFinite.GovernedEquilibrium (I := I) (κ := κ) (J := J) (P := P) par b game,
      ge.eq.state 0 = s0 ∧ par.θ * EndogenousDateConsistency.expenditureAt (I := I)
          (κ := κ) (J := J) (P := P) par (ge.eq.state t) (ge.eq.sel t)
        = par.γ * EndogenousDateConsistency.outputAt (I := I)
            (κ := κ) (J := J) (P := P) par (ge.eq.state t) (ge.eq.sel t) ∧
      0 < EndogenousDateConsistency.outputAt (I := I) (κ := κ)
          (J := J) (P := P) par (ge.eq.state t) (ge.eq.sel t) ∧ ge.eq.price t
        = JointComputeFactorChoice.unitCost par.q par.a ∧ b.Kcmin ≤ (ge.eq.state t).Kc ∧
      b.cashMin ≤ (ge.eq.state t).stocks.cash ∧ b.reserveMin ≤ (ge.eq.state t).stocks.reserve ∧
      (ge.eq.state t).stocks.reserve ≤ (ge.eq.state t).stocks.cash ∧
      0 ≤ (ge.eq.state t).stocks.escrow := by
  obtain ⟨ge, hge0, -, -⟩ := governed_equilibrium_of_feedback_closure par V b game Good s0
      hGood hs0 hx0 hclose hbK hbKc
  have hid := GovernedEconomyFinite.governed_identification
    (I := I) (κ := κ) (J := J) (P := P) par V b game ge hbK hbKc hcashMin0 t ht
  exact ⟨ge, hge0, hid.2.1, hid.2.2.1, hid.2.2.2.1, hid.2.2.2.2.1, hid.2.2.2.2.2.1, hid.2.2.2.2.2.2.1,
    hid.2.2.2.2.2.2.2.1, hid.2.2.2.2.2.2.2.2.1⟩

#print axioms GovernanceProductionFeedback.feedback_identification

omit [DecidableEq J] [Nonempty I] in
/-- **Necessary production conditions on any compatible path.**
Compatibility is not only sufficient-side structure: any path
witnessing it satisfies the derived-step constraints at every date. -/
theorem compatibility_necessary_conditions (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J) (b : InvariantDomainAndTruncation.DomainBounds)
    (game : AmendmentBackwardInduction.GovernanceGame I)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hcomp : GovernedEconomyFinite.GovernedCompatibility (I := I)
      (κ := κ) (J := J) (P := P) par b game s0) :
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
      (sel : ℕ → EndogenousDateConsistency.DerivedSelection J), state 0 = s0 ∧ ∀ t : ℕ,
        state t ∈ InvariantDomainAndTruncation.InvariantStates
            (I := I) (κ := κ) (J := J) (P := P) par game.menu b ∧
        EndogenousDateConsistency.DerivedRegime (I := I) (κ := κ)
            (J := J) (P := P) par b (state t) (sel t) ∧
        EndogenousFiniteHorizonExistence.Step' (I := I) (κ := κ) (J := J) (P := P) par (sel t) (state t)
            (state (t + 1)) ∧ (t < game.horizon → (state (t + 1)).constitution
            = (AmendmentBackwardInduction.govSuccessor (I := I)
                (GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J) game state)
                t (game.horizon - t - 1) (state t).constitution (state t).access).1 ∧
          (state (t + 1)).access = (AmendmentBackwardInduction.govSuccessor (I := I)
                (GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J) game state)
                t (game.horizon - t - 1) (state t).constitution (state t).access).2) ∧
        ((state (t + 1)).constitution = (state t).constitution ∨
          ∃ (a : ComputeConstitutionalAmendments.Amendment) (S : Finset I),
            ComputeConstitutionalAmendments.Amends (state t).x (state t).constitution a S ∧
              (state (t + 1)).constitution = ComputeConstitutionalAmendments.applyAmendment
                    (state t).constitution a) ∧ ((state (t + 1)).access = (state t).access ∨
          ∃ (S : Finset I) (auth' subscribers' : Finset I),
            ComputeParticipationAccessGovernance.AdmitsVote (state t).x (state t).access S ∧
              (state (t + 1)).access = ComputeParticipationAccessGovernance.applyAccess
                    (state t).access auth' subscribers') ∧ (state (t + 1)).x
          = ConstrainedShares.stepK (I := I) (sel t).γi (sel t).lamUsed par.κ (state t).x ∧
        ((sel t).lamUsed = par.lam ∨ (sel t).lamUsed = VotedOwnership.votedRule par.lo (state t).x
                (state t).x) := by
  obtain ⟨state, sel, h0, hpath⟩ := hcomp
  refine ⟨state, sel, h0, fun t => ?_⟩
  obtain ⟨hdom, hreg, hstep, hsucc⟩ := hpath t
  have hstepCopy := hstep
  obtain ⟨hstepWith, -⟩ := hstepCopy
  exact ⟨hdom, hreg, hstep, hsucc, hstepWith.2.2.2.2.2.2.2.1, hstepWith.2.2.2.2.2.2.2.2,
    hstepWith.2.2.2.1, hstepWith.2.2.2.2.1⟩

#print axioms GovernanceProductionFeedback.compatibility_necessary_conditions

omit [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Constitution version arithmetic of a derived step.** The
successor constitution is the status quo, or an amendment
target at version exactly one above the current version. -/
theorem step_constitution_version (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (sel : EndogenousDateConsistency.DerivedSelection J)
    (s s' : ESCBookBudgetDynamics.EndogenousState I P J)
    (hstep : EndogenousFiniteHorizonExistence.Step' (I := I) (κ := κ) (J := J) (P := P) par sel s s') :
    s'.constitution = s.constitution ∨ ∃ (a : ComputeConstitutionalAmendments.Amendment) (S : Finset I),
        ComputeConstitutionalAmendments.Amends s.x s.constitution a S ∧ s'.constitution
            = ComputeConstitutionalAmendments.applyAmendment s.constitution a ∧
          s'.constitution.version = s.constitution.version + 1 := by
  obtain ⟨hstepWith, -⟩ := hstep
  rcases hstepWith.2.2.2.2.2.2.2.1 with heq | ⟨a, S, ham, heq⟩
  · exact Or.inl heq
  · refine Or.inr ⟨a, S, ham, heq, ?_⟩
    rw [heq]
    rfl

#print axioms GovernanceProductionFeedback.step_constitution_version

omit [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Access version arithmetic of a derived step.** The
successor access regime is the status quo, or an `AdmitsVote`
application at version exactly one above the current version. -/
theorem step_access_version (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (sel : EndogenousDateConsistency.DerivedSelection J)
    (s s' : ESCBookBudgetDynamics.EndogenousState I P J)
    (hstep : EndogenousFiniteHorizonExistence.Step' (I := I) (κ := κ) (J := J) (P := P) par sel s s') :
    s'.access = s.access ∨ ∃ (S : Finset I) (auth' subscribers' : Finset I),
        ComputeParticipationAccessGovernance.AdmitsVote s.x s.access S ∧ s'.access
            = ComputeParticipationAccessGovernance.applyAccess s.access auth' subscribers' ∧
          s'.access.version = s.access.version + 1 := by
  obtain ⟨hstepWith, -⟩ := hstep
  rcases hstepWith.2.2.2.2.2.2.2.2 with heq | ⟨S, auth', subscribers', hadm, heq⟩
  · exact Or.inl heq
  · refine Or.inr ⟨S, auth', subscribers', hadm, heq, ?_⟩
    rw [heq]
    rfl

#print axioms GovernanceProductionFeedback.step_access_version

omit [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **NEGATIVE: version mismatch blocks realisation.** If the
governance successor constitution has version neither equal to
the current version nor one above it, no derived step lands there. -/
theorem negative_version_mismatch_blocks (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J) (sel : EndogenousDateConsistency.DerivedSelection J)
    (s s' : ESCBookBudgetDynamics.EndogenousState I P J)
    (c' : ComputeConstitutionalAmendments.Constitution)
    (hstep : EndogenousFiniteHorizonExistence.Step' (I := I) (κ := κ) (J := J) (P := P) par sel s s')
    (hconst : s'.constitution = c') (hver : c'.version ≠ s.constitution.version)
    (hver1 : c'.version ≠ s.constitution.version + 1) : False := by
  rcases step_constitution_version par sel s s' hstep with heq | ⟨a, S, -, -, hversion⟩
  · exact hver (by rw [← hconst, heq])
  · exact hver1 (by rw [← hconst]; exact hversion)

#print axioms GovernanceProductionFeedback.negative_version_mismatch_blocks

omit [Nonempty I] in
/-- **Production channels at the governance successor.** The
successor constitution and access regime stay in the menu
(Stage 1266 `successor_in_menu`), with issuance and gate channels. -/
theorem successor_production_channels (game : AmendmentBackwardInduction.GovernanceGame I) (t k : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) (x : I → ℝ)
    (hc : c ∈ game.menu.constitutions) (hr : r ∈ game.menu.accessRegimes)
    (hranges : ∀ c' ∈ game.menu.constitutions, ∀ r' ∈ game.menu.accessRegimes,
        ComputeFeasibleStateInvariant.GovRanges (I := I) c' r') (hlo : ∀ c' ∈ game.menu.constitutions,
      0 ≤ c'.lo ∧ c'.lo ≤ 1) : (AmendmentBackwardInduction.govSuccessor (I := I) game t k
        c r).1 ∈ game.menu.constitutions ∧ (AmendmentBackwardInduction.govSuccessor (I := I) game t k
        c r).2 ∈ game.menu.accessRegimes ∧ ComputeFeasibleStateInvariant.GovRanges (I := I)
      (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1
      (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).2 ∧
    (GovernanceFeedbackAndAmendment.lamUsed (I := I)
        (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1 x
      = (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1.lo ∨
      GovernanceFeedbackAndAmendment.lamUsed (I := I)
        (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1 x = 1) ∧
    0 ≤ GovernanceFeedbackAndAmendment.lamUsed (I := I)
        (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1 x ∧
    GovernanceFeedbackAndAmendment.lamUsed (I := I)
        (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1 x ≤ 1 ∧
    GovernanceFeedbackAndAmendment.gateParams (AmendmentBackwardInduction.govSuccessor (I := I) game t k
          c r).1 = ((AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1.auditBudget,
          (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1.attestK,
          (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1.voteCap) := by
  have hmem := AmendmentBackwardInduction.successor_in_menu (I := I) game t k c r hc hr
  have hlam : GovernanceFeedbackAndAmendment.lamUsed (I := I)
          (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1 x
        = (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1.lo ∨
        GovernanceFeedbackAndAmendment.lamUsed (I := I)
          (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1 x = 1 := by
    unfold GovernanceFeedbackAndAmendment.lamUsed VotedOwnership.votedRule
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hloSucc := hlo _ hmem.1
  refine ⟨hmem.1, hmem.2, hranges _ hmem.1 _ hmem.2, hlam, ?_, ?_, rfl⟩
  · rcases hlam with h | h <;> rw [h]
    · exact hloSucc.1
    · exact zero_le_one
  · rcases hlam with h | h
    · rw [h]
      exact hloSucc.2
    · rw [h]

#print axioms GovernanceProductionFeedback.successor_production_channels

omit [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- **Issuance identification.** Stage 1253's
constitution-indexed issuance rule is the production step's
ballot under `c.lo = par.lo` and cap at least one. -/
theorem issuance_identification (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (c : ComputeConstitutionalAmendments.Constitution) (x : I → ℝ) (hx : VotedOwnership.Simplex x)
    (hlo : c.lo = par.lo) (hcap : 1 ≤ c.voteCap) (hlo0 : 0 ≤ par.lo) (hlo1 : par.lo ≤ 1) :
    GovernanceFeedbackAndAmendment.lamUsed (I := I) c x = VotedOwnership.votedRule par.lo x x ∧
      0 ≤ GovernanceFeedbackAndAmendment.lamUsed (I := I) c x ∧
      GovernanceFeedbackAndAmendment.lamUsed (I := I) c x ≤ 1 := by
  have hcapW : DynamicOwnershipVoteCaps.cappedWeights (I := I) c.voteCap x = x := by
    funext i
    unfold DynamicOwnershipVoteCaps.cappedWeights UnilateralControl.capped
    apply min_eq_left
    have hxi : x i ≤ 1 := by
      have h := Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)
      rw [hx.2] at h
      exact h
    linarith
  have heq : GovernanceFeedbackAndAmendment.lamUsed (I := I) c x
      = VotedOwnership.votedRule par.lo x x := by
    unfold GovernanceFeedbackAndAmendment.lamUsed
    rw [hcapW, hlo]
  refine ⟨heq, ?_, ?_⟩ <;> rw [heq] <;>
    unfold VotedOwnership.votedRule <;> split_ifs <;> linarith

#print axioms GovernanceProductionFeedback.issuance_identification

omit [Nonempty I] in
/-- **Constitution successor bridge, Stage 1253 to Stage
1266.** At zero discount the continuation payoff is the Stage
1253 channel payoff under the named weight/quota identifications. -/
theorem constitution_successor_bridge (game : AmendmentBackwardInduction.GovernanceGame I) (t k : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) (hdisc : game.discount = 0)
    (hw : game.rule.weights (game.shares t) = DynamicOwnershipVoteCaps.cappedWeights (I := I) c.voteCap
          (game.shares t)) (hq : game.rule.quota = c.amendQuota) :
    (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).1
      = (GovernanceFeedbackAndAmendment.ruleSuccessor (I := I) game.menu (game.shares t) c r).1 := by
  have hpay : ∀ (c' : ComputeConstitutionalAmendments.Constitution) (i : I),
      AmendmentBackwardInduction.continuationPayoff (I := I) game t k c' r i
        = GovernanceFeedbackAndAmendment.amendmentPayoff (I := I) game.menu (game.shares t) c' i := by
    intro c' i
    unfold AmendmentBackwardInduction.continuationPayoff
    rw [hdisc]
    simp
  have hcond : (game.menu.agenda c ∈ game.menu.constitutions ∧ VotingRulesOnMenu.Beats game.rule
          (fun c' i => AmendmentBackwardInduction.continuationPayoff (I := I) game t k c' r i)
          (game.shares t) (game.menu.agenda c) c) ↔ (game.menu.agenda c ∈ game.menu.constitutions ∧
        ∃ S : Finset I, VotingPower.Decisive (DynamicOwnershipVoteCaps.cappedWeights (I := I)
                c.voteCap (game.shares t)) c.amendQuota S ∧ ∀ i ∈ S,
              GovernanceFeedbackAndAmendment.amendmentPayoff (I := I) game.menu (game.shares t) c i
                < GovernanceFeedbackAndAmendment.amendmentPayoff (I := I) game.menu (game.shares t)
                    (game.menu.agenda c) i) := by
    constructor
    · rintro ⟨hmem, S, hdec, hpref⟩
      refine ⟨hmem, S, ?_, fun i hi => ?_⟩
      · rwa [hw, hq] at hdec
      · simpa only [hpay] using hpref i hi
    · rintro ⟨hmem, S, hdec, hpref⟩
      refine ⟨hmem, S, ?_, fun i hi => ?_⟩
      · rwa [hw, hq]
      · simpa only [hpay] using hpref i hi
  unfold AmendmentBackwardInduction.govSuccessor AmendmentBackwardInduction.adoptStep
    GovernanceFeedbackAndAmendment.ruleSuccessor
  by_cases h : game.menu.agenda c ∈ game.menu.constitutions ∧ ∃ S : Finset I, VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights (I := I) c.voteCap (game.shares t)) c.amendQuota S ∧
          ∀ i ∈ S, GovernanceFeedbackAndAmendment.amendmentPayoff (I := I) game.menu (game.shares t) c i
              < GovernanceFeedbackAndAmendment.amendmentPayoff (I := I) game.menu (game.shares t)
                  (game.menu.agenda c) i
  · rw [ite_eq_left (hcond.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun hg => h (hcond.mp hg)), ite_eq_right h]

#print axioms GovernanceProductionFeedback.constitution_successor_bridge

omit [Nonempty I] in
/-- **Access successor bridge, Stage 1268 to Stage 1266.**
With rule weights equal to Stage 1268 gated weights at the
current regime and rule quota equal to the regime quota. -/
theorem access_successor_bridge (game : AmendmentBackwardInduction.GovernanceGame I) (t k : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) (hw : game.rule.weights (game.shares t)
      = EndogenousAccess.gatedWeights (I := I) r (game.shares t)) (hq : game.rule.quota = r.quota) :
    EndogenousAccess.accessSuccessor (I := I) game.menu (fun r' i =>
          AmendmentBackwardInduction.continuationPayoff (I := I) game t k c r' i) (game.shares t) r
      = (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).2 := by
  have hcond : (game.menu.agendaAccess r ∈ game.menu.accessRegimes ∧ ∃ S : Finset I, VotingPower.Decisive
              (EndogenousAccess.gatedWeights (I := I) r (game.shares t)) r.quota S ∧ ∀ i ∈ S,
              AmendmentBackwardInduction.continuationPayoff (I := I) game t k c r i
                < AmendmentBackwardInduction.continuationPayoff (I := I) game t k c
                    (game.menu.agendaAccess r) i) ↔ (game.menu.agendaAccess r ∈ game.menu.accessRegimes ∧
        AmendmentBackwardInduction.AccessBeats (I := I) game.rule (fun r' i =>
            AmendmentBackwardInduction.continuationPayoff (I := I) game t k c r' i)
          (game.shares t) (game.menu.agendaAccess r) r) := by
    constructor
    · rintro ⟨hmem, S, hdec, hpref⟩
      exact ⟨hmem, S, by rwa [hw, hq], hpref⟩
    · rintro ⟨hmem, S, hdec, hpref⟩
      exact ⟨hmem, S, by rwa [hw, hq] at hdec, hpref⟩
  unfold EndogenousAccess.accessSuccessor AmendmentBackwardInduction.govSuccessor
    AmendmentBackwardInduction.adoptStep
  by_cases h : game.menu.agendaAccess r ∈ game.menu.accessRegimes ∧ ∃ S : Finset I, VotingPower.Decisive
            (EndogenousAccess.gatedWeights (I := I) r (game.shares t)) r.quota S ∧ ∀ i ∈ S,
            AmendmentBackwardInduction.continuationPayoff (I := I) game t k c r i
              < AmendmentBackwardInduction.continuationPayoff
                  (I := I) game t k c (game.menu.agendaAccess r) i
  · rw [ite_eq_left h, ite_eq_left (hcond.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hg => h (hcond.mpr hg))]

#print axioms GovernanceProductionFeedback.access_successor_bridge

omit [Nonempty I] in
/-- **Closed access persists in the governed successor.**
Under the gated-weight identification, a regime closed to the
complement of incumbents not preferring the agenda proposal persists. -/
theorem closed_access_persists (game : AmendmentBackwardInduction.GovernanceGame I) (t k : ℕ)
    (c : ComputeConstitutionalAmendments.Constitution)
    (r : ComputeParticipationAccessGovernance.AccessRegime I) (S : Finset I)
    (hw : game.rule.weights (game.shares t) = EndogenousAccess.gatedWeights (I := I) r (game.shares t))
    (hq : game.rule.quota = r.quota) (hclosed : EndogenousAccess.ClosedRegime (I := I) r S)
    (hq0 : 0 ≤ r.quota) (hx : ∀ i : I, 0 ≤ game.shares t i) (hinc : ∀ i ∈ S,
      ¬ AmendmentBackwardInduction.continuationPayoff (I := I) game t k c r i
        < AmendmentBackwardInduction.continuationPayoff (I := I)
            game t k c (game.menu.agendaAccess r) i) :
    (AmendmentBackwardInduction.govSuccessor (I := I) game t k c r).2 = r := by
  rw [← access_successor_bridge game t k c r hw hq]
  exact EndogenousAccess.closed_no_reopening (I := I) game.menu (fun r' i =>
      AmendmentBackwardInduction.continuationPayoff (I := I) game t k c r' i)
    (game.shares t) r S hclosed hq0 hx hinc

#print axioms GovernanceProductionFeedback.closed_access_persists

omit [Nonempty I] in
/-- **NEGATIVE: the preference-blind access successor cannot
run the loop.** Where the agenda regime is in-menu and some
`AdmitsVote` coalition exists without strict preference, forms differ. -/
theorem access_preference_blind_negative (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (pay : ComputeParticipationAccessGovernance.AccessRegime I → I → ℝ) (x : I → ℝ)
    (r : ComputeParticipationAccessGovernance.AccessRegime I)
    (c : ComputeConstitutionalAmendments.Constitution) (hmem : menu.agendaAccess r ∈ menu.accessRegimes)
    (hadm : ∃ S : Finset I, ComputeParticipationAccessGovernance.AdmitsVote x r S)
    (hnopref : ¬ ∃ S : Finset I, VotingPower.Decisive (EndogenousAccess.gatedWeights (I := I)
          r x) r.quota S ∧ ∀ i ∈ S, pay r i < pay (menu.agendaAccess r) i)
    (hne : menu.agendaAccess r ≠ r) : (GovernanceFeedbackAndAmendment.ruleSuccessor (I := I) menu x
        c r).2 = menu.agendaAccess r ∧ EndogenousAccess.accessSuccessor (I := I) menu pay x r = r ∧
    (GovernanceFeedbackAndAmendment.ruleSuccessor (I := I) menu x c r).2
      ≠ EndogenousAccess.accessSuccessor (I := I) menu pay x r := by
  have h := EndogenousAccess.preference_blind_superseded (I := I) menu pay x r hmem hadm hnopref
  refine ⟨h.1 c, h.2, ?_⟩
  rw [h.1 c, h.2]
  exact hne

#print axioms GovernanceProductionFeedback.access_preference_blind_negative

/-- **NEGATIVE: constant governance is incompatible at the
witness menu, and the median can block clearing.** Every path
witnessing compatibility at the Stage 1270 witness adopts the challenger. -/
theorem negative_constant_governance (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      (Fin 1) (Fin 1) (Fin 1)) (b : InvariantDomainAndTruncation.DomainBounds)
    (hcomp : GovernedEconomyFinite.GovernedCompatibility
      (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Unit) par b GovernedEconomyFinite.govGame
      EndogenousDateConsistency.witnessState) :
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1))
      (_sel : ℕ → EndogenousDateConsistency.DerivedSelection (Fin 1)),
      state 0 = EndogenousDateConsistency.witnessState ∧
      (state 1).constitution = GovernedEconomyFinite.govC1 ∧
      (state 1).access = GovernedEconomyFinite.govR0 ∧ (state 1).constitution ≠ (state 0).constitution ∧
      VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ)) (1 / 2) {0, 1} ∧ ∀ p : ℝ, 3 / 4 ≤ p → p ≤ 1 →
        ∀ i ∈ ({0, 1} : Finset (Fin 3)), -|p - ![0, 0, 1] i| < -|(0 : ℝ) - ![0, 0, 1] i| := by
  obtain ⟨state, sel, h0, hpath⟩ := hcomp
  have hsucc := (hpath 0).2.2.2 (by norm_num [GovernedEconomyFinite.govGame])
  rw [h0] at hsucc
  change (state 1).constitution = (AmendmentBackwardInduction.govSuccessor (I := Fin 1)
            (GovernedEconomyFinite.realisedGame (I := Fin 1) (P := Unit) (J := Fin 1)
              GovernedEconomyFinite.govGame state) 0 1 GovernedEconomyFinite.govC0
            GovernedEconomyFinite.govR0).1 ∧ (state 1).access
        = (AmendmentBackwardInduction.govSuccessor (I := Fin 1)
            (GovernedEconomyFinite.realisedGame (I := Fin 1) (P := Unit) (J := Fin 1)
              GovernedEconomyFinite.govGame state) 0 1 GovernedEconomyFinite.govC0
            GovernedEconomyFinite.govR0).2 at hsucc
  have hwit := GovernedEconomyFinite.govSuccessor_witness
    GovernedEconomyFinite.govGame state 0 1 rfl rfl rfl (by rw [h0]; rfl)
  have hc1 : (state 1).constitution = GovernedEconomyFinite.govC1 := by
    rw [hsucc.1, hwit.1]
  have hr1 : (state 1).access = GovernedEconomyFinite.govR0 := by
    rw [hsucc.2, hwit.1]
  refine ⟨state, sel, h0, hc1, hr1, ?_, GovernanceFeedbackAndAmendment.median_blocks_clearing⟩
  rw [hc1, h0]
  intro h
  have hv := congrArg ComputeConstitutionalAmendments.Constitution.version h
  norm_num [GovernedEconomyFinite.govC1, EndogenousDateConsistency.witnessState] at hv

#print axioms GovernanceProductionFeedback.negative_constant_governance

/-- **Non-vacuity witness for feedback closure.** The Stage
1256 stationary witness economy — unit stocks, derived regime
and self-step at the stationary selection, satisfies closure. -/
theorem feedback_closure_witness : ∃ (par :
      DynamicComputeEquilibriumState.ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (game : AmendmentBackwardInduction.GovernanceGame (Fin 1))
      (Good : Set (ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1)))
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1)),
      FeedbackClosure (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Unit) par b game Good ∧ s0 ∈ Good ∧
        Good ⊆ InvariantDomainAndTruncation.InvariantStates
            (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Unit) par game.menu b ∧ s0.x = game.shares 0 ∧
        GovernedEconomyFinite.GovernedCompatibility (I := Fin 1)
          (κ := Fin 1) (J := Fin 1) (P := Unit) par b game s0 := by
  obtain ⟨par, -, menu0, b, -, s0, sel, -, -, -, -, hdom0, hreg, hstep, -, -, -, -, -, -⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  obtain ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex,
    hcash, hres, hresle, hesc, -, -, hgov, hreceipts, hκpos⟩ := hdom0
  have hclosure : FeedbackClosure (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Unit) par b
      (singletonGame s0.constitution s0.access s0.x) {s0} := by
    intro t s hs _hx
    have hsEq : s = s0 := Set.mem_singleton_iff.mp hs
    rw [hsEq]
    refine ⟨sel, s0, hreg, hstep, Set.mem_singleton s0, ?_, ?_, rfl⟩
    · simp [govSuccessor_singletonGame]
    · simp [govSuccessor_singletonGame]
  have hdom' : ({s0} : Set (ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1)))
      ⊆ InvariantDomainAndTruncation.InvariantStates (I := Fin 1)
          (κ := Fin 1) (J := Fin 1) (P := Unit) par (singletonGame s0.constitution s0.access s0.x).menu
          b := by
    intro s hs
    have hsEq : s0 = s := (Set.mem_singleton_iff.mp hs).symm
    subst hsEq
    exact ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex,
      hcash, hres, hresle, hesc, Finset.mem_singleton_self _,
      Finset.mem_singleton_self _, hgov, hreceipts, hκpos⟩
  exact ⟨par, b, singletonGame s0.constitution s0.access s0.x,
    {s0}, s0, hclosure, Set.mem_singleton s0, hdom', rfl, compatibility_of_feedback_closure par b
      (singletonGame s0.constitution s0.access s0.x) {s0} s0 hdom' (Set.mem_singleton s0) rfl hclosure⟩

#print axioms GovernanceProductionFeedback.feedback_closure_witness

/-- **Non-vacuity witness with adoption.** The Stage 1270
witness economy: validity and positive floors hold,
compatibility holds, and the governed equilibrium adopts the challenger. -/
theorem governed_feedback_witness : ∃ (par :
      DynamicComputeEquilibriumState.ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : DynamicComputeEquilibriumState.ParamsValid (I := Fin 1) (κ := Fin 1) (J := Fin 1) par)
      (b : InvariantDomainAndTruncation.DomainBounds)
      (game : AmendmentBackwardInduction.GovernanceGame (Fin 1))
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1)), 0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      GovernedEconomyFinite.GovernedCompatibility (I := Fin 1)
          (κ := Fin 1) (J := Fin 1) (P := Unit) par b game s0 ∧
      (∃ ge : GovernedEconomyFinite.GovernedEquilibrium
            (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Unit) par b game, ge.eq.state 0 = s0 ∧
        (ge.eq.state 0).constitution = GovernedEconomyFinite.govC0 ∧ (ge.eq.state 1).constitution
          = GovernedEconomyFinite.govC1 ∧ (ge.eq.state 1).constitution ≠ (ge.eq.state 0).constitution ∧
        AmendmentBackwardInduction.SubgamePerfect (I := Fin 1)
          (GovernedEconomyFinite.realisedGame (I := Fin 1) (P := Unit) (J := Fin 1) game ge.eq.state)
          (AmendmentBackwardInduction.govPath (I := Fin 1)
            (GovernedEconomyFinite.realisedGame (I := Fin 1) (P := Unit) (J := Fin 1) game ge.eq.state)
            (ge.eq.state 0).constitution (ge.eq.state 0).access) ∧ (∀ t : ℕ,
          (GovernedEconomyFinite.realisedGame (I := Fin 1)
              (P := Unit) (J := Fin 1) game ge.eq.state).shares t = (ge.eq.state t).x)) ∧
      VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ)) (1 / 2) {0, 1} ∧ ∀ p : ℝ, 3 / 4 ≤ p → p ≤ 1 →
        ∀ i ∈ ({0, 1} : Finset (Fin 3)), -|p - ![0, 0, 1] i| < -|(0 : ℝ) - ![0, 0, 1] i| := by
  obtain ⟨par, V, b, game, s0, hbK, hbKc, hcomp, hge⟩ := GovernedEconomyFinite.governed_witness
  exact ⟨par, V, b, game, s0, hbK, hbKc, hcomp, hge,
    GovernanceFeedbackAndAmendment.median_blocks_clearing⟩

#print axioms GovernanceProductionFeedback.governed_feedback_witness

/-- **Headline witness.** The concrete stationary economy with
the singleton governance game has feedback closure. Applying
`governed_equilibrium_of_feedback_closure` gives a governed
equilibrium starting at the witness state. -/
theorem governed_equilibrium_of_feedback_closure_witness :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (game : AmendmentBackwardInduction.GovernanceGame (Fin 1))
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      ∃ ge : GovernedEconomyFinite.GovernedEquilibrium
          (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Unit)
          par b game,
        ge.eq.state 0 = s0 := by
  obtain ⟨par, V, menu0, b, -, s0, sel, -, -, hbK, hbKc, hdom0,
    hreg, hstep, -, -, -, -, -, -⟩ :=
    EndogenousFiniteHorizonExistence.equilibrium_witness
  obtain ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex,
    hcash, hres, hresle, hesc, -, -, hgov, hreceipts, hκpos⟩ :=
    hdom0
  have hclosure : FeedbackClosure (I := Fin 1) (κ := Fin 1)
      (J := Fin 1) (P := Unit) par b
      (singletonGame s0.constitution s0.access s0.x) {s0} := by
    intro t s hs _hx
    have hsEq : s = s0 := Set.mem_singleton_iff.mp hs
    rw [hsEq]
    refine ⟨sel, s0, hreg, hstep, Set.mem_singleton s0, ?_, ?_,
      rfl⟩
    · simp [govSuccessor_singletonGame]
    · simp [govSuccessor_singletonGame]
  have hdom' : ({s0} : Set
        (ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)))
      ⊆ InvariantDomainAndTruncation.InvariantStates
          (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Unit)
          par
          (singletonGame s0.constitution s0.access s0.x).menu
          b := by
    intro s hs
    have hsEq : s0 = s := (Set.mem_singleton_iff.mp hs).symm
    subst hsEq
    exact ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex,
      hcash, hres, hresle, hesc, Finset.mem_singleton_self _,
      Finset.mem_singleton_self _, hgov, hreceipts, hκpos⟩
  obtain ⟨ge, hge, -, -⟩ :=
    governed_equilibrium_of_feedback_closure par V b
      (singletonGame s0.constitution s0.access s0.x) {s0} s0
      hdom' (Set.mem_singleton s0) rfl hclosure hbK hbKc
  exact ⟨par, b, singletonGame s0.constitution s0.access s0.x,
    s0, ge, hge⟩

#print axioms GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure_witness

end GovernanceProductionFeedback

end
