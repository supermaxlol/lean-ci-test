/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstitutionMenu
import AmendmentBackwardInduction
import AmendmentCycles
import EndogenousAccess
import ConstitutionalSafeguards
import EndogenousFiniteHorizonExistence

/-!
# Governed economy, finite horizon (Stage 1270)

Milestone 4 in full: Wave A (Stages 1247–1256, derived context,
literal `DateConsistency` on the invariant domain, finite-horizon
existence with no context field) joined to Milestone 3 governance
(Stages 1264–1269: constitution menu, voting rules, backward
induction, cycles, endogenous access, safeguards) in one
finite-horizon loop. The only governance primitives are the menu
of constitutions and access regimes, the agenda, the voting rule
and the payoff channels (Stage 1253). Release point.

**The shares-consistency join, route stated.** Stage 1266 backward
induction takes a share path `game.shares` as an interface; Wave A
generates shares along the equilibrium path, and the constitution
adopted changes issuance, hence future shares. This stage does not
add a free `shares_consistent` field to be assumed. Instead the
governance game is evaluated at realised shares by definition:
`realisedGame game state` is `game` with its share interface
replaced by `fun t => (state t).x`, so share consistency is
`rfl` (`shares_realised`), and the adoption test at each date
compares continuation payoffs computed at the shares the economy
actually generates. What remains is one named compatibility
hypothesis, `GovernedCompatibility`: a Wave A path (domain,
regime, derived step at every date) whose constitution and access
successors are exactly the backward-induction successors of the
realised game. This is route (b) of the design with route (a)'s
realised-share evaluation built into the definition; proving
compatibility from the menu alone is false in general
(`governed_clearing_can_fail`: adoption moves the constitution
whether or not a constant-governance path clears, and Stage 1253
`median_blocks_clearing` shows a decisive coalition refusing every
distribution in the clearing range). The witness discharges
compatibility at a concrete economy where adoption actually
happens, so the principal theorem is not vacuous.

**Supplied:** parameters with validity, domain bounds with
positive floors, the menu, agenda, rule, payoff channels and
discount inside `game`, the initial state, and the named
compatibility path. **Derived:** the governed equilibrium at the
game horizon, its constitution/access path as the Stage 1266
backward-induction path at realised shares, subgame perfection
and the value-sum identity at realised shares, per-date clearing
identification and viability floors, and share consistency by
definition.

* `governed_equilibrium_exists` (principal): under validity,
  positive floors and `GovernedCompatibility`, a
  `GovernedEquilibrium` exists from the initial state, its
  governance path is subgame-perfect for the realised game, and
  the Stage 1266 value-sum identity holds at realised shares.
* `shares_realised`: the realised game's share interface is the
  equilibrium share path, definitionally; menu, rule, discount
  and horizon are unchanged.
* `governed_identification`: per date before the horizon, the
  Stage 1174 `JointClearing`, Stage 1155 `ClearsAt` and Stage
  1173 `Funding` forms (Stage 1256 identification), the derived
  spending equation at positive output, price at unit cost, the
  Stage 1254 viability floor, and subgame perfection of the
  governance path.
* `governed_clearing_can_fail` (NEGATIVE): at the witness menu
  the backward-induction successor adopts the challenger
  constitution, so no constant-governance path is governed there;
  and Stage 1253's median exhibit refuses every distribution in
  `[3/4, 1]`. Compatibility is a real condition, not a formality.
* `acceptance_tests_milestone3`: quantified headline legs of
  Stages 1264–1269 in landed form — menu value multiplicity
  (1264), backward induction (1266), majority cycle and
  supermajority stability (1267), closure under safeguards
  (1268/1269).
* `boundaries_milestone3` (NEGATIVE): retained opens bundled —
  agenda dependence (1266), majority cycle with no unbeaten
  constitution (1267), rule choice not itself chosen (1265),
  safeguards amendable by a decisive coalition (1269), median
  refusal of the clearing distribution (1253). "The governed
  ownership economy, restricted model, fully endogenous" is
  claimed only with this list and the compatibility hypothesis
  attached.
* `governed_witness`: non-vacuity. The Stage 1256 stationary
  witness economy extended to a two-constitution menu whose
  distribution channel reads the constitution version: the
  challenger is adopted at date `0`, clearing holds at both
  dates, shares are realised, and every hypothesis of the
  principal theorem is discharged.

**Built on.** Stage 1256 (endogenous equilibrium, identification,
viability, witness), Stage 1255 (`ctxOf`, regime, clearing),
Stage 1254 (invariant domain, floors), Stage 1253 (menu, payoff
channels, `median_blocks_clearing`), Stage 1264 (menu values,
multiplicity), Stage 1265 (voting rules, `Beats`), Stage 1266
(backward induction, `govPath`, subgame perfection), Stage 1267
(cycle, supermajority stability), Stage 1268 (access in the
loop), Stage 1269 (safeguards), Stage 1245 (multiplicity
boundaries, via 1264), Stage 1246 (viability slack, via 1256).

**Status: PARTIAL.** Slack price at unit cost, identical operator
technology, finite menu, supplied agenda/rule/channels, and the
named compatibility hypothesis whose menu-only derivation is
open. Infinite-horizon and stochastic governance, identity
behind weights, metering truth and rule endogeneity remain open.
Draft, not yet compiled; CI is the first compiler. Manifest,
lakefile and axiom-log entries follow CI confirmation.

**Not claimed.** Existence for arbitrary menus or agendas;
uniqueness of path, selection or ownership split; that the
payoff channels are the right ones; welfare optimality; any
number about a real economy.
-/

noncomputable section

namespace GovernedEconomyFinite

open Finset
open DynamicComputeEquilibriumState
open EndogenousDateConsistency
open EndogenousFiniteHorizonExistence
open AmendmentBackwardInduction

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The governance game evaluated at realised shares: Stage 1266's
share interface replaced by the shares the Wave A path generates.
Menu, agenda, rule, payoff channels, discount and horizon are the
game's own; only the interface is closed. Share consistency for
this game is definitional (`shares_realised`), never a field to
be assumed. -/
def realisedGame (game : GovernanceGame I)
    (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J) :
    GovernanceGame I where
  menu := game.menu
  rule := game.rule
  shares := fun t => (state t).x
  discount := game.discount
  horizon := game.horizon

#print axioms GovernedEconomyFinite.realisedGame

omit [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J] in
/-- Share consistency is definitional for the realised game, and
the governance primitives pass through unchanged. -/
theorem shares_realised (game : GovernanceGame I)
    (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J) :
    (∀ t : ℕ, (realisedGame game state).shares t = (state t).x) ∧
    (realisedGame game state).menu = game.menu ∧
    (realisedGame game state).rule = game.rule ∧
    (realisedGame game state).discount = game.discount ∧
    (realisedGame game state).horizon = game.horizon :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩

#print axioms GovernedEconomyFinite.shares_realised

/-- **The named compatibility condition.** A Wave A path from the
initial state — invariant domain, derived regime and derived step
at every date, in Stage 1256's form — whose constitution and
access successors before the horizon are exactly the Stage 1266
backward-induction successors of the realised game. This is the
one hypothesis joining governance to clearing: Stage 1253
`median_blocks_clearing` shows it can fail for a menu whose
decisive coalition refuses the clearing distribution, and
`governed_clearing_can_fail` shows adoption moves the constitution
regardless of clearing. It is stated, not hidden in a quantifier;
`governed_witness` discharges it at a concrete economy. -/
def GovernedCompatibility (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : GovernanceGame I)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J) : Prop :=
  ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
    (sel : ℕ → DerivedSelection J),
    state 0 = s0 ∧
    ∀ t : ℕ,
      state t ∈ InvariantDomainAndTruncation.InvariantStates par
          game.menu b ∧
      DerivedRegime par b (state t) (sel t) ∧
      Step' par (sel t) (state t) (state (t + 1)) ∧
      (t < game.horizon →
        (state (t + 1)).constitution
          = (govSuccessor (realisedGame game state) t
              (game.horizon - t - 1) (state t).constitution
              (state t).access).1 ∧
        (state (t + 1)).access
          = (govSuccessor (realisedGame game state) t
              (game.horizon - t - 1) (state t).constitution
              (state t).access).2)

#print axioms GovernedEconomyFinite.GovernedCompatibility

/-- Finite-horizon governed equilibrium: a Stage 1256 endogenous
equilibrium at the game menu and horizon whose constitution and
access path is the Stage 1266 backward-induction path of the
realised game. There is no context field (Stage 1255 `ctxOf`), no
supplied constitution path (the path is `govPath` of the realised
game), and no share-consistency field (realised shares are the
state shares by definition). Each field carries its own type on
its own line. -/
structure GovernedEquilibrium (par : ComputeEquilibriumParams I κ J)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : GovernanceGame I) where
  eq : EndogenousEquilibrium (P := P) par game.menu b game.horizon
  governance : ∀ t : ℕ, t ≤ game.horizon →
    (eq.state t).constitution
      = (govPath (realisedGame game eq.state)
          (eq.state 0).constitution (eq.state 0).access t).1 ∧
    (eq.state t).access
      = (govPath (realisedGame game eq.state)
          (eq.state 0).constitution (eq.state 0).access t).2

#print axioms GovernedEconomyFinite.GovernedEquilibrium

omit [Nonempty I] [DecidableEq J] in
/-- **Principal theorem: governed existence at realised shares.**
Under parameter validity, positive domain floors and the named
compatibility condition, a governed equilibrium exists from the
initial state at the game horizon; its governance path is
subgame-perfect for the realised game (Stage 1266), and the
value-sum identity holds with payoffs evaluated at the shares the
economy generates. The constitution/access path is derived by
backward induction, clearing is derived date by date (Stage
1255), and shares are realised by definition — the only supplied
governance objects are the menu, agenda, rule and channels inside
`game`, plus compatibility, whose necessity in form is
`governed_clearing_can_fail` and whose satisfiability is
`governed_witness`. -/
theorem governed_equilibrium_exists
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : GovernanceGame I)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (hcomp : GovernedCompatibility par b game s0) :
    ∃ ge : GovernedEquilibrium (P := P) par b game,
      ge.eq.state 0 = s0 ∧
      SubgamePerfect (realisedGame game ge.eq.state)
        (govPath (realisedGame game ge.eq.state)
          (ge.eq.state 0).constitution (ge.eq.state 0).access) ∧
      ∀ i : I, govValue (realisedGame game ge.eq.state)
          game.horizon 0 (ge.eq.state 0).constitution
          (ge.eq.state 0).access i
        = ∑ s ∈ Finset.range game.horizon,
            game.discount ^ s
              * GovernanceFeedbackAndAmendment.amendmentPayoff
                  game.menu (ge.eq.state s).x
                  (govPath (realisedGame game ge.eq.state)
                    (ge.eq.state 0).constitution
                    (ge.eq.state 0).access (s + 1)).1 i := by
  obtain ⟨state, sel, h0, hpath⟩ := hcomp
  have hgov : ∀ t : ℕ, t ≤ game.horizon →
      (state t).constitution
        = (govPath (realisedGame game state)
            (state 0).constitution (state 0).access t).1 ∧
      (state t).access
        = (govPath (realisedGame game state)
            (state 0).constitution (state 0).access t).2 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ t ih =>
      intro ht
      have htlt : t < game.horizon := ht
      have hih := ih htlt.le
      have hsucc := (hpath t).2.2.2 htlt
      have hkey : govPath (realisedGame game state)
            (state 0).constitution (state 0).access (t + 1)
          = govSuccessor (realisedGame game state) t
              (game.horizon - t - 1) (state t).constitution
              (state t).access := by
        show govSuccessor (realisedGame game state) (0 + t)
            (game.horizon - t - 1)
            (govPathFrom (realisedGame game state) 0 game.horizon
              (state 0).constitution (state 0).access t).1
            (govPathFrom (realisedGame game state) 0 game.horizon
              (state 0).constitution (state 0).access t).2
          = govSuccessor (realisedGame game state) t
              (game.horizon - t - 1) (state t).constitution
              (state t).access
        have h1 : (govPathFrom (realisedGame game state) 0
              game.horizon (state 0).constitution
              (state 0).access t).1 = (state t).constitution :=
          hih.1.symm
        have h2 : (govPathFrom (realisedGame game state) 0
              game.horizon (state 0).constitution
              (state 0).access t).2 = (state t).access :=
          hih.2.symm
        rw [h1, h2, zero_add]
      rw [hkey]
      exact hsucc
  have hdom0 := (hpath 0).1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcmem, hrmem, -, -, -⟩ :=
    hdom0
  have hbi := backward_induction_exists
    (realisedGame game state) (state 0).constitution
    (state 0).access hcmem hrmem
  refine ⟨⟨⟨state, sel,
      fun _ => JointComputeFactorChoice.unitCost par.q par.a,
      fun t _ => (hpath t).1, fun t _ => (hpath t).2.1,
      fun t _ => derived_clearing par V game.menu b (state t)
        (sel t) (hpath t).1 hbK hbKc (hpath t).2.1,
      fun t _ => (hpath t).2.2.1, fun _ _ => rfl,
      (hpath game.horizon).1⟩, hgov⟩, h0, hbi.2.1, fun i => ?_⟩
  have hval := hbi.2.2 i
  rw [show (realisedGame game state).horizon = game.horizon
      from rfl] at hval
  refine hval.trans (Finset.sum_congr rfl fun s _ => ?_)
  rfl

#print axioms GovernedEconomyFinite.governed_equilibrium_exists

omit [Nonempty I] in
/-- **Identification along the governed path.** Each date before
the horizon carries the Stage 1174 `JointClearing`, Stage 1155
`ClearsAt` and Stage 1173 `Funding` forms of Stage 1256
identification, the derived spending equation at positive output
and price at unit cost; every date up to the horizon is above the
Stage 1254 viability floor; and the governance path is
subgame-perfect for the realised game. Multiplicity inside the
tuple (dispatch ties, rent splits, ownership split) is retained,
Stage 1245 via Stage 1264. -/
theorem governed_identification
    (par : ComputeEquilibriumParams I κ J) (V : ParamsValid par)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : GovernanceGame I) (ge : GovernedEquilibrium (P := P) par b game)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin)
    (hcashMin0 : 0 ≤ b.cashMin) (t : ℕ) (ht : t < game.horizon) :
    (∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc w r : ℝ),
      gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
        par.θ (JointComputeFactorChoice.unitCost par.q par.a)
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).expenditure ∧
      alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).Rg
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).Rc
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).funds ∧
      JointGoodsLabourComputeClearing.JointClearing
        par.A par.α par.γ (ge.eq.state t).K (ge.eq.sel t).L C w r
        (JointComputeFactorChoice.unitCost par.q par.a) gc.1
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).invGoods
        (JointComputeFactorChoice.unitCost par.q par.a * gc.2)
        par.q par.a ∧
      DynamicOperatorMarketClearing.ClearsAt
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).cost
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).cap
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).req
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).inputs
        (JointComputeFactorChoice.unitCost par.q par.a * gc.2)
        (JointComputeFactorChoice.unitCost par.q par.a) gc.2 x ∧
      FirmComputeInvestmentFunding.Funding
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).savings
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).retained
        (ctxOf par (ge.eq.state t) (ge.eq.sel t)).invGoods
        ((ctxOf par (ge.eq.state t) (ge.eq.sel t)).funds
          - alloc)) ∧
    par.θ * expenditureAt par (ge.eq.state t) (ge.eq.sel t)
      = par.γ * outputAt par (ge.eq.state t) (ge.eq.sel t) ∧
    0 < outputAt par (ge.eq.state t) (ge.eq.sel t) ∧
    ge.eq.price t
      = JointComputeFactorChoice.unitCost par.q par.a ∧
    b.Kcmin ≤ (ge.eq.state t).Kc ∧
    b.cashMin ≤ (ge.eq.state t).stocks.cash ∧
    b.reserveMin ≤ (ge.eq.state t).stocks.reserve ∧
    (ge.eq.state t).stocks.reserve
      ≤ (ge.eq.state t).stocks.cash ∧
    0 ≤ (ge.eq.state t).stocks.escrow ∧
    SubgamePerfect (realisedGame game ge.eq.state)
      (govPath (realisedGame game ge.eq.state)
        (ge.eq.state 0).constitution (ge.eq.state 0).access) := by
  obtain ⟨hid, hspend, hY, hprice⟩ :=
    endogenous_identification par V game.menu b game.horizon ge.eq
      hbK hbKc t ht
  obtain ⟨hKc, hcash, hres, hresle, hesc, -⟩ :=
    viability_joined par game.menu b game.horizon ge.eq hcashMin0
      t ht.le
  have hdom0 := ge.eq.inDomain 0 (Nat.zero_le _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcmem, hrmem, -, -, -⟩ :=
    hdom0
  exact ⟨hid, hspend, hY, hprice, hKc, hcash, hres, hresle, hesc,
    (backward_induction_exists (realisedGame game ge.eq.state)
      (ge.eq.state 0).constitution (ge.eq.state 0).access
      hcmem hrmem).2.1⟩

#print axioms GovernedEconomyFinite.governed_identification

/-- Witness status-quo constitution: the Stage 1255 witness
constitution, version zero. -/
def govC0 : ComputeConstitutionalAmendments.Constitution :=
  ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩

#print axioms GovernedEconomyFinite.govC0

/-- Witness challenger constitution: identical ranges, version
one. The distribution channel below reads the version, so the
challenger pays strictly more through the landed channel. -/
def govC1 : ComputeConstitutionalAmendments.Constitution :=
  ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 1⟩

#print axioms GovernedEconomyFinite.govC1

/-- Witness access regime: the Stage 1255 witness regime. -/
def govR0 :
    ComputeParticipationAccessGovernance.AccessRegime (Fin 1) :=
  ⟨∅, ∅, 1 / 2, 0⟩

#print axioms GovernedEconomyFinite.govR0

open Classical in
/-- Witness two-constitution menu: agenda proposes the challenger
against the status quo and itself thereafter, access agenda is the
identity, distribution channel is the constitution version, audit
and access channels are zero. -/
def govMenu2 :
    GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1) where
  constitutions := {govC0, govC1}
  accessRegimes := {govR0}
  agenda := fun c => if c = govC0 then govC1 else c
  agendaAccess := id
  distribution := fun c => c.version
  auditIncidence := fun _ => 0
  accessValue := fun _ => 0

#print axioms GovernedEconomyFinite.govMenu2

/-- Witness governance game: majority rule, zero discount (so
continuation payoff is the current-date channel payoff), horizon
two. The supplied share interface is irrelevant — the realised
game replaces it — and is set to full ownership. -/
def govGame : GovernanceGame (Fin 1) where
  menu := govMenu2
  rule := VotingRulesOnMenu.majorityRule
  shares := fun _ _ => 1
  discount := 0
  horizon := 2

#print axioms GovernedEconomyFinite.govGame

/-- **Adoption computation at full ownership.** For any game with
the witness menu, majority rule and zero discount, evaluated at a
path whose date-`t` shares are full ownership, the
backward-induction successor adopts the challenger against the
status quo and keeps it thereafter, access unchanged. The
challenger beats the status quo through the distribution channel
(`1` against `0` at the single holder, decisive at quota `1/2`
strictly), and no access regime beats itself. This is the
computation both the NEGATIVE and the witness consume. -/
theorem govSuccessor_witness (game : GovernanceGame (Fin 1))
    (state : ℕ → ESCBookBudgetDynamics.EndogenousState (Fin 1)
      Unit (Fin 1))
    (t k : ℕ) (hmenu : game.menu = govMenu2)
    (hrule : game.rule = VotingRulesOnMenu.majorityRule)
    (hdisc : game.discount = 0)
    (hx : (state t).x = fun _ => 1) :
    govSuccessor (realisedGame game state) t k govC0 govR0
        = (govC1, govR0) ∧
      govSuccessor (realisedGame game state) t k govC1 govR0
        = (govC1, govR0) := by
  have hpay : ∀ (c' : ComputeConstitutionalAmendments.Constitution)
      (r' : ComputeParticipationAccessGovernance.AccessRegime
        (Fin 1)) (i : Fin 1),
      continuationPayoff (realisedGame game state) t k c' r' i
        = c'.version := by
    intro c' r' i
    unfold continuationPayoff
      GovernanceFeedbackAndAmendment.amendmentPayoff
    simp [realisedGame, hmenu, hx, govMenu2, hdisc]
  have hdec : VotingPower.Decisive (fun _ : Fin 1 => (1 : ℝ))
      (1 / 2) {0} := by
    unfold VotingPower.Decisive VotingPower.weight
    simp
    norm_num
  have hbeats : VotingRulesOnMenu.Beats
      VotingRulesOnMenu.majorityRule
      (fun c' i => continuationPayoff (realisedGame game state)
        t k c' govR0 i)
      ((realisedGame game state).shares t) govC1 govC0 := by
    refine ⟨{0}, ?_, fun i _ => ?_⟩
    · show VotingPower.Decisive
        (VotingRulesOnMenu.majorityRule.weights
          ((realisedGame game state).shares t))
        VotingRulesOnMenu.majorityRule.quota {0}
      simp only [realisedGame, hx]
      exact hdec
    · show continuationPayoff (realisedGame game state) t k govC0
          govR0 i
        < continuationPayoff (realisedGame game state) t k govC1
          govR0 i
      rw [hpay govC0 govR0 i, hpay govC1 govR0 i]
      norm_num [govC0, govC1]
  have hnoBeats : ¬ VotingRulesOnMenu.Beats
      VotingRulesOnMenu.majorityRule
      (fun c' i => continuationPayoff (realisedGame game state)
        t k c' govR0 i)
      ((realisedGame game state).shares t) govC1 govC1 := by
    rintro ⟨S, hdecS, hlt⟩
    have hne : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [realisedGame, hx] at hdecS
      unfold VotingPower.Decisive VotingPower.weight at hdecS
      simp [VotingRulesOnMenu.majorityRule] at hdecS
      norm_num at hdecS
    obtain ⟨i, hi⟩ := hne
    exact lt_irrefl _ (hlt i hi)
  have hnoAccess : ∀ c :
        ComputeConstitutionalAmendments.Constitution,
      ¬ AccessBeats VotingRulesOnMenu.majorityRule
        (fun r' i => continuationPayoff (realisedGame game state)
          t k c r' i)
        ((realisedGame game state).shares t) govR0 govR0 := by
    intro c hacc
    obtain ⟨S, hdecS, hlt⟩ := hacc
    have hne : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [realisedGame, hx] at hdecS
      unfold VotingPower.Decisive VotingPower.weight at hdecS
      simp [VotingRulesOnMenu.majorityRule] at hdecS
      norm_num at hdecS
    obtain ⟨i, hi⟩ := hne
    exact lt_irrefl _ (hlt i hi)
  have hc10 : govC1 ≠ govC0 := by
    intro h
    have hv := congrArg
      ComputeConstitutionalAmendments.Constitution.version h
    norm_num [govC0, govC1] at hv
  constructor
  · apply Prod.ext
    · show (adoptStep (realisedGame game state)
          (continuationPayoff (realisedGame game state) t k)
          ((realisedGame game state).shares t) govC0 govR0).1
        = govC1
      have hag0 : (realisedGame game state).menu.agenda govC0
          = govC1 := by
        simp [realisedGame, hmenu, govMenu2]
      have hcond : (realisedGame game state).menu.agenda govC0
            ∈ (realisedGame game state).menu.constitutions ∧
          VotingRulesOnMenu.Beats (realisedGame game state).rule
            (fun c' i => continuationPayoff
              (realisedGame game state) t k c' govR0 i)
            ((realisedGame game state).shares t)
            ((realisedGame game state).menu.agenda govC0) govC0 := by
        refine ⟨by simp [realisedGame, hmenu, govMenu2], ?_⟩
        rw [hag0, show (realisedGame game state).rule
            = VotingRulesOnMenu.majorityRule from hrule]
        exact hbeats
      unfold adoptStep
      dsimp only
      rw [ite_eq_left hcond]
      exact hag0
    · show (adoptStep (realisedGame game state)
          (continuationPayoff (realisedGame game state) t k)
          ((realisedGame game state).shares t) govC0 govR0).2
        = govR0
      have hagR : (realisedGame game state).menu.agendaAccess govR0
          = govR0 := by
        simp [realisedGame, hmenu, govMenu2]
      have hcond : ¬ ((realisedGame game state).menu.agendaAccess
              govR0
            ∈ (realisedGame game state).menu.accessRegimes ∧
          AccessBeats (realisedGame game state).rule
            (fun r' i => continuationPayoff
              (realisedGame game state) t k govC0 r' i)
            ((realisedGame game state).shares t)
            ((realisedGame game state).menu.agendaAccess govR0)
            govR0) := by
        rintro ⟨-, hacc⟩
        rw [hagR, show (realisedGame game state).rule
            = VotingRulesOnMenu.majorityRule from hrule] at hacc
        exact hnoAccess govC0 hacc
      unfold adoptStep
      dsimp only
      rw [ite_eq_right hcond]
  · apply Prod.ext
    · show (adoptStep (realisedGame game state)
          (continuationPayoff (realisedGame game state) t k)
          ((realisedGame game state).shares t) govC1 govR0).1
        = govC1
      have hag : (realisedGame game state).menu.agenda govC1
          = govC1 := by
        simp [realisedGame, hmenu, govMenu2, hc10]
      have hcond : ¬ ((realisedGame game state).menu.agenda govC1
            ∈ (realisedGame game state).menu.constitutions ∧
          VotingRulesOnMenu.Beats (realisedGame game state).rule
            (fun c' i => continuationPayoff
              (realisedGame game state) t k c' govR0 i)
            ((realisedGame game state).shares t)
            ((realisedGame game state).menu.agenda govC1) govC1) := by
        rintro ⟨-, hbeats'⟩
        rw [hag, show (realisedGame game state).rule
            = VotingRulesOnMenu.majorityRule from hrule] at hbeats'
        exact hnoBeats hbeats'
      unfold adoptStep
      dsimp only
      rw [ite_eq_right hcond]
    · show (adoptStep (realisedGame game state)
          (continuationPayoff (realisedGame game state) t k)
          ((realisedGame game state).shares t) govC1 govR0).2
        = govR0
      have hagR : (realisedGame game state).menu.agendaAccess govR0
          = govR0 := by
        simp [realisedGame, hmenu, govMenu2]
      have hcond : ¬ ((realisedGame game state).menu.agendaAccess
              govR0
            ∈ (realisedGame game state).menu.accessRegimes ∧
          AccessBeats (realisedGame game state).rule
            (fun r' i => continuationPayoff
              (realisedGame game state) t k govC1 r' i)
            ((realisedGame game state).shares t)
            ((realisedGame game state).menu.agendaAccess govR0)
            govR0) := by
        rintro ⟨-, hacc⟩
        rw [hagR, show (realisedGame game state).rule
            = VotingRulesOnMenu.majorityRule from hrule] at hacc
        exact hnoAccess govC1 hacc
      unfold adoptStep
      dsimp only
      rw [ite_eq_right hcond]
#print axioms GovernedEconomyFinite.govSuccessor_witness

/-- **NEGATIVE: compatibility is not automatic.** At the witness
menu the backward-induction successor adopts the challenger, so a
path holding governance constant at the status quo — however well
it clears — is not a governed equilibrium there; and Stage 1253's
median coalition, decisive at quota `1/2`, strictly prefers the
status-quo distribution `0` to every distribution in `[3/4, 1]`,
so a menu whose clearing requires such a distribution admits no
compatible path through that coalition's vote. Governed existence
is conditional, and the condition is exhibited as necessary in
form. -/
theorem governed_clearing_can_fail :
    govSuccessor (realisedGame govGame
        (fun _ => EndogenousDateConsistency.witnessState)) 0 1
        govC0 govR0 = (govC1, govR0) ∧
    govC1 ≠ govC0 ∧
    VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ)) (1 / 2)
        {0, 1} ∧
    ∀ p : ℝ, 3 / 4 ≤ p → p ≤ 1 →
      ∀ i ∈ ({0, 1} : Finset (Fin 3)),
        -|p - ![0, 0, 1] i| < -|(0 : ℝ) - ![0, 0, 1] i| := by
  have hsucc := (govSuccessor_witness govGame
    (fun _ => EndogenousDateConsistency.witnessState) 0 1 rfl rfl
    rfl rfl).1
  refine ⟨hsucc, ?_,
    GovernanceFeedbackAndAmendment.median_blocks_clearing⟩
  intro h
  have hv := congrArg
    ComputeConstitutionalAmendments.Constitution.version h
  norm_num [govC0, govC1] at hv

#print axioms GovernedEconomyFinite.governed_clearing_can_fail

open Classical in
omit [DecidableEq J] in
/-- **Acceptance tests for Milestone 3.** Quantified headline legs
of Stages 1264–1269 in landed form: menu equilibrium selection is
not unique at equal value (1264); backward induction exists and
is subgame-perfect at every in-menu start (1266); majority cycles
with no unbeaten constitution while a status-quo supermajority
stabilises (1267); and a closed access regime is excluded from
the safeguarded menu under an entry floor (1268/1269). The worked
example is `governed_witness`. -/
theorem acceptance_tests_milestone3 :
    (∀ (par : ComputeEquilibriumParams I κ J)
        (b : InvariantDomainAndTruncation.DomainBounds)
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
        (c : ComputeConstitutionalAmendments.Constitution)
        (r : ComputeParticipationAccessGovernance.AccessRegime I)
        (eq : ConstitutionMenu.FixedRuleEquilibrium (P := P) par b menu c r),
      (∃ eq' : ConstitutionMenu.FixedRuleEquilibrium (P := P) par b menu
            c r,
          eq'.sel ≠ eq.sel ∧
          ∀ (β : ℝ) (T : ℕ) (i : I),
            ConstitutionMenu.equilibriumValue menu β T c eq' i
              = ConstitutionMenu.equilibriumValue menu β T c eq
                  i) ∧
      (∀ (eq₁ eq₂ : ConstitutionMenu.FixedRuleEquilibrium (P := P) par b
              menu c r) (T : ℕ) (i : I), 0 < T →
          GovernanceFeedbackAndAmendment.amendmentPayoff menu
              eq₁.s.x c i
            ≠ GovernanceFeedbackAndAmendment.amendmentPayoff menu
                eq₂.s.x c i →
          ConstitutionMenu.equilibriumValue menu 1 T c eq₁ i
            ≠ ConstitutionMenu.equilibriumValue menu 1 T c eq₂
                i) ∧
      (VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ)) (1 / 2)
          {0, 1} ∧
        ∀ p : ℝ, 3 / 4 ≤ p → p ≤ 1 →
          ∀ i ∈ ({0, 1} : Finset (Fin 3)),
            -|p - ![0, 0, 1] i|
              < -|(0 : ℝ) - ![0, 0, 1] i|)) ∧
    (∀ (game : GovernanceGame I)
        (c0 : ComputeConstitutionalAmendments.Constitution)
        (r0 : ComputeParticipationAccessGovernance.AccessRegime I),
      c0 ∈ game.menu.constitutions →
      r0 ∈ game.menu.accessRegimes →
      SubgamePerfect game (govPath game c0 r0)) ∧
    (VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleA AmendmentCycles.cycleB ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleB AmendmentCycles.cycleC ∧
      VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        AmendmentCycles.cyclePay AmendmentCycles.cycleShares
        AmendmentCycles.cycleC AmendmentCycles.cycleA ∧
      ¬ ∃ c ∈ ({AmendmentCycles.cycleA, AmendmentCycles.cycleB,
            AmendmentCycles.cycleC} :
          Finset ComputeConstitutionalAmendments.Constitution),
        VotingRulesOnMenu.Unbeaten
          VotingRulesOnMenu.majorityRule AmendmentCycles.cyclePay
          AmendmentCycles.cycleShares
          {AmendmentCycles.cycleA, AmendmentCycles.cycleB,
            AmendmentCycles.cycleC} c) ∧
    (∀ (pay : ComputeConstitutionalAmendments.Constitution
          → I → ℝ) (x : I → ℝ), (∀ i, 0 ≤ x i) →
        ∀ (q : ℝ),
          (∀ i, ¬ VotingPower.Decisive x q
            (Finset.univ \ {i})) →
          ∀ (menu : Finset
              ComputeConstitutionalAmendments.Constitution),
            menu.Nonempty →
            ∃ c ∈ menu, VotingRulesOnMenu.Unbeaten
              (VotingRulesOnMenu.supermajorityRule q) pay x menu
              c) ∧
    (∀ (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
        (sg : ConstitutionalSafeguards.Safeguards I)
        (r : ComputeParticipationAccessGovernance.AccessRegime I)
        (S : Finset I) (i : I),
      EndogenousAccess.ClosedRegime r S → i ∈ sg.entryFloor →
      i ∉ S →
      r ∉ (ConstitutionalSafeguards.safeguardedMenu menu
        sg).accessRegimes) := by
  refine ⟨fun par b menu c r eq =>
      ConstitutionMenu.menu_value_not_unique par b menu c r eq,
    fun game c0 r0 hc0 hr0 =>
      (backward_induction_exists game c0 r0 hc0 hr0).2.1,
    AmendmentCycles.majority_cycle,
    fun pay x hx q hcond menu hmenu =>
      AmendmentCycles.supermajority_stable_choice pay x hx q
        hcond menu hmenu,
    fun menu sg r S i hclosed hi hiS =>
      ConstitutionalSafeguards.closure_not_sustainable_under_floor
        menu sg r S i hclosed hi hiS⟩

#print axioms GovernedEconomyFinite.acceptance_tests_milestone3

open Classical in
omit [Nonempty I] [DecidableEq I] in
/-- **NEGATIVE: boundaries of the governed economy.** The retained
opens, bundled in landed form: the agenda determines the adopted
constitution and its value (1266); majority cycles with no
unbeaten constitution (1267); the voting rule is not itself
chosen — majority and supermajority disagree on the same exhibit
(1265); safeguards are amendable by a decisive coalition (1269);
and a decisive median coalition refuses every distribution in the
clearing range (1253). Agenda power, rule choice, payoff
channels, identity behind weights, closure without safeguards,
safeguard fragility, value multiplicity, infinite-horizon and
stochastic governance, and metering truth remain supplied or
open; the milestone name is claimed only with this list attached. -/
theorem boundaries_milestone3 :
    ((govPath AmendmentBackwardInduction.witnessGameA
          AmendmentBackwardInduction.witnessC0
          AmendmentBackwardInduction.witnessR 1).1
        = AmendmentBackwardInduction.witnessC1 ∧
      (govPath AmendmentBackwardInduction.witnessGameAId
          AmendmentBackwardInduction.witnessC0
          AmendmentBackwardInduction.witnessR 1).1
        = AmendmentBackwardInduction.witnessC0 ∧
      AmendmentBackwardInduction.witnessC1
        ≠ AmendmentBackwardInduction.witnessC0) ∧
    (¬ ∃ c ∈ ({AmendmentCycles.cycleA, AmendmentCycles.cycleB,
            AmendmentCycles.cycleC} :
          Finset ComputeConstitutionalAmendments.Constitution),
        VotingRulesOnMenu.Unbeaten
          VotingRulesOnMenu.majorityRule AmendmentCycles.cyclePay
          AmendmentCycles.cycleShares
          {AmendmentCycles.cycleA, AmendmentCycles.cycleB,
            AmendmentCycles.cycleC} c) ∧
    (VotingRulesOnMenu.Beats VotingRulesOnMenu.majorityRule
        VotingRulesOnMenu.witnessPay
        VotingRulesOnMenu.witnessShares
        VotingRulesOnMenu.witnessChallenger
        VotingRulesOnMenu.witnessStatusQuo ∧
      ¬ VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.supermajorityRule (3 / 4))
          VotingRulesOnMenu.witnessPay
          VotingRulesOnMenu.witnessShares
          VotingRulesOnMenu.witnessChallenger
          VotingRulesOnMenu.witnessStatusQuo ∧
      ¬ VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.supermajorityRule (3 / 4))
          VotingRulesOnMenu.witnessPay
          VotingRulesOnMenu.witnessShares
          VotingRulesOnMenu.witnessStatusQuo
          VotingRulesOnMenu.witnessChallenger ∧
      VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.cappedRule (1 / 4) (1 / 2))
          VotingRulesOnMenu.witnessPay
          VotingRulesOnMenu.witnessShares
          VotingRulesOnMenu.witnessStatusQuo
          VotingRulesOnMenu.witnessChallenger ∧
      ¬ VotingRulesOnMenu.Beats
          (VotingRulesOnMenu.cappedRule (1 / 4) (1 / 2))
          VotingRulesOnMenu.witnessPay
          VotingRulesOnMenu.witnessShares
          VotingRulesOnMenu.witnessChallenger
          VotingRulesOnMenu.witnessStatusQuo) ∧
    (∀ (x : I → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (S : Finset I) (q' : ℝ),
      VotingPower.Decisive x c.amendQuota S →
      ComputeConstitutionalAmendments.Amends x c
          ⟨fun c' => { c' with amendQuota := q' }, 0, true⟩ S ∧
        (ComputeConstitutionalAmendments.applyAmendment c
          ⟨fun c' => { c' with amendQuota := q' }, 0,
            true⟩).amendQuota = q' ∧
        (ComputeConstitutionalAmendments.applyAmendment c
          ⟨fun c' => { c' with amendQuota := q' }, 0,
            true⟩).version = c.version + 1) ∧
    (VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ)) (1 / 2)
        {0, 1} ∧
      ∀ p : ℝ, 3 / 4 ≤ p → p ≤ 1 →
        ∀ i ∈ ({0, 1} : Finset (Fin 3)),
          -|p - ![0, 0, 1] i| < -|(0 : ℝ) - ![0, 0, 1] i|) := by
  refine ⟨⟨agenda_dependence.1, agenda_dependence.2.1,
      agenda_dependence.2.2.2.2.1⟩,
    AmendmentCycles.majority_cycle.2.2.2,
    VotingRulesOnMenu.rule_choice_not_chosen.1,
    ConstitutionalSafeguards.safeguards_amendable.1,
    GovernanceFeedbackAndAmendment.median_blocks_clearing⟩

#print axioms GovernedEconomyFinite.boundaries_milestone3

/-- **Non-vacuity witness.** The Stage 1256 stationary witness
economy — unit stocks, labour `1/4`, compute quantity `1`, output
`4`, full ownership — extended to the two-constitution witness
menu. The challenger is adopted at date `0` through the
distribution channel, clearing holds at both dates, shares are
realised, and every hypothesis of `governed_equilibrium_exists`
holds: validity, positive floors, and compatibility of the path
that steps from the status quo to the challenger state and rests
there. Governance actually moves, so the loop is tested; Stage
1244's vacuity, audited in Stage 1247, is not repeated. -/
theorem governed_witness :
    ∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (b : InvariantDomainAndTruncation.DomainBounds)
      (game : GovernanceGame (Fin 1))
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      GovernedCompatibility par b game s0 ∧
      ∃ ge : GovernedEquilibrium (P := Unit) par b game,
        ge.eq.state 0 = s0 ∧
        (ge.eq.state 0).constitution = govC0 ∧
        (ge.eq.state 1).constitution = govC1 ∧
        (ge.eq.state 1).constitution
          ≠ (ge.eq.state 0).constitution ∧
        SubgamePerfect (realisedGame game ge.eq.state)
          (govPath (realisedGame game ge.eq.state)
            (ge.eq.state 0).constitution
            (ge.eq.state 0).access) ∧
        (∀ t : ℕ, (realisedGame game ge.eq.state).shares t
          = (ge.eq.state t).x) := by
  have hpow : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = ((1 / 2 : ℝ)) ^ 2 by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hsimplex : VotedOwnership.Simplex witnessState.x :=
    ⟨fun _ => by norm_num [witnessState], by simp [witnessState]⟩
  have hV : ParamsValid stationaryParams :=
    ⟨⟨fun _ => by norm_num [stationaryParams],
      fun _ => by norm_num [stationaryParams],
      fun _ => by norm_num [stationaryParams],
      fun _ => by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by norm_num [stationaryParams],
      ⟨fun _ => by norm_num [stationaryParams],
        by simp [stationaryParams]⟩⟩,
    by norm_num [stationaryParams], by norm_num [stationaryParams],
    by norm_num [stationaryParams], by norm_num [stationaryParams],
    by norm_num [stationaryParams], by norm_num [stationaryParams],
    by unfold outflowRate; norm_num [stationaryParams],
    by unfold outflowRate; norm_num [stationaryParams],
    by norm_num [stationaryParams], by norm_num [stationaryParams],
    by norm_num [stationaryParams], by norm_num [stationaryParams],
    by norm_num [stationaryParams],
    fun _ => by norm_num [stationaryParams],
    fun _ => by norm_num [stationaryParams],
    fun _ => by norm_num [stationaryParams],
    fun _ => by norm_num [stationaryParams],
    by norm_num [stationaryParams], by norm_num [stationaryParams]⟩
  have hucostVal : JointComputeFactorChoice.unitCost
      stationaryParams.q stationaryParams.a = 1 := by
    unfold JointComputeFactorChoice.unitCost
    simp [stationaryParams]
  have hlabour : InvariantDomainAndTruncation.labourOf
      stationaryParams witnessState = 1 / 4 := by
    unfold InvariantDomainAndTruncation.labourOf
    simp [stationaryParams, witnessState]
  have hCqty : computeQty stationaryParams witnessState (1 / 4)
      = 1 := by
    unfold computeQty FirmOptimalComputeDemand.Cstar
      FirmOptimalComputeDemand.base
    rw [hucostVal]
    show ((1 / 4 : ℝ) * (8 * (1 : ℝ) ^ (1 / 4 : ℝ)
        * (1 / 4 : ℝ) ^ (1 - 1 / 4 - 1 / 4)) / 1)
      ^ (1 / (1 - 1 / 4 : ℝ)) = 1
    rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num, hpow]
    norm_num
  have hY : outputAt stationaryParams witnessState
      stationarySelection = 4 := by
    unfold outputAt ComputeAugmentedProduction.Y
    rw [show stationarySelection.L = 1 / 4 from rfl, hCqty]
    show 8 * (1 : ℝ) ^ (1 / 4 : ℝ)
        * (1 / 4 : ℝ) ^ (1 - 1 / 4 - 1 / 4) * (1 : ℝ) ^ (1 / 4 : ℝ)
      = 4
    rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num, hpow]
    norm_num
  have hRgVal : goodsReturn stationaryParams witnessState (1 / 4)
      = 3 / 2 := by
    unfold goodsReturn
      PartialDepreciationHouseholdSaving.grossReturn
      ComputeAugmentedProduction.rentC
    rw [hCqty]
    show 1 - 1 / 2 + (1 / 4 * 8 * (1 : ℝ) ^ (1 / 4 - 1 : ℝ)
        * (1 / 4 : ℝ) ^ (1 - 1 / 4 - 1 / 4)
        * (1 : ℝ) ^ (1 / 4 : ℝ)) = 3 / 2
    rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num, hpow]
    norm_num
  have hRcVal : computeReturnOf stationaryParams = 3 / 2 := by
    unfold computeReturnOf
      HouseholdPortfolioComputeEquilibrium.computeReturn outflowRate
    rw [hucostVal]
    norm_num [stationaryParams]
  have hfix : stationarySelection.L
      = EndogenousLabourAndHours.labourMap stationaryParams
        witnessState.toDynamicState
        (computeQty stationaryParams witnessState
          stationarySelection.L)
        stationarySelection.L := by
    have hhours := EndogenousLabourAndHours.hoursOf_eq
      stationaryParams witnessState.toDynamicState
      (computeQty stationaryParams witnessState (1 / 4)) (1 / 4) hV
      (fun _ => by norm_num [stationaryParams])
      (by norm_num [witnessState]) (by rw [hCqty]; norm_num)
      (by norm_num) 0
    show (1 / 4 : ℝ) = EndogenousLabourAndHours.labourMap
      stationaryParams witnessState.toDynamicState
      (computeQty stationaryParams witnessState (1 / 4)) (1 / 4)
    unfold EndogenousLabourAndHours.labourMap
    simp only [Fin.sum_univ_one]
    rw [hhours]
    norm_num [stationaryParams, witnessState]
  have hid := EndogenousIncomeExpenditureSaving.savings_nonneg_identity stationaryParams
    witnessState.toDynamicState (1 / 4)
    (computeQty stationaryParams witnessState (1 / 4))
    (goodsReturn stationaryParams witnessState (1 / 4)) hV
    (fun _ => by norm_num [stationaryParams]) hsimplex
    (by norm_num [witnessState]) (by rw [hCqty]; norm_num)
    (by norm_num) hfix (by rw [hRgVal]; norm_num) (1 / 2)
  have hsavings : EndogenousIncomeExpenditureSaving.savingsAgg
      stationaryParams witnessState.toDynamicState (1 / 4)
      (computeQty stationaryParams witnessState (1 / 4)) (1 / 2)
      (goodsReturn stationaryParams witnessState (1 / 4)) = 0 := by
    unfold EndogenousIncomeExpenditureSaving.savingsAgg
    simp only [Fin.sum_univ_one]
    rw [(hid.1 0 (by norm_num)).2]
    unfold EndogenousIncomeExpenditureSaving.marginalSavingRate
    rw [hRgVal]
    norm_num [stationaryParams]
  have hexp : expenditureAt stationaryParams witnessState
      stationarySelection = 7 / 2 := by
    have hfs := ComputeAugmentedProduction.factor_shares
      stationaryParams.A stationaryParams.α stationaryParams.γ
      witnessState.K (1 / 4)
      (computeQty stationaryParams witnessState (1 / 4))
      (by norm_num [witnessState]) (by norm_num)
      (by rw [hCqty]; norm_num)
    have hY' : ComputeAugmentedProduction.Y stationaryParams.A
        stationaryParams.α stationaryParams.γ witnessState.K (1 / 4)
        (computeQty stationaryParams witnessState (1 / 4)) = 4 := hY
    rw [hY'] at hfs
    have hα : stationaryParams.α = 1 / 4 := by
      norm_num [stationaryParams]
    have hγ : stationaryParams.γ = 1 / 4 := by
      norm_num [stationaryParams]
    show EndogenousIncomeExpenditureSaving.expenditureOf
      stationaryParams witnessState.toDynamicState (1 / 4)
      (computeQty stationaryParams witnessState (1 / 4)) (1 / 2)
      (goodsReturn stationaryParams witnessState (1 / 4)) = 7 / 2
    have h := hid.2.2.1
    rw [hsavings] at h
    linarith [h, hfs.1, hfs.2.1, hα, hγ]
  have hs : witnessState
      ∈ InvariantDomainAndTruncation.InvariantStates
        stationaryParams govMenu2 witnessBounds := by
    refine ⟨by norm_num [witnessBounds, witnessState],
      by norm_num [witnessBounds, witnessState],
      by norm_num [witnessBounds, witnessState],
      by norm_num [witnessBounds, witnessState], ?_, hsimplex,
      by norm_num [witnessBounds, witnessState],
      by norm_num [witnessBounds, witnessState],
      by norm_num [witnessState], by norm_num [witnessState],
      by show govC0 ∈ govMenu2.constitutions; simp [govMenu2],
      by simp [govMenu2, govR0, witnessState],
      ⟨by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState],
        by norm_num [witnessState], by norm_num [witnessState]⟩,
      ?_, fun _ => by norm_num [stationaryParams]⟩
    · unfold InvariantDomainAndTruncation.Adequate
      rw [hlabour]
      show computeQty stationaryParams witnessState (1 / 4)
        ≤ witnessState.Kc
      rw [hCqty]
      norm_num [witnessState]
    · funext t
      simp [witnessState, RecognisedReceipts.receipts,
        RecognisedReceipts.settledDone,
        RecognisedReceipts.settledOutage, EscPrimitives.triggered,
        RightsObligations.total]
  have hfunds : FundingPortfolioAndGoodsClosure.fundsOf
      (savingsAt stationaryParams witnessState stationarySelection)
      stationarySelection.retained = 1 := by
    unfold FundingPortfolioAndGoodsClosure.fundsOf savingsAt
    rw [show stationarySelection.L = 1 / 4 from rfl,
      show stationarySelection.D = 1 / 2 from rfl, hsavings]
    norm_num [stationarySelection]
  have hr : DerivedRegime stationaryParams witnessBounds
      witnessState stationarySelection := by
    refine ⟨fun _ => by norm_num [stationaryParams],
      by simp [stationaryParams], by norm_num [stationaryParams],
      by norm_num [stationaryParams], by rw [hucostVal]; norm_num,
      by norm_num [stationarySelection], by
        show (1 / 4 : ℝ)
          = ∑ i, stationaryParams.μ i * witnessState.ℓ i
        simp [stationaryParams, witnessState],
      hfix, by norm_num [stationarySelection], ?_, ?_, ?_,
      by norm_num [stationaryParams, witnessBounds,
        stationarySelection],
      by norm_num [stationarySelection], ?_,
      by norm_num [stationarySelection], Or.inl rfl, ?_, ?_⟩
    · rw [hexp, hY]
      norm_num [stationaryParams]
    · show stationarySelection.alloc
        = FundingPortfolioAndGoodsClosure.allocRequired
          stationaryParams.θ
          (outputAt stationaryParams witnessState
            stationarySelection)
          (expenditureAt stationaryParams witnessState
            stationarySelection)
          (GoodsComputeResourceConstraint.resourceCostOf
            stationaryParams.q stationaryParams.a
            (computeQty stationaryParams witnessState
              stationarySelection.L))
      rw [hY, hexp, show stationarySelection.L = 1 / 4 from rfl,
        hCqty]
      unfold FundingPortfolioAndGoodsClosure.allocRequired
        GoodsComputeResourceConstraint.resourceCostOf
      rw [hucostVal]
      norm_num [stationaryParams, stationarySelection]
    · show stationarySelection.alloc
        ∈ HouseholdBestResponseCorrespondence.portfolioBR
          (goodsReturn stationaryParams witnessState
            stationarySelection.L)
          (computeReturnOf stationaryParams)
          (FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt stationaryParams witnessState
              stationarySelection)
            stationarySelection.retained)
      rw [show stationarySelection.L = 1 / 4 from rfl, hRgVal,
        hRcVal, hfunds,
        (HouseholdBestResponseCorrespondence.portfolioBR_interval
          (Rg := (3 / 2 : ℝ)) (Rc := (3 / 2 : ℝ)) (F := (1 : ℝ))
          (by norm_num)).2.2.1 rfl]
      exact ⟨by norm_num [stationarySelection],
        by norm_num [stationarySelection]⟩
    · show FundingPortfolioAndGoodsClosure.invCOf
          stationaryParams.ph
          (FundingPortfolioAndGoodsClosure.fundsOf
            (savingsAt stationaryParams witnessState
              stationarySelection)
            stationarySelection.retained) stationarySelection.alloc
        ≤ outflowRate stationaryParams * witnessBounds.Kcmax
      rw [hfunds]
      unfold FundingPortfolioAndGoodsClosure.invCOf outflowRate
      norm_num [stationaryParams, witnessBounds, stationarySelection]
    · show (∑ j, stationarySelection.x j)
        = computeQty stationaryParams witnessState
          stationarySelection.L
      rw [show stationarySelection.L = 1 / 4 from rfl, hCqty]
      simp [stationarySelection]
    · show stationarySelection.x
        ∈ OperatorBestResponseCorrespondence.supplyBR
          stationaryParams.q (fun _ => stationaryParams.a)
          (OperatorSupplyAttainability.capOf
            witnessState.toDynamicState)
          (JointComputeFactorChoice.unitCost stationaryParams.q
            stationaryParams.a)
      rw [hucostVal,
        OperatorBestResponseCorrespondence.supplyBR_characterisation]
      refine ⟨fun j => ⟨by norm_num [stationarySelection], ?_⟩,
        fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
      · unfold OperatorSupplyAttainability.capOf
        norm_num [witnessState, stationarySelection]
      · exfalso
        unfold HeterogeneousComputeOperators.unitCostOp at hlt
        rw [show JointComputeFactorChoice.unitCost stationaryParams.q
          ((fun _ => stationaryParams.a) j) = 1 from hucostVal] at hlt
        exact lt_irrefl 1 hlt
      · exfalso
        unfold HeterogeneousComputeOperators.unitCostOp at hgt
        rw [show JointComputeFactorChoice.unitCost stationaryParams.q
          ((fun _ => stationaryParams.a) j) = 1 from hucostVal] at hgt
        exact lt_irrefl 1 hgt
  have hstep : Step' stationaryParams stationarySelection
      witnessState witnessState := by
    refine ⟨⟨by simp [stationaryParams, witnessState,
        stationarySelection],
      by norm_num [stationaryParams, witnessState,
        stationarySelection],
      ?_, ?_, Or.inl rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩,
      0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        fun _ => 1, [], witnessState.stocks.dispute⟩, ?_⟩
    · show witnessState.Kc
        = (1 - outflowRate stationaryParams) * witnessState.Kc
          + FundingPortfolioAndGoodsClosure.invCOf
            stationaryParams.ph
            (FundingPortfolioAndGoodsClosure.fundsOf
              (savingsAt stationaryParams witnessState
                stationarySelection)
              stationarySelection.retained)
            stationarySelection.alloc
      rw [hfunds]
      unfold FundingPortfolioAndGoodsClosure.invCOf outflowRate
      norm_num [stationaryParams, witnessState, stationarySelection]
    · show witnessState.x
        = ConstrainedShares.stepK stationarySelection.γi
          stationarySelection.lamUsed stationaryParams.κ
          witnessState.x
      funext i
      simp [ConstrainedShares.stepK, ConstrainedShares.saveStep,
        VotedOwnership.issue, stationaryParams, witnessState,
        stationarySelection]
    · simp [ESCBookBudgetDynamics.stepStocks,
        ESCBookBudgetDynamics.netOf,
        ESCBookBudgetDynamics.budgetLinesOf, witnessState]
  -- Challenger state and compatible path, as in the design:
  -- adoption at date 0, rest thereafter.
  set s1 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
      (Fin 1) :=
    ⟨⟨witnessState.K, witnessState.Kc, witnessState.x,
      witnessState.ℓ, witnessState.budget, govC1,
      witnessState.access, witnessState.book⟩,
      witnessState.stocks⟩ with hs1
  have hdom1 : s1 ∈ InvariantDomainAndTruncation.InvariantStates
      stationaryParams govMenu2 witnessBounds := by
    obtain ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, -, hcash, hres,
      hresle, hesc, -, hrmem, -, hreceipts, hκpos⟩ := hs
    refine ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex, hcash,
      hres, hresle, hesc, by show govC1 ∈ govMenu2.constitutions; simp [govMenu2],
      hrmem, ?_,
      hreceipts, hκpos⟩
    show ComputeFeasibleStateInvariant.GovRanges govC1
      witnessState.access
    refine ⟨by norm_num [govC1], by norm_num [govC1],
      by norm_num [govC1], by norm_num [govC1],
      by norm_num [govC1], by norm_num [govC1],
      by norm_num [govC1], by norm_num [govC1],
      by norm_num [witnessState, govR0],
      by norm_num [witnessState, govR0]⟩
  have hr1 : DerivedRegime stationaryParams witnessBounds s1
      stationarySelection :=
    ⟨hr.hμ, hr.hμsum, hr.hθ0, hr.hθ1, hr.hucost, hr.hLpos,
      hr.hLeq, hr.hfix, hr.hD, hr.hspend, hr.hallocReq,
      hr.hallocBR, hr.hallocLe, hr.hret, hr.hinvCLe, hr.hγi,
      hr.hlam, hr.hxsum, hr.hxBR⟩
  obtain ⟨hstepWith, ψ, q, hstocks⟩ := hstep
  obtain ⟨hlab, hKstep, hKcstep, hxstep, hlam, hbudget, hbook,
    -, haccess⟩ := hstepWith
  have hdec : VotingPower.Decisive witnessState.x (1 / 2) {0} := by
    show VotingPower.Decisive (fun _ : Fin 1 => (1 : ℝ)) (1 / 2)
      {0}
    unfold VotingPower.Decisive VotingPower.weight
    simp
    norm_num
  have hconstStep : s1.constitution = witnessState.constitution ∨
      ∃ (a : ComputeConstitutionalAmendments.Amendment)
        (S : Finset (Fin 1)),
        ComputeConstitutionalAmendments.Amends witnessState.x
          witnessState.constitution a S ∧
        s1.constitution
          = ComputeConstitutionalAmendments.applyAmendment
              witnessState.constitution a := by
    refine Or.inr ⟨⟨fun _ => govC1, 0, false⟩, {0}, ?_, rfl⟩
    show VotingPower.Decisive witnessState.x
      (if false then witnessState.constitution.amendQuota
        else witnessState.constitution.quota) {0}
    simpa [witnessState, govC0] using hdec
  have hstep01 : Step' stationaryParams stationarySelection
      witnessState s1 :=
    ⟨⟨hlab, hKstep, hKcstep, hxstep, hlam, hbudget, hbook,
      hconstStep, haccess⟩, ψ, q, hstocks⟩
  have hstep11 : Step' stationaryParams stationarySelection s1
      s1 :=
    ⟨⟨hlab, hKstep, hKcstep, hxstep, hlam, hbudget, hbook,
      Or.inl rfl, Or.inl rfl⟩, ψ, q, hstocks⟩
  set path : ℕ → ESCBookBudgetDynamics.EndogenousState (Fin 1)
      Unit (Fin 1) :=
    fun t => if t = 0 then witnessState else s1 with hpathdef
  have hpath0 : path 0 = witnessState := ite_eq_left rfl
  have hpath1 : ∀ t : ℕ, t ≠ 0 → path t = s1 :=
    fun t ht => ite_eq_right ht
  have hx1 : witnessState.x = fun _ => 1 := rfl
  have hsucc0 := (govSuccessor_witness govGame path 0 1 rfl rfl
    rfl (by rw [hpath0]; exact hx1)).1
  have hsucc1 := (govSuccessor_witness govGame path 1 0 rfl rfl
    rfl (by rw [hpath1 1 (by norm_num)]; exact hx1)).2
  have hcomp : GovernedCompatibility stationaryParams
      witnessBounds govGame witnessState := by
    refine ⟨path, fun _ => stationarySelection, hpath0,
      fun t => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨by rw [hpath0]; exact hs,
        by rw [hpath0]; exact hr,
        by rw [hpath0, hpath1 1 (by norm_num)]; exact hstep01,
        fun _ => ?_⟩
      show (path 1).constitution
            = (govSuccessor (realisedGame govGame path) 0 1 govC0
                govR0).1 ∧
          (path 1).access
            = (govSuccessor (realisedGame govGame path) 0 1 govC0
                govR0).2
      rw [hpath1 1 (by norm_num), hsucc0]
      exact ⟨rfl, rfl⟩
    · refine ⟨by rw [hpath1 t ht0]; exact hdom1,
        by rw [hpath1 t ht0]; exact hr1,
        by rw [hpath1 t ht0, hpath1 (t + 1) (by omega)]; exact hstep11,
        fun ht => ?_⟩
      have ht1 : t = 1 := by
        have hlt : t < 2 := ht
        omega
      subst ht1
      show (path 2).constitution
            = (govSuccessor (realisedGame govGame path) 1 0 govC1
                govR0).1 ∧
          (path 2).access
            = (govSuccessor (realisedGame govGame path) 1 0 govC1
                govR0).2
      rw [hpath1 2 (by norm_num), hsucc1]
      exact ⟨rfl, rfl⟩
  obtain ⟨ge, hge0, hspe, -⟩ :=
    governed_equilibrium_exists stationaryParams hV witnessBounds
      govGame witnessState (by norm_num [witnessBounds])
      (by norm_num [witnessBounds]) hcomp
  have hgov1 : (ge.eq.state 1).constitution = govC1 := by
    have h := (ge.governance 1 (by norm_num [govGame])).1
    rw [hge0] at h
    have hpathgov : (govPath (realisedGame govGame ge.eq.state)
          witnessState.constitution witnessState.access 1).1
        = govC1 := by
      have hsucc := (govSuccessor_witness govGame ge.eq.state 0 1
        rfl rfl rfl (by rw [hge0]; exact hx1)).1
      show (govSuccessor (realisedGame govGame ge.eq.state)
          0 1 govC0 govR0).1 = govC1
      rw [hsucc]
    rw [hpathgov] at h
    exact h
  refine ⟨stationaryParams, hV, witnessBounds, govGame,
    witnessState, by norm_num [witnessBounds],
    by norm_num [witnessBounds], hcomp, ge, hge0,
    congrArg (fun s => s.constitution) hge0, hgov1,
    ?_, hspe, fun t => rfl⟩
  rw [hgov1, hge0]
  intro h
  have hv := congrArg
    ComputeConstitutionalAmendments.Constitution.version h
  norm_num [govC0, govC1, witnessState] at hv

#print axioms GovernedEconomyFinite.governed_witness

end GovernedEconomyFinite
