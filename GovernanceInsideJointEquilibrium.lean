/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import GovernanceProductionFeedback
import MarkovPerfectGovernanceExistence

/-!
# Governance inside joint equilibrium (Stage 1657)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1657: `GovernanceInsideJointEquilibrium`. Separate draft; not
integrated into the formal library and not published. Classified
COMPOSE by the overlap audit: governed equilibrium exists (Stage
1270), Markov-perfect governance existence exists (Stage 1337), and
governance-production feedback closure exists (Stage 1339); the new
join is governance and enforcement evaluated at the same equilibrium
tuple as the derived spending, price and viability legs, not at a
separate governance tuple. Drafts 1501/1581 are names only and are
not composed. No state, menu, game or equilibrium type is redefined.

**Headline.** `governance_inside_joint_equilibrium` composes, inside
its proof, `GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure`
(Stage 1339, itself Stage 1270
`GovernedEconomyFinite.governed_equilibrium_exists` with the supplied
compatibility hypothesis replaced by local feedback closure) and
`GovernedEconomyFinite.governed_identification` (Stage 1270) applied
to the very equilibrium so obtained, at one date `t` before the
horizon. One tuple therefore carries: the governance path equal to
the backward-induction `govPath` of the realised game (shares realised
by definition), subgame perfection of that path, the governance
value-sum identity at realised shares, the derived spending equation
at positive output, price at the unit-cost pin, and the viability
floors. `stationary_governance_at_equilibrium` composes Stage 1337
`admissible_equilibrium_exists` with `equilibrium_value_bound` and
`adoption_dichotomy` at the same stationary equilibrium: invariant
law, value bound and the adoption dichotomy are one statement. No
identification between the finite-horizon governed tuple and the
stationary adoption data is supplied in the base, and none is claimed.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, validity `V`, domain bounds `b`, initial state `s0`, date `t < game.horizon` | Supplied |
| Governance game `game`: menu, agenda, voting rule, payoff channels, discount, horizon | Supplied (Stage 1266 `GovernanceGame` fields) |
| Good set `Good`, its inclusion in the invariant domain, `s0 ∈ Good`, `s0.x = game.shares 0` | Supplied hypotheses |
| `FeedbackClosure par b game Good`: one derived step from any good state at prescribed shares lands at the governance successor | Supplied hypothesis (Stage 1339); deriving it from the menu alone is false in general |
| Stationary governance data `d` (weights, quotas, proposal, payoff, discount) and admissibility `h` | Supplied (Stage 1337 `GovernanceData`/`AdmissibleData`) |
| Governed equilibrium `ge` from `s0`, governance path `= govPath` of the realised game, subgame perfection, value-sum identity at realised shares | Derived (Stage 1339 headline leg in the proof) |
| Spending equation, positive output, price at unit cost, capital/cash/reserve/escrow floors at date `t`, at the same `ge` | Derived (Stage 1270 `governed_identification` at `ge`) |
| Stationary equilibrium, invariant law, value bound, adoption dichotomy at that equilibrium | Derived (Stage 1337 theorems in the proof) |
| Derivation of `s`, `kappa_i`, `m_i` in the Stage 1024 economy; price formation beyond the unit-cost pin; feedback closure from menu alone; identification of the finite and stationary governance tuples; the Stage 1656 capstone tuple | Not claimed; Stages 1630, 1636, 1643, 1656 |

**NEGATIVE.** `version_mismatch_no_governed_step_NEGATIVE` is Stage
1339 `negative_version_mismatch_blocks` read as non-existence: a
constitution whose version is neither the current version nor one
above it is unreachable by any derived step, however decisive the
coalition. Enforcement inside the fixed point cannot realise an
agenda target at the wrong version.

**Non-vacuity.** `witness_concrete` reuses Stage 1339
`governed_feedback_witness`: at the Stage 1270 witness economy the
compatibility and floor hypotheses hold, the governed equilibrium
adopts the challenger constitution at date one, its governance path
is subgame-perfect at realised shares, and the median coalition
refuses clearing distributions in `[3/4, 1]`. The headline hypotheses
are inhabited with adoption actually happening, not only in the
degenerate singleton-menu case.

**Status: PARTIAL (COMPOSE).** The same-tuple governance join and the
stationary governance statement are proved as stated from the named
Stage 1270/1337/1339 theorems. This is governance inside the
compute-regime governed equilibrium under supplied feedback closure;
it does not derive the Stage 1024 supplied objects `s`, `kappa_i`,
`m_i`, does not prove closure from the menu, and does not identify
the finite-horizon and stationary governance objects.
-/

namespace GovernanceInsideJointEquilibrium

/-- **Headline (COMPOSE).** Under local feedback closure, one governed
equilibrium tuple carries governance and enforcement together with
the derived economic legs at date `t`: governance path equal to the
backward-induction path of the realised game, subgame perfection,
value-sum identity at realised shares, spending equation at positive
output, price at unit cost, and viability floors. -/
theorem governance_inside_joint_equilibrium {I κ J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid (I := I) (κ := κ)
      (J := J) par)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (game : AmendmentBackwardInduction.GovernanceGame I)
    (Good : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hGood : Good ⊆ InvariantDomainAndTruncation.InvariantStates
      (I := I) (κ := κ) (J := J) (P := P) par game.menu b)
    (hs0 : s0 ∈ Good) (hx0 : s0.x = game.shares 0)
    (hclose : GovernanceProductionFeedback.FeedbackClosure (I := I)
      (κ := κ) (J := J) (P := P) par b game Good)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) (hcashMin0 : 0 ≤ b.cashMin)
    (t : ℕ) (ht : t < game.horizon) :
    ∃ ge : GovernedEconomyFinite.GovernedEquilibrium (I := I) (κ := κ)
        (J := J) (P := P) par b game, ge.eq.state 0 = s0 ∧
      (ge.eq.state t).constitution
        = (AmendmentBackwardInduction.govPath (I := I)
            (GovernedEconomyFinite.realisedGame (I := I) (P := P)
              (J := J) game ge.eq.state)
            (ge.eq.state 0).constitution (ge.eq.state 0).access t).1 ∧
      (ge.eq.state t).access
        = (AmendmentBackwardInduction.govPath (I := I)
            (GovernedEconomyFinite.realisedGame (I := I) (P := P)
              (J := J) game ge.eq.state)
            (ge.eq.state 0).constitution (ge.eq.state 0).access t).2 ∧
      AmendmentBackwardInduction.SubgamePerfect (I := I)
        (GovernedEconomyFinite.realisedGame (I := I) (P := P) (J := J)
          game ge.eq.state)
        (AmendmentBackwardInduction.govPath (I := I)
          (GovernedEconomyFinite.realisedGame (I := I) (P := P)
            (J := J) game ge.eq.state)
          (ge.eq.state 0).constitution (ge.eq.state 0).access) ∧
      (∀ i : I, AmendmentBackwardInduction.govValue (I := I)
          (GovernedEconomyFinite.realisedGame (I := I) (P := P)
            (J := J) game ge.eq.state)
          game.horizon 0 (ge.eq.state 0).constitution
          (ge.eq.state 0).access i
        = ∑ s ∈ Finset.range game.horizon, game.discount ^ s
            * GovernanceFeedbackAndAmendment.amendmentPayoff (I := I)
                game.menu (ge.eq.state s).x
                (AmendmentBackwardInduction.govPath (I := I)
                  (GovernedEconomyFinite.realisedGame (I := I) (P := P)
                    (J := J) game ge.eq.state)
                  (ge.eq.state 0).constitution
                  (ge.eq.state 0).access (s + 1)).1 i) ∧
      par.θ * EndogenousDateConsistency.expenditureAt (I := I)
          (κ := κ) (J := J) (P := P) par (ge.eq.state t) (ge.eq.sel t)
        = par.γ * EndogenousDateConsistency.outputAt (I := I) (κ := κ)
            (J := J) (P := P) par (ge.eq.state t) (ge.eq.sel t) ∧
      0 < EndogenousDateConsistency.outputAt (I := I) (κ := κ)
          (J := J) (P := P) par (ge.eq.state t) (ge.eq.sel t) ∧
      ge.eq.price t = JointComputeFactorChoice.unitCost par.q par.a ∧
      b.Kcmin ≤ (ge.eq.state t).Kc ∧
      b.cashMin ≤ (ge.eq.state t).stocks.cash ∧
      b.reserveMin ≤ (ge.eq.state t).stocks.reserve ∧
      (ge.eq.state t).stocks.reserve ≤ (ge.eq.state t).stocks.cash ∧
      0 ≤ (ge.eq.state t).stocks.escrow := by
  obtain ⟨ge, hge0, hsub, hvalue⟩ :=
    GovernanceProductionFeedback.governed_equilibrium_of_feedback_closure
      par V b game Good s0 hGood hs0 hx0 hclose hbK hbKc
  have hid := GovernedEconomyFinite.governed_identification
    (I := I) (κ := κ) (J := J) (P := P) par V b game ge hbK hbKc
    hcashMin0 t ht
  obtain ⟨hconst, haccess⟩ := ge.governance t ht.le
  exact ⟨ge, hge0, hconst, haccess, hsub, hvalue, hid.2.1, hid.2.2.1,
    hid.2.2.2.1, hid.2.2.2.2.1, hid.2.2.2.2.2.1,
    hid.2.2.2.2.2.2.1, hid.2.2.2.2.2.2.2.1,
    hid.2.2.2.2.2.2.2.2.1⟩

/-- **Stationary governance leg (COMPOSE).** Admissible supplied
governance data carries a stationary equilibrium with an invariant
law, the derived value bound, and the adoption dichotomy, all at the
same equilibrium. No identification with the finite-horizon governed
tuple of the headline is claimed. -/
theorem stationary_governance_at_equilibrium {G I : Type*}
    [Fintype G] [DecidableEq G] [Nonempty G] [Fintype I] [DecidableEq I]
    [Nonempty I]
    (d : MarkovPerfectGovernanceExistence.GovernanceData G I)
    (h : MarkovPerfectGovernanceExistence.AdmissibleData d) :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        d.weights d.quotas d.proposal d.payoff d.discount,
      ∃ μ : G → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (MarkovGovernance.kernelOf d.proposal eq.p) μ ∧
        (∀ c i, |eq.V c i| ≤ h.payoffBound / (1 - d.discount)) ∧
        ∀ c, (MarkovGovernance.BeatsG d.weights d.quotas eq.V
            (d.proposal c) c → eq.p c = 1) ∧
          (MarkovGovernance.StatusQuoBeats d.weights d.quotas
            d.proposal eq.V c → eq.p c = 0) ∧
          (0 < eq.p c → eq.p c < 1 →
            ¬ MarkovGovernance.BeatsG d.weights d.quotas eq.V
                (d.proposal c) c ∧
            ¬ MarkovGovernance.StatusQuoBeats d.weights d.quotas
                d.proposal eq.V c) := by
  obtain ⟨eq, μ, hlaw, hstat⟩ :=
    MarkovPerfectGovernanceExistence.admissible_equilibrium_exists d h
  exact ⟨eq, μ, hlaw, hstat,
    MarkovPerfectGovernanceExistence.equilibrium_value_bound d h eq,
    MarkovPerfectGovernanceExistence.adoption_dichotomy d eq⟩

/-- **NEGATIVE.** A constitution at the wrong version is unreachable:
no derived step lands at a constitution whose version is neither the
current version nor one above it (Stage 1339
`negative_version_mismatch_blocks`). -/
theorem version_mismatch_no_governed_step_NEGATIVE {I κ J P : Type*}
    [Fintype I] [Fintype κ]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
    (s : ESCBookBudgetDynamics.EndogenousState I P J)
    (c' : ComputeConstitutionalAmendments.Constitution)
    (hver : c'.version ≠ s.constitution.version)
    (hver1 : c'.version ≠ s.constitution.version + 1) :
    ¬ ∃ (sel : EndogenousDateConsistency.DerivedSelection J)
        (s' : ESCBookBudgetDynamics.EndogenousState I P J),
      EndogenousFiniteHorizonExistence.Step' (I := I) (κ := κ)
          (J := J) (P := P) par sel s s' ∧ s'.constitution = c' := by
  rintro ⟨sel, s', hstep, hconst⟩
  exact GovernanceProductionFeedback.negative_version_mismatch_blocks
    par sel s s' c' hstep hconst hver hver1

/-- **Non-vacuity witness.** Stage 1339 `governed_feedback_witness`:
the governed equilibrium at the witness economy adopts the
challenger, with subgame-perfect governance at realised shares. -/
theorem witness_concrete : ∃ (par :
      DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (_V : DynamicComputeEquilibriumState.ParamsValid (I := Fin 1)
        (κ := Fin 1) (J := Fin 1) par)
      (b : InvariantDomainAndTruncation.DomainBounds)
      (game : AmendmentBackwardInduction.GovernanceGame (Fin 1))
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)), 0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
      GovernedEconomyFinite.GovernedCompatibility (I := Fin 1)
          (κ := Fin 1) (J := Fin 1) (P := Unit) par b game s0 ∧
      (∃ ge : GovernedEconomyFinite.GovernedEquilibrium
            (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Unit)
            par b game, ge.eq.state 0 = s0 ∧
        (ge.eq.state 0).constitution
          = GovernedEconomyFinite.govC0 ∧
        (ge.eq.state 1).constitution
          = GovernedEconomyFinite.govC1 ∧
        (ge.eq.state 1).constitution ≠ (ge.eq.state 0).constitution ∧
        AmendmentBackwardInduction.SubgamePerfect (I := Fin 1)
          (GovernedEconomyFinite.realisedGame (I := Fin 1) (P := Unit)
            (J := Fin 1) game ge.eq.state)
          (AmendmentBackwardInduction.govPath (I := Fin 1)
            (GovernedEconomyFinite.realisedGame (I := Fin 1)
              (P := Unit) (J := Fin 1) game ge.eq.state)
            (ge.eq.state 0).constitution (ge.eq.state 0).access) ∧
        (∀ t : ℕ,
          (GovernedEconomyFinite.realisedGame (I := Fin 1)
              (P := Unit) (J := Fin 1) game ge.eq.state).shares t
            = (ge.eq.state t).x)) ∧
      VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ)) (1 / 2) {0, 1} ∧
      ∀ p : ℝ, 3 / 4 ≤ p → p ≤ 1 →
        ∀ i ∈ ({0, 1} : Finset (Fin 3)),
          -|p - ![0, 0, 1] i| < -|(0 : ℝ) - ![0, 0, 1] i| :=
  GovernanceProductionFeedback.governed_feedback_witness

end GovernanceInsideJointEquilibrium

#print axioms GovernanceInsideJointEquilibrium.governance_inside_joint_equilibrium
#print axioms GovernanceInsideJointEquilibrium.stationary_governance_at_equilibrium
#print axioms GovernanceInsideJointEquilibrium.version_mismatch_no_governed_step_NEGATIVE
#print axioms GovernanceInsideJointEquilibrium.witness_concrete
