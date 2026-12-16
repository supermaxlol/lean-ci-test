/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipCapstone
import GovernedEconomyFinite
import InfiniteCapstone
import StochasticCapstone
import CRRAMultiplicity
import IssuanceFloorFixedPoint
import FloorDesignCosts
import MarkovGovernance
import InfiniteAmendmentCycles
import Entrenchment

/-!
# Final capstone: floors and infinite governance (Stage 1290)

Milestone 7 assembly, and the closing assembly of the roadmap.
Milestone 1 is a release checklist, not a theorem, and enters
this header only. The theorem milestones assembled here are:
Milestone 2, who owns what (Stages 1257–1263, capstone Stage
1263); Milestones 3 and 4, finite governance inside the loop
and the governed ownership economy in the restricted model
(Stages 1264–1270, capstone Stage 1270, on the Wave A derived
context of Stages 1247–1256); Milestone 5, infinite horizon
(Stages 1271–1276, capstone Stage 1276); Milestone 6, general
CRRA under shocks (Stages 1277–1284, capstone Stage 1284);
and Milestone 7, interior shares and infinite governance
(Stages 1285–1289). Assembly only: no leg is proved here that
an earlier stage did not prove, and legs cite milestone
capstones or Milestone 7 headlines, not constituent stages,
except where a boundary component is cited directly.

**One named regime.** The headline is stated in the
grant/floor regime: constant issuance rate `γ > 0` and
constant rule `lam` with `0 ≤ lam < 1`, so the equal-part
floor `(1 - lam) * γ / card I / (1 + γ)` is positive and
interior stationary shares exist. The incompatible
concentration regime (`lam = 1`, most patient type's share
tending to one, Herfindahl tending to one) is a boundary
leg, evaluated in `acceptance_tests_final` at the Stage 1263
witness numbers; a fixed positive floor and concentration
to one cannot both hold, and they are never conjoined as
conclusions about one path.

**Joint witness, separate packages.** The landed milestone
witnesses sit at incompatible types (singleton holder for
the Milestone 4/5 chain, two holders for ownership, three
for the majority cycle), so the worked example remains a
witness panel. The headline hypothesis itself is now
inhabited at two holders and two states:
`final_assumptions_witness` duplicates the singleton
stationary economy over two identical holders (masses and
shares `![1 / 2, 1 / 2]`, hours `1 / 4` each; every aggregate
keeps its singleton value because the per-type formulas read
masses only through `x i / μ i = 1`), duplicates the
two-state stochastic witness agent, and joins governance
compatibility at the same parameters and bounds with the
constitution actually moving — at equal shares and quota
`1 / 2` adoption needs both holders, and both strictly
prefer the challenger through the distribution channel.
`final_capstone_witness` applies the headline there and
evaluates the successor split, the unit-cost price and the
governance move. The packages remain separate
instantiations at shared types beyond the stated joins; no
single economy realising every leg at its panel numbers is
claimed, and the dichotomies (equal patience freezing
against unequal-patience concentration, majority cycle
against supermajority stability, floor against
concentration to one) still forbid conjoining the boundary
regimes about one path.

**Supplied items, listed in full.** The Milestone 2 package
(parameters, constitution, validity, the identification
`par.κ = weightsOf par`, positive patience, rule bounds, two
holders, initial simplex shares); the Milestone 5 package
(parameters, menu, domain bounds with positive floors,
validity, stationary point, basin with its monotonicity and
crossing clauses); the Milestone 6 package (dated CRRA
economies with kernel inside, per-date validity including
curvature and taste interiority, uniform-in-date bound,
parameters, menu, domain bounds, per-state derived selection
with per-state domain membership — successor adequacy in
every reachable state named inside it — per-state regimes,
grid technology, policy and projection); the governance
game (menu, agenda, voting rule and payoff channels supplied
throughout Milestone 3) with initial state and the named
compatibility condition joining governance successors to the
derived-clearing path, shares realised by definition so no
share-consistency field exists; the regime constants `γ`,
`lam`; the Markov governance data (weights, quotas at least
one half, proposal map, payoff with bound, discount
`β < 1` — the two strengthenings against the finite horizon,
listed for the release notes with the Stage 1176
`0 < lam` precedent); and the entrenchment data (payoff,
share path with maintained floor `f`, quota in
`[1 - f, 1)`, constitution path whose adoptions are carried
by decisive coalitions). Identity assignment, metering and
gate truth, fixed population, and the good-set closure of
Stage 1256 are supplied or open exactly as the milestone
headers state; none is assumed silently here, and the
good-set remnant does not enter because the basin path is
already a derived-step domain path. There is no consistency
field anywhere in this stage.

**Results.**

* `FinalAssumptions`: the supplied packages above, each
  field on its own line with its own type.
* `final_capstone` (main): one leg-block per milestone in
  the named grant/floor regime — Milestone 2 successor and
  floor at rate `γ`; Milestone 4 governed existence with
  subgame-perfect governance path at realised shares and
  the value-sum identity; Milestone 5 infinite
  derived-clearing path at unit-cost price with derived
  transversality; Milestone 6 pathwise derived context,
  infinite-horizon equilibrium with uniform bounds, and
  invariant grid law; Milestone 7 floor never binding at an
  interior stationary split, mixed stationary voting
  equilibrium existence, the amendment cycle as a
  stationary equilibrium that never settles, and
  entrenchment absorption with non-paralysis.
* `acceptance_tests_final`: the witness panel — evaluated
  witness legs of Stages 1263, 1270, 1276, 1284, 1285,
  1287 and 1289 in landed form, cited, not re-derived.
* `boundaries_final` (NEGATIVE bundle): pure governance
  fixed point may not exist; governed clearing can fail;
  stationary voting equilibrium is not unique; an invariant
  law is not an equilibrium; without a floor every fixed
  quota fails; no self-entrenchment; no continuation value
  at discount one.
* `worked_example_final`: evaluated numbers from the panel
  — successor split `![3 / 8, 5 / 8]`, floor `12 / 55`,
  aggregate patience `3 / 4` with gap `1 / 12`, cycle value
  `18 / 7` at discount `1 / 2`.
* `final_regressions`: constant-rule grant split, full
  pro rata non-interiority under unequal patience, equal
  patience interiority (Stage 1285); the finite majority
  cycle and its non-realisability through the landed
  channels (Stage 1288); quota-one paralysis, appeal
  theatre and the cap veto player (Stage 1289).
* `final_assumptions_witness / final_capstone_witness`:
  joint non-vacuity at two holders and two states, every
  field discharged, headline applied with successor split,
  unit-cost price and governance move evaluated.
* `no_complete_economy_claim` (NEGATIVE): the honesty
  bundle in the Stage 1196/1284 lineage with the final
  list — governance cycles forever at every discount below
  one, no canonical scalar excess-demand zero under curvature
  above one (equilibrium multiplicity OPEN, Stage 1283), welfare
  sign of the floor not unambiguous, pure
  fixed point may not exist. The name "governed ownership
  economy, restricted model, fully endogenous" is claimed
  only with the supplied-primitives list above attached:
  menu, agenda, rule, channels, identity and metering are
  supplied throughout.

**Built on.** Stage 1263 `ownership_capstone /
worked_example_ownership`; Stage 1270
`governed_equilibrium_exists / governed_witness /
governed_clearing_can_fail`; Stage 1276 `infinite_capstone /
infinite_capstone_witness`; Stage 1284
`stochastic_crra_capstone / capstone_witness`; Stage 1283
`selection_not_canonical`; Stage 1285
`floor_never_binds_interior / governance_witness_fin3 /
pure_fixed_point_may_not_exist /
floor_fixed_point_regressions`; Stage 1286
`floor_cost_witness / welfare_sign_not_unambiguous`; Stage
1287 `mixed_stationary_equilibrium_exists /
markov_governance_witness / beta_one_no_value /
equilibrium_not_unique / invariant_law_not_equilibrium`;
Stage 1288 `cycle_is_stationary_equilibrium /
infinite_cycles_witness / cycle_regressions`; Stage 1289
`entrenchment_headline / no_floor_fixed_quota_fails /
self_entrenchment_impossible / entrenchment_witness /
entrenchment_regressions`. All citations with
section-implicit parameters supply named arguments.

**Status: PARTIAL.** Assembly of PARTIAL milestones in one
named regime, over separate assumption packages with the
joins stated and a joint two-holder, two-state witness for
the headline hypothesis. Retained opens, named
in the milestone headers and not closed here: good set
strictly inside the invariant domain; heterogeneous
technology and input-price formation; slack price not
entry-stable; median coalition blocks clearing; agenda,
rule and payoff channels supplied; majority cycle and
agenda dependence; closure absorbing without safeguards,
safeguards amendable below a stabilising quota,
entrenchment not protection; selection dependence and
non-uniform convergence; basin not global; viability
neither welfare nor stability; continuum capital invariant
law on the reals; equilibrium price multiplicity above unit
curvature (OPEN; Stage 1283 gives scalar zeros only, Walras gap
`p/2`); grid law not a capital law;
luck concentrates pathwise while expected shares freeze;
floor design costs with ambiguous welfare sign;
multiplicity fibres in dispatch, rents and ownership
splits; identity and metering truth; pure stationary
equilibrium existence in general and ballot-game
equilibrium; exact-vote consistency in the smoothing
limit; date-varying issuance in the grant regime.

**Not claimed.** A complete economy; a single economy
realising every leg at once; welfare ranking of the floor,
of multiple equilibria, or of limit distributions;
stability of governance, of shares, or of the constitution
path; insurance of wage risk by ownership; any number
about a real economy.
-/

noncomputable section

open Finset Filter Topology
open DynamicComputeEquilibriumState

namespace FinalCapstone

variable {S I κ J P SG G : Type*} [Fintype S] [Nonempty S]
  [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty J] [Fintype SG]
  [Nonempty SG] [Fintype G] [DecidableEq G] [Nonempty G]

/-- **Every supplied item of the final assembly, listed.**
The Milestone 2, 5 and 6 assumption packages; the governance
game, initial state and named compatibility condition at the
Milestone 5 parameters and bounds; the grant/floor regime
constants; the Markov governance data with discount below
one and quotas at least one half; and the entrenchment data
with maintained floor and quota in the stabilising interval.
No consistency field: consistency is derived in Stages 1255
and 1279, shares are realised by definition in Stage 1270.
Each field carries its own type on its own line. -/
structure FinalAssumptions where
  own : OwnershipCapstone.OwnershipAssumptions (I := I)
    (κ := κ) (J := J)
  inf : InfiniteCapstone.InfiniteAssumptions (I := I)
    (κ := κ) (J := J) (P := P)
  stoch : StochasticCapstone.Assumptions S I κ J P SG G
  game : AmendmentBackwardInduction.GovernanceGame I
  s0 : ESCBookBudgetDynamics.EndogenousState I P J
  hcomp : GovernedEconomyFinite.GovernedCompatibility
    inf.par inf.b game s0
  γ : ℝ
  lam : ℝ
  hγ : 0 < γ
  hlam0 : 0 ≤ lam
  hlam1 : lam < 1
  govW : G → I → ℝ
  govQ : G → ℝ
  govProp : G → G
  govPay : G → I → ℝ
  govBeta : ℝ
  hw : ∀ c i, 0 ≤ govW c i
  hq : ∀ c, 1 / 2 ≤ govQ c
  hβ0 : 0 ≤ govBeta
  hβ1 : govBeta < 1
  govB : ℝ
  hB0 : 0 ≤ govB
  hB : ∀ c i, |govPay c i| ≤ govB
  entPay : G → I → ℝ
  entX : ℕ → I → ℝ
  entSum : ∀ t : ℕ, ∑ i, entX t i = 1
  entF : ℝ
  entQ : ℝ
  entFloor : ∀ t : ℕ, ∀ i : I, entF ≤ entX t i
  entQlo : 1 - entF ≤ entQ
  entQhi : entQ < 1
  entC : ℕ → G
  entStep : ∀ t : ℕ, entC (t + 1) = entC t ∨
    ∃ S : Finset I, VotingPower.Decisive (entX t) entQ S ∧
      ∀ i ∈ S, entPay (entC t) i < entPay (entC (t + 1)) i

#print axioms FinalCapstone.FinalAssumptions

/-- **Main theorem: the final assembly in the grant/floor
regime.** From the listed packages: Milestone 2 successor
and positive floor at rate `γ`; Milestone 4 governed
existence, subgame-perfect at realised shares, value-sum
identity; Milestone 5 infinite path at unit-cost price with
derived transversality; Milestone 6 pathwise derived
context, infinite equilibrium with uniform bounds, invariant
grid law; Milestone 7 floor never binding interior, mixed
stationary voting equilibrium, amendment cycle stationary
and never settling, entrenchment absorption and
non-paralysis. The concentration regime is not conjoined;
see the header. -/
theorem final_capstone (A : FinalAssumptions (S := S)
    (I := I) (κ := κ) (J := J) (P := P) (SG := SG)
    (G := G)) :
    (VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor A.own.par A.own.con
          A.γ A.own.x0)
      ∧ ∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed
            A.own.con A.own.x0) * A.γ
          / (Fintype.card I : ℝ) / (1 + A.γ)
          ≤ OwnershipShareMap.shareSuccessor A.own.par
            A.own.con A.γ A.own.x0 i)
    ∧ (∃ ge : GovernedEconomyFinite.GovernedEquilibrium (P := P)
          A.inf.par A.inf.b A.game,
        ge.eq.state 0 = A.s0 ∧
        AmendmentBackwardInduction.SubgamePerfect
          (GovernedEconomyFinite.realisedGame A.game
            ge.eq.state)
          (AmendmentBackwardInduction.govPath
            (GovernedEconomyFinite.realisedGame A.game
              ge.eq.state)
            (ge.eq.state 0).constitution
            (ge.eq.state 0).access) ∧
        ∀ i : I,
          AmendmentBackwardInduction.govValue
              (GovernedEconomyFinite.realisedGame A.game
                ge.eq.state)
              A.game.horizon 0 (ge.eq.state 0).constitution
              (ge.eq.state 0).access i
            = ∑ s ∈ Finset.range A.game.horizon,
                A.game.discount ^ s
                  * GovernanceFeedbackAndAmendment.amendmentPayoff A.game.menu
                      (ge.eq.state s).x
                      (AmendmentBackwardInduction.govPath
                        (GovernedEconomyFinite.realisedGame
                          A.game ge.eq.state)
                        (ge.eq.state 0).constitution
                        (ge.eq.state 0).access (s + 1)).1 i)
    ∧ (∃ infEq :
          FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
            A.inf.par A.inf.menu A.inf.b,
        infEq.state = A.inf.B.state ∧
        infEq.sel = A.inf.B.sel ∧
        (∀ t, infEq.price t =
          JointComputeFactorChoice.unitCost A.inf.par.q
            A.inf.par.a) ∧
        ∀ i, TransversalityNoBubble.HouseholdTVC A.inf.par
          A.inf.menu A.inf.b infEq i)
    ∧ (StochasticContextFromChoices.PathwiseConsistent
          A.stoch.par A.stoch.b A.stoch.sd
        ∧ (∃ eq :
              StochasticCRRAInfinite.InfiniteEquilibrium
                A.stoch.E,
            (∀ (t : ℕ) (s : S), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
              ∧ ∀ (t : ℕ) (s : S),
                |eq.x t s|
                  ≤ 2 * (Fintype.card I : ℝ) * A.stoch.B)
        ∧ ∃ μ : SG × G → ℝ, MarkovStationary.Law μ
            ∧ InvariantLaws.Stationary
                (ComputeCapitalInvariantLaw.gridKernel
                  A.stoch.tech A.stoch.policy A.stoch.grid) μ
            ∧ ∀ B' : ℝ,
                (∀ g : G, |A.stoch.grid.point g| ≤ B') →
                |∑ a : SG × G,
                    μ a * A.stoch.grid.point a.2| ≤ B')
    ∧ (∀ (β x : I → ℝ), (∀ i, 0 < β i) →
          VotedOwnership.Simplex x → (∀ i, 0 < x i) →
          ConstrainedShares.stepK A.γ A.lam β x = x →
          ∀ i, IssuanceFloorFixedPoint.floorOf (I := I)
            A.γ A.lam < x i)
    ∧ Nonempty (MarkovGovernance.MixedStationaryVotingEquilibrium A.govW A.govQ
        A.govProp A.govPay A.govBeta)
    ∧ ((∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
            (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
            MarkovGovernance.cyclePropG
            MarkovGovernance.cyclePayG A.govBeta,
          (∀ c, eq.p c = 1) ∧
            eq.V = InfiniteAmendmentCycles.cycleValueβ
              A.govBeta) ∧
        (∀ t, InfiniteAmendmentCycles.cyclePath (t + 3)
          = InfiniteAmendmentCycles.cyclePath t) ∧
        (∀ c : Fin 3, ∀ T : ℕ, ∃ t ≥ T,
          InfiniteAmendmentCycles.cyclePath t = c) ∧
        ¬ ∃ T : ℕ, ∀ t ≥ T,
          InfiniteAmendmentCycles.cyclePath t
            = InfiniteAmendmentCycles.cyclePath T)
    ∧ (Entrenchment.Absorbing A.entC ∧
        (∀ t : ℕ, Entrenchment.NonParalysing (A.entX t)
          A.entQ) ∧
        ∀ t : ℕ, ∀ i : I,
          ¬ VotingPower.Decisive (A.entX t) A.entQ
            (Finset.univ \ {i})) := by
  have hown := (OwnershipCapstone.ownership_capstone
    A.own).1 A.γ A.hγ.le
  have hgov := GovernedEconomyFinite.governed_equilibrium_exists A.inf.par A.inf.V A.inf.b
    A.game A.s0 A.inf.hbK A.inf.hbKc A.hcomp
  obtain ⟨infEq, hstate, hsel, hprice, -, htvc, -⟩ :=
    InfiniteCapstone.infinite_capstone A.inf
  have hstoch := StochasticCapstone.stochastic_crra_capstone A.stoch
  refine ⟨hown, hgov, ⟨infEq, hstate, hsel, hprice, htvc⟩,
    ⟨hstoch.2.1.2.1, hstoch.2.2.1, hstoch.2.2.2.1⟩,
    fun β x hβ hx hxpos hfix i =>
      IssuanceFloorFixedPoint.floor_never_binds_interior
        A.γ A.lam β x A.hγ.le A.hlam0 hβ hx hxpos hfix i,
    MarkovGovernance.mixed_stationary_equilibrium_exists
      A.hw A.hq A.hβ0 A.hβ1 A.govB A.hB0 A.hB,
    InfiniteAmendmentCycles.cycle_is_stationary_equilibrium
      A.hβ0 A.hβ1,
    Entrenchment.entrenchment_headline A.entPay A.entX
      A.entSum A.entF A.entQ A.entFloor A.entQlo A.entQhi
      A.entC (Set.toFinite _) A.entStep⟩

#print axioms FinalCapstone.final_capstone

/-- **Acceptance tests: the witness panel.** Evaluated
witness legs of the milestone capstones and Milestone 7
stages in landed form: ownership successor, concentration
at full pro rata, grant floor and frozen equal patience
(Stage 1263); governed economy with governance actually
moving (Stage 1270); infinite stationary path at unit
stocks (Stage 1276); two-state stochastic economy with
pathwise consistency, infinite equilibrium, grid law and
luck concentration (Stage 1284); interior governance fixed
point at three holders (Stage 1285); cyclic stationary
voting equilibrium with computed values (Stage 1287);
entrenchment lock at equal shares with the floor doing
real work (Stage 1289). A panel, not one economy: the
instances are incompatible by the dichotomies in the
header, and no identification between them is claimed. -/
theorem acceptance_tests_final :
    (OwnershipCapstone.witnessAssumptions.par
          = OwnershipShareMap.witnessParamsOf 1
        ∧ OwnershipCapstone.witnessAssumptions.x0
          = ![1 / 2, 1 / 2]
        ∧ VotedOwnership.Simplex
            (OwnershipShareMap.shareSuccessor
              OwnershipCapstone.witnessAssumptions.par
              OwnershipCapstone.witnessAssumptions.con (1 / 4)
              OwnershipCapstone.witnessAssumptions.x0)
        ∧ OwnershipShareMap.shareSuccessor
              OwnershipCapstone.witnessAssumptions.par
              OwnershipCapstone.witnessAssumptions.con (1 / 4)
              OwnershipCapstone.witnessAssumptions.x0
            = ![3 / 8, 5 / 8]
        ∧ Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath (1 / 4) 1
                (OwnershipShareMap.weightsOf
                  OwnershipCapstone.witnessAssumptions.par)
                OwnershipCapstone.witnessAssumptions.x0 t 1)
            atTop (𝓝 1)
        ∧ (∃ ss : Fin 2 → ℝ, VotedOwnership.Simplex ss
            ∧ ConstrainedShares.stepK (1 / 4) (1 / 2)
                (OwnershipShareMap.weightsOf
                  OwnershipCapstone.witnessAssumptions.par)
                ss = ss
            ∧ ∀ i, (1 / 20 : ℝ) ≤ ss i ∧ 0 < ss i)
        ∧ (1 / 10 : ℝ) ≤ ConstrainedShares.stepK (1 / 4) 0
              (OwnershipShareMap.weightsOf
                OwnershipCapstone.witnessAssumptions.par)
              OwnershipCapstone.witnessAssumptions.x0 0
        ∧ ∀ t, EqualPatienceFrozen.sharePathOf
              EqualPatienceFrozen.witnessParams
              EqualPatienceFrozen.witnessConstitution (1 / 4)
              ![3 / 4, 1 / 4] t = ![3 / 4, 1 / 4])
    ∧ (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1)
            (Fin 1))
          (_V : ParamsValid par)
          (b : InvariantDomainAndTruncation.DomainBounds)
          (game : AmendmentBackwardInduction.GovernanceGame (Fin 1))
          (s0 : ESCBookBudgetDynamics.EndogenousState
            (Fin 1) Unit (Fin 1)),
          0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
          GovernedEconomyFinite.GovernedCompatibility par b
            game s0 ∧
          ∃ ge : GovernedEconomyFinite.GovernedEquilibrium (P := Unit)
              par b game,
            ge.eq.state 0 = s0 ∧
            (ge.eq.state 0).constitution
              = GovernedEconomyFinite.govC0 ∧
            (ge.eq.state 1).constitution
              = GovernedEconomyFinite.govC1 ∧
            (ge.eq.state 1).constitution
              ≠ (ge.eq.state 0).constitution ∧
            AmendmentBackwardInduction.SubgamePerfect
              (GovernedEconomyFinite.realisedGame game
                ge.eq.state)
              (AmendmentBackwardInduction.govPath
                (GovernedEconomyFinite.realisedGame game
                  ge.eq.state)
                (ge.eq.state 0).constitution
                (ge.eq.state 0).access) ∧
            ∀ t : ℕ,
              (GovernedEconomyFinite.realisedGame game
                ge.eq.state).shares t = (ge.eq.state t).x)
    ∧ (∃ A : InfiniteCapstone.InfiniteAssumptions
            (I := Fin 1) (κ := Fin 1) (J := Fin 1)
            (P := Unit),
          A.st.sel.L = 1 / 4 ∧ A.st.sStar.K = 1 ∧
          A.st.sStar.Kc = 1 ∧
          Tendsto (fun t => (A.B.state t).K) atTop (𝓝 1) ∧
          Tendsto (fun t => (A.B.state t).Kc) atTop (𝓝 1) ∧
          (∀ i, TransversalityNoBubble.HouseholdTVC A.par
            A.menu A.b (InfiniteCapstone.basinEquilibrium A)
            i) ∧
          (∀ t, (InfiniteCapstone.basinEquilibrium A).price t
            = JointComputeFactorChoice.unitCost A.par.q
              A.par.a) ∧
          ∀ T : ℕ, ∃ eq :
              EndogenousFiniteHorizonExistence.EndogenousEquilibrium (P := Unit) A.par A.menu A.b T,
            eq.state = A.B.state ∧ eq.sel = A.B.sel)
    ∧ (∃ A : StochasticCapstone.Assumptions (Fin 2) (Fin 1)
            (Fin 1) (Fin 1) Unit (Fin 2) (Fin 2),
          A.B = 5
            ∧ (∀ t : ℕ, (A.E t).qmin = 1 / 4
                ∧ (A.E t).M = 5
                ∧ ∀ i : Fin 1, (A.E t).σ i = 2
                    ∧ (A.E t).θ i = 1 / 4)
            ∧ StochasticContextFromChoices.PathwiseConsistent A.par A.b A.sd
            ∧ (∃ eq : StochasticCRRAInfinite.InfiniteEquilibrium A.E,
                (∀ (t : ℕ) (s : Fin 2),
                    0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
                  ∧ ∀ (t : ℕ) (s : Fin 2),
                    |eq.x t s|
                      ≤ 2 * (Fintype.card (Fin 1) : ℝ)
                        * A.B)
            ∧ (∃ μ : Fin 2 × Fin 2 → ℝ,
                MarkovStationary.Law μ
                ∧ InvariantLaws.Stationary
                    (ComputeCapitalInvariantLaw.gridKernel
                      A.tech A.policy A.grid) μ
                ∧ ∀ B' : ℝ,
                    (∀ g : Fin 2, |A.grid.point g| ≤ B') →
                    |∑ a : Fin 2 × Fin 2,
                        μ a * A.grid.point a.2| ≤ B')
            ∧ CaptureConcentration.herf
                StochasticOwnershipLimit.luckStart = 1 / 2)
    ∧ (VotedOwnership.Simplex ![2 / 5, 3 / 10, 3 / 10] ∧
        (∀ i, 0 < (![2 / 5, 3 / 10, 3 / 10] : Fin 3 → ℝ)
          i) ∧
        ConstrainedShares.stepK (36 / 19) 0
            ![5 / 6, 1 / 2, 1 / 2] ![2 / 5, 3 / 10, 3 / 10]
          = ![2 / 5, 3 / 10, 3 / 10] ∧
        VotedOwnership.above ![2 / 5, 3 / 10, 3 / 10]
            ![2 / 5, 3 / 10, 3 / 10] = 2 / 5 ∧
        VotedOwnership.below ![2 / 5, 3 / 10, 3 / 10]
            ![2 / 5, 3 / 10, 3 / 10] = 3 / 5 ∧
        IssuanceFloorFixedPoint.floorOf (I := Fin 3)
            (36 / 19) 0 = 12 / 55 ∧
        ConstrainedShares.stepK (36 / 19)
            (VotedOwnership.votedRule 0
              ![2 / 5, 3 / 10, 3 / 10]
              ![2 / 5, 3 / 10, 3 / 10])
            ![5 / 6, 1 / 2, 1 / 2] ![2 / 5, 3 / 10, 3 / 10]
          = ![2 / 5, 3 / 10, 3 / 10])
    ∧ ((∀ c i : Fin 3, 0 ≤ (fun _ _ => (1 : ℝ) / 3) c i) ∧
        (∀ c : Fin 3, 1 / 2 ≤ (fun _ => (1 : ℝ) / 2) c) ∧
        (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧
        (∀ c i, |MarkovGovernance.cyclePayG c i| ≤ 2) ∧
        ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
            (fun _ _ => (1 : ℝ) / 3) (fun _ => 1 / 2)
            MarkovGovernance.cyclePropG
            MarkovGovernance.cyclePayG (1 / 2),
          (∀ c, eq.p c = 1) ∧
            eq.V = MarkovGovernance.cycleValueG ∧
            eq.V 0 0 = 18 / 7 ∧
            MarkovGovernance.BeatsG (fun _ _ => (1 : ℝ) / 3)
              (fun _ => 1 / 2)
              (fun c i => 2 * MarkovGovernance.cyclePayG c i)
              (MarkovGovernance.cyclePropG 0) 0)
    ∧ ((∀ i : Fin 3, (1 : ℝ) / 3
            ≤ AmendmentCycles.cycleShares i) ∧
        (∑ i, AmendmentCycles.cycleShares i = 1) ∧
        (∀ i : Fin 3, ¬ VotingPower.Decisive
          AmendmentCycles.cycleShares (3 / 4)
          (Finset.univ \ {i})) ∧
        Entrenchment.NonParalysing
          AmendmentCycles.cycleShares (3 / 4) ∧
        (∀ i : Fin 3, ¬ VotingPower.Decisive
          AmendmentCycles.cycleShares (2 / 3)
          (Finset.univ \ {i})) ∧
        Entrenchment.Absorbing
          (fun _ : ℕ => AmendmentCycles.cycleA) ∧
        ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
          VotingPower.Decisive x (2 / 3) {0}) :=
  ⟨OwnershipCapstone.worked_example_ownership,
    GovernedEconomyFinite.governed_witness,
    InfiniteCapstone.infinite_capstone_witness,
    StochasticCapstone.capstone_witness,
    IssuanceFloorFixedPoint.governance_witness_fin3,
    MarkovGovernance.markov_governance_witness,
    Entrenchment.entrenchment_witness⟩

#print axioms FinalCapstone.acceptance_tests_final

omit [DecidableEq G] [DecidableEq I] in
/-- **Boundaries (NEGATIVE bundle).** Component legs cited
from the milestone boundary bundles and Milestone 7
NEGATIVEs, never whole bundles: the pure governance fixed
point may not exist at two holders (Stage 1285); adoption
moves the constitution regardless of clearing and the
median coalition refuses the clearing distribution (Stage
1270, Stage 1253 inside it); stationary voting equilibrium
is not unique and an invariant law is not an equilibrium
(Stage 1287); without a maintained floor every fixed quota
below one admits a decisive singleton with the other holder
below any floor the quota interval would need, and no
constitution field is self-entrenching against a decisive
coalition with an unlocking agenda (Stage 1289); no
continuation value exists at discount one, so the discount
strengthening is essential (Stage 1287). The retained opens
are listed in the header. -/
theorem boundaries_final :
    (ConstrainedShares.stepK (1 / 3) 0 ![1 / 2, 5 / 6]
          ![1 / 4, 3 / 4] = ![1 / 4, 3 / 4] ∧
        VotedOwnership.above ![1 / 4, 3 / 4] ![1 / 4, 3 / 4]
          = 3 / 4 ∧
        VotedOwnership.below ![1 / 4, 3 / 4] ![1 / 4, 3 / 4]
          = 1 / 4 ∧
        IssuanceFloorFixedPoint.floorOf (I := Fin 2)
            (1 / 3) 0 = 1 / 8 ∧
        ¬ ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
          (∀ i, 0 < x i) ∧
          ConstrainedShares.stepK (1 / 3)
            (VotedOwnership.votedRule 0 x x) ![1 / 2, 5 / 6]
            x = x)
    ∧ (AmendmentBackwardInduction.govSuccessor
          (GovernedEconomyFinite.realisedGame
            GovernedEconomyFinite.govGame
            (fun _ =>
              EndogenousDateConsistency.witnessState)) 0 1
          GovernedEconomyFinite.govC0
          GovernedEconomyFinite.govR0
        = (GovernedEconomyFinite.govC1,
            GovernedEconomyFinite.govR0) ∧
        GovernedEconomyFinite.govC1
          ≠ GovernedEconomyFinite.govC0 ∧
        VotingPower.Decisive (fun _ : Fin 3 => (1 : ℝ))
            (1 / 2) {0, 1} ∧
        ∀ p : ℝ, 3 / 4 ≤ p → p ≤ 1 →
          ∀ i ∈ ({0, 1} : Finset (Fin 3)),
            -|p - ![0, 0, 1] i|
              < -|(0 : ℝ) - ![0, 0, 1] i|)
    ∧ (∃ eq₀ eq₁ : MarkovGovernance.MixedStationaryVotingEquilibrium
          ((fun _ _ => (1 : ℝ)) : Fin 2 → Fin 2 → ℝ)
          ((fun _ => 1 / 2) : Fin 2 → ℝ) (fun c : Fin 2 => 1 - c)
          ((fun _ _ => 0) : Fin 2 → Fin 2 → ℝ) (1 / 2),
        (∀ c : Fin 2, eq₀.p c = 0) ∧ (∀ c : Fin 2, eq₁.p c = 1))
    ∧ (MarkovStationary.Law (fun _ : Fin 2 => (1 : ℝ) / 2)
        ∧ InvariantLaws.Stationary
            (MarkovGovernance.kernelOf
              (fun c : Fin 2 => 1 - c) (fun _ => 0))
            (fun _ => (1 : ℝ) / 2)
        ∧ MarkovGovernance.BeatsG
            ((fun _ _ => (1 : ℝ)) : Fin 2 → Fin 1 → ℝ)
            ((fun _ => 1 / 2) : Fin 2 → ℝ)
            ((fun c _ => if c = 0 then 0 else 1) :
              Fin 2 → Fin 1 → ℝ) (1 : Fin 2) (0 : Fin 2))
    ∧ (∀ q : ℝ, 0 ≤ q → q < 1 →
          ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
            VotingPower.Decisive x q {0} ∧
            x 1 < (1 - q) / 2)
    ∧ (∀ (x : I → ℝ)
          (c : ComputeConstitutionalAmendments.Constitution)
          (S : Finset I) (q' : ℝ),
          VotingPower.Decisive x c.amendQuota S →
          ComputeConstitutionalAmendments.Amends x c
              ⟨fun c' => { c' with amendQuota := q' }, 0,
                true⟩ S ∧
            (ComputeConstitutionalAmendments.applyAmendment c
                ⟨fun c' => { c' with amendQuota := q' }, 0,
                  true⟩).amendQuota = q' ∧
            (ComputeConstitutionalAmendments.applyAmendment c
                ⟨fun c' => { c' with amendQuota := q' }, 0,
                  true⟩).version = c.version + 1)
    ∧ (∀ (prop : G → G) (p : G → ℝ),
          (∀ c, p c ∈ Set.Icc (0 : ℝ) 1) →
          ¬ ∃ V : G → I → ℝ,
            V = MarkovGovernance.valueOp prop
              (fun _ _ => 1) 1 p V) :=
  ⟨IssuanceFloorFixedPoint.pure_fixed_point_may_not_exist,
    GovernedEconomyFinite.governed_clearing_can_fail,
    MarkovGovernance.equilibrium_not_unique,
    MarkovGovernance.invariant_law_not_equilibrium,
    Entrenchment.no_floor_fixed_quota_fails,
    Entrenchment.self_entrenchment_impossible (I := I),
    fun prop p hp => MarkovGovernance.beta_one_no_value
      prop p hp⟩

#print axioms FinalCapstone.boundaries_final

/-- **Worked example: evaluated numbers from the panel.**
Ownership successor `![3 / 8, 5 / 8]` from equal shares at
patience `![1 / 2, 5 / 6]` (Stage 1263); governance floor
`12 / 55` strictly below the three-holder grant split
(Stage 1285); aggregate patience `3 / 4`, gap `1 / 12`
below the most patient type, at the two-holder floor split
(Stage 1286); cycle continuation value `18 / 7` at discount
`1 / 2` (Stages 1287–1288). The hypothesis table mapping
each assumption row to its panel instance and verification
is in the stage note. -/
theorem worked_example_final :
    OwnershipShareMap.shareSuccessor
          OwnershipCapstone.witnessAssumptions.par
          OwnershipCapstone.witnessAssumptions.con (1 / 4)
          OwnershipCapstone.witnessAssumptions.x0
        = ![3 / 8, 5 / 8] ∧
      IssuanceFloorFixedPoint.floorOf (I := Fin 3)
          (36 / 19) 0 = 12 / 55 ∧
      UnequalPatienceComputeGE.aggPatience ![1 / 2, 5 / 6]
          ![1 / 4, 3 / 4] = 3 / 4 ∧
      (5 / 6 : ℝ)
          - UnequalPatienceComputeGE.aggPatience
              ![1 / 2, 5 / 6] ![1 / 4, 3 / 4] = 1 / 12 ∧
      InfiniteAmendmentCycles.cycleValueβ (1 / 2) 0 0
        = 18 / 7 :=
  ⟨OwnershipCapstone.worked_example_ownership.2.2.2.1,
    IssuanceFloorFixedPoint.governance_witness_fin3.2.2.2.2.2.1,
    FloorDesignCosts.floor_cost_witness.2.2.2.1,
    FloorDesignCosts.floor_cost_witness.2.2.2.2.1,
    InfiniteAmendmentCycles.infinite_cycles_witness.2.2.2.1⟩

#print axioms FinalCapstone.worked_example_final

/-- **Regressions.** Constant smoothed rule recovers the
unique grant split, full pro rata has no interior
stationary split under unequal patience, and equal patience
recovers interiority (Stage 1285); the infinite cycle rests
on the finite majority cycle, which is not realisable
through the landed payoff channels (Stage 1288, Stage 1267
inside it); quota one paralyses, appeal theatre stands,
and the vote cap leaves a veto player (Stage 1289, Stages
1267, 1234 and 1231 inside it). Finite-horizon and
degenerate-kernel regressions stand in Stages 1276 and
1284 and are cited in the header, not re-bundled. -/
theorem final_regressions
    (γ lo : ℝ) (β : I → ℝ)
    (hγ : 0 < γ) (hlo0 : 0 ≤ lo) (hlo1 : lo < 1)
    (hβ : ∀ i, 0 < β i) :
    ((∃ x : I → ℝ, VotedOwnership.Simplex x ∧
          ConstrainedShares.stepK γ lo β x = x) ∧
        ((∃ i j, β i ≠ β j) →
          ¬ ∃ x : I → ℝ, VotedOwnership.Simplex x ∧
            (∀ i, 0 < x i) ∧
            ConstrainedShares.stepK γ 1 β x = x) ∧
        ((∀ i j, β i = β j) →
          ∃ x : I → ℝ, VotedOwnership.Simplex x ∧
            (∀ i, 0 < x i) ∧
            ConstrainedShares.stepK γ 1 β x = x))
    ∧ (VotingRulesOnMenu.Beats
          VotingRulesOnMenu.majorityRule
          AmendmentCycles.cyclePay
          AmendmentCycles.cycleShares
          AmendmentCycles.cycleC AmendmentCycles.cycleA ∧
        ¬ ∃ menu :
            GovernanceFeedbackAndAmendment.GovernanceMenu
              (Fin 3),
          VotingRulesOnMenu.Beats
              VotingRulesOnMenu.majorityRule
              (GovernanceFeedbackAndAmendment.amendmentPayoff menu
                AmendmentCycles.cycleShares)
              AmendmentCycles.cycleShares
              AmendmentCycles.cycleA AmendmentCycles.cycleB ∧
          VotingRulesOnMenu.Beats
              VotingRulesOnMenu.majorityRule
              (GovernanceFeedbackAndAmendment.amendmentPayoff menu
                AmendmentCycles.cycleShares)
              AmendmentCycles.cycleShares
              AmendmentCycles.cycleB AmendmentCycles.cycleC ∧
          VotingRulesOnMenu.Beats
              VotingRulesOnMenu.majorityRule
              (GovernanceFeedbackAndAmendment.amendmentPayoff menu
                AmendmentCycles.cycleShares)
              AmendmentCycles.cycleShares
              AmendmentCycles.cycleC
              AmendmentCycles.cycleA)
    ∧ ((∀ (pay : ComputeConstitutionalAmendments.Constitution → I → ℝ)
            (x : I → ℝ), (∀ i, 0 ≤ x i) →
            ∀ c c' : ComputeConstitutionalAmendments.Constitution,
            ¬ VotingRulesOnMenu.Beats
              (VotingRulesOnMenu.supermajorityRule 1) pay x
              c' c) ∧
        (¬ ComputeGovernanceAppeals.Standing
            (![3 / 5, 2 / 5] : Fin 2 → ℝ) (1 / 2) 1) ∧
        VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
              ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {0, 1} ∧
          ∀ i, ¬ VotingPower.Decisive
            (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
              ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i}) :=
  ⟨IssuanceFloorFixedPoint.floor_fixed_point_regressions
      γ lo β hγ hlo0 hlo1 hβ,
    InfiniteAmendmentCycles.cycle_regressions,
    Entrenchment.entrenchment_regressions (I := I)⟩

#print axioms FinalCapstone.final_regressions

/-- **No complete economy claim (NEGATIVE).** Honesty
bundle in the Stage 1196/1284 lineage with the final list:
the amendment cycle never settles at discount `1 / 2`, and
by Stage 1288 at every discount below one; there is no
unique positive zero of the scalar excess-demand function in
the curvature-above-one exhibit, so selection is not canonical
(Stage 1283; the zeros are not equilibria, GE multiplicity OPEN); the
welfare sign of the floor is not unambiguous — utilitarian
log welfare prefers the interior split at every background
level while the supplied patience-weighted criterion flips
between background `1 / 10` and `1` (Stage 1286); and the
pure governance fixed point may not exist (Stage 1285).
What is claimed is the restricted model of the header, in
the named regime, with the supplied-primitives list and
the retained opens attached. A complete economy — one
instance realising every leg, canonical selection, stable
governance, insured wage risk, continuum invariant law,
derived identity and metering — is not claimed. -/
theorem no_complete_economy_claim :
    (¬ ∃ T : ℕ, ∀ t ≥ T,
        InfiniteAmendmentCycles.cyclePath t
          = InfiniteAmendmentCycles.cyclePath T) ∧
      (¬ ∃! p : ℝ, 0 < p ∧
        CRRAMultiplicity.exhibitExcess p = 0) ∧
      ((∀ y : ℝ, 0 < y →
            FloorDesignCosts.utilWelfare y 1 ![0, 1]
              < FloorDesignCosts.utilWelfare y 1
                ![1 / 4, 3 / 4]) ∧
        FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6]
            (1 / 10) 1 ![0, 1]
          < FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6]
              (1 / 10) 1 ![1 / 4, 3 / 4] ∧
        FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6] 1 1
            ![1 / 4, 3 / 4]
          < FloorDesignCosts.patienceWelfare ![1 / 2, 5 / 6]
              1 1 ![0, 1]) ∧
      ¬ ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
        (∀ i, 0 < x i) ∧
        ConstrainedShares.stepK (1 / 3)
          (VotedOwnership.votedRule 0 x x) ![1 / 2, 5 / 6]
          x = x :=
  ⟨(InfiniteAmendmentCycles.cycle_is_stationary_equilibrium (β := 1 / 2)
      (by norm_num) (by norm_num)).2.2.2,
    CRRAMultiplicity.selection_not_canonical,
    FloorDesignCosts.welfare_sign_not_unambiguous,
    IssuanceFloorFixedPoint.pure_fixed_point_may_not_exist.2.2.2.2⟩

#print axioms FinalCapstone.no_complete_economy_claim

/-- Two-type witness parameters: the stationary witness economy
duplicated over two household types of mass `1/2` each, with
initial shares `![1/2, 1/2]`. One input, one operator type;
unit cost is `1`; taste share `θ = 2/7` as in
`stationaryParams`, so the required allocation `1/2` exactly
replaces depreciated goods capital at `δ = 1/2`, `K = 1`. -/
def witnessParams2 : ComputeEquilibriumParams (Fin 2) (Fin 1)
    (Fin 1) :=
  ⟨⟨![1 / 2, 1 / 2], fun _ => 2, fun _ => 0, fun _ => 1 / 2, 0, 8,
      1 / 4, 1 / 2, 1 / 2, 0, 0, 1, ![1 / 2, 1 / 2]⟩,
    1 / 4, 1 / 2, 0, 0, 2 / 7, 2, 1, 1, fun _ => 1 / 2, fun _ => 1,
    fun _ => 1, 0⟩

#print axioms FinalCapstone.witnessParams2

/-- Two-type witness governance menu: singleton constitution
and access regime over `Fin 2`, identity agendas, zero payoff
channels. -/
def witnessMenu2 :
    GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 2) :=
  ⟨{⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩}, {⟨∅, ∅, 1 / 2, 0⟩},
    id, id, fun _ => 0, fun _ => 0, fun _ => 0⟩

#print axioms FinalCapstone.witnessMenu2

/-- Two-type witness state: unit goods and compute stocks,
shares `![1/2, 1/2]`, hours `1/4` for each type, zero
budget/book/stocks at the menu constitution and access
regime. -/
def witnessState2 :
    ESCBookBudgetDynamics.EndogenousState (Fin 2) Unit (Fin 1) :=
  ⟨⟨1, 1, ![1 / 2, 1 / 2], fun _ => 1 / 4,
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        0, 0⟩,
      ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
      ⟨∅, ∅, 1 / 2, 0⟩,
      ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩,
    ⟨0, 0, 0, 0, fun _ => 1, [], DisputeFinality.init⟩⟩

#print axioms FinalCapstone.witnessState2

/-- **Two-type non-vacuity witness for the infinite capstone.**
The duplicated stationary economy satisfies every field of
`InfiniteCapstone.InfiniteAssumptions` at `I = Fin 2`,
`κ = J = Fin 1`, `P = Unit`: parameter validity, the singleton
menu, the reused domain bounds with positive floors, a
stationary point at labour `1/4`, unit stocks and shares
`![1/2, 1/2]` stepping to itself, and the constant basin
around it. The proof mirrors
`EndogenousFiniteHorizonExistence.equilibrium_witness` field
by field, with `Fin.sum_univ_two` in place of
`Fin.sum_univ_one` at every mass-weighted sum; the per-type
hours and saving formulas duplicate exactly because they read
the masses only through `x i / μ i = 1`. -/
theorem infinite_assumptions_witness2 :
    ∃ A : InfiniteCapstone.InfiniteAssumptions (I := Fin 2)
        (κ := Fin 1) (J := Fin 1) (P := Unit),
      A.par = witnessParams2 ∧ A.menu = witnessMenu2 ∧
      A.b = EndogenousDateConsistency.witnessBounds ∧
      A.st.sStar = witnessState2 ∧
      A.st.sel
        = EndogenousFiniteHorizonExistence.stationarySelection ∧
      (∀ t, A.B.state t = A.st.sStar) ∧
      (∀ t, A.B.sel t = A.st.sel) ∧
      A.st.sel.L = 1 / 4 ∧ A.st.sStar.K = 1 ∧
      A.st.sStar.Kc = 1 ∧ A.st.sStar.x = ![1 / 2, 1 / 2] ∧
      ParamsValid witnessParams2 ∧
      witnessState2
        ∈ InvariantDomainAndTruncation.InvariantStates
          witnessParams2 witnessMenu2
          EndogenousDateConsistency.witnessBounds ∧
      EndogenousDateConsistency.DerivedRegime witnessParams2
        EndogenousDateConsistency.witnessBounds witnessState2
        EndogenousFiniteHorizonExistence.stationarySelection ∧
      EndogenousFiniteHorizonExistence.Step' witnessParams2
        EndogenousFiniteHorizonExistence.stationarySelection
        witnessState2 witnessState2 := by
  have hpow : ((1 / 4 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = ((1 / 2 : ℝ)) ^ 2 by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  have hμ2 : ∀ i, witnessParams2.μ i = 1 / 2 :=
    fun i => by fin_cases i <;> simp [witnessParams2]
  have hx02 : ∀ i, witnessParams2.x0 i = 1 / 2 :=
    fun i => by fin_cases i <;> simp [witnessParams2]
  have hx2 : ∀ i, witnessState2.x i = 1 / 2 :=
    fun i => by fin_cases i <;> simp [witnessState2]
  have hμpos : ∀ i, 0 < witnessParams2.μ i :=
    fun i => by rw [hμ2 i]; norm_num
  have hsimplex : VotedOwnership.Simplex witnessState2.x :=
    ⟨fun i => by rw [hx2 i]; norm_num,
      by rw [Fin.sum_univ_two, hx2 0, hx2 1]; norm_num⟩
  have hV : ParamsValid witnessParams2 :=
    ⟨⟨fun i => by rw [hμ2 i]; norm_num,
      fun _ => by norm_num [witnessParams2],
      fun _ => by norm_num [witnessParams2],
      fun _ => by norm_num [witnessParams2],
      by norm_num [witnessParams2], by norm_num [witnessParams2],
      by norm_num [witnessParams2], by norm_num [witnessParams2],
      by norm_num [witnessParams2], by norm_num [witnessParams2],
      by norm_num [witnessParams2], by norm_num [witnessParams2],
      by norm_num [witnessParams2], by norm_num [witnessParams2],
      by norm_num [witnessParams2], by norm_num [witnessParams2],
      by norm_num [witnessParams2], by norm_num [witnessParams2],
      ⟨fun i => by rw [hx02 i]; norm_num,
        by rw [Fin.sum_univ_two, hx02 0, hx02 1]; norm_num⟩⟩,
    by norm_num [witnessParams2], by norm_num [witnessParams2],
    by norm_num [witnessParams2], by norm_num [witnessParams2],
    by norm_num [witnessParams2], by norm_num [witnessParams2],
    by unfold outflowRate; norm_num [witnessParams2],
    by unfold outflowRate; norm_num [witnessParams2],
    by norm_num [witnessParams2], by norm_num [witnessParams2],
    by norm_num [witnessParams2], by norm_num [witnessParams2],
    by norm_num [witnessParams2],
    fun _ => by norm_num [witnessParams2],
    fun _ => by norm_num [witnessParams2],
    fun _ => by norm_num [witnessParams2],
    fun _ => by norm_num [witnessParams2],
    by norm_num [witnessParams2], by norm_num [witnessParams2]⟩
  have hucostVal : JointComputeFactorChoice.unitCost
      witnessParams2.q witnessParams2.a = 1 := by
    unfold JointComputeFactorChoice.unitCost
    simp [witnessParams2]
  have hlabour : InvariantDomainAndTruncation.labourOf
      witnessParams2 witnessState2 = 1 / 4 := by
    unfold InvariantDomainAndTruncation.labourOf
    rw [Fin.sum_univ_two, hμ2 0, hμ2 1]
    norm_num [witnessState2]
  have hCqty : EndogenousDateConsistency.computeQty
      witnessParams2 witnessState2 (1 / 4) = 1 := by
    unfold EndogenousDateConsistency.computeQty
      FirmOptimalComputeDemand.Cstar
      FirmOptimalComputeDemand.base
    rw [hucostVal]
    show ((1 / 4 : ℝ) * (8 * (1 : ℝ) ^ (1 / 4 : ℝ)
        * (1 / 4 : ℝ) ^ (1 - 1 / 4 - 1 / 4)) / 1)
      ^ (1 / (1 - 1 / 4 : ℝ)) = 1
    rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num, hpow]
    norm_num
  have hY : EndogenousDateConsistency.outputAt witnessParams2
      witnessState2
      EndogenousFiniteHorizonExistence.stationarySelection
      = 4 := by
    unfold EndogenousDateConsistency.outputAt
      ComputeAugmentedProduction.Y
    rw [show EndogenousFiniteHorizonExistence.stationarySelection.L = 1 / 4 from rfl, hCqty]
    show 8 * (1 : ℝ) ^ (1 / 4 : ℝ)
        * (1 / 4 : ℝ) ^ (1 - 1 / 4 - 1 / 4) * (1 : ℝ) ^ (1 / 4 : ℝ)
      = 4
    rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num, hpow]
    norm_num
  have hRgVal : EndogenousDateConsistency.goodsReturn
      witnessParams2 witnessState2 (1 / 4) = 3 / 2 := by
    unfold EndogenousDateConsistency.goodsReturn
      PartialDepreciationHouseholdSaving.grossReturn
      ComputeAugmentedProduction.rentC
    rw [hCqty]
    show 1 - 1 / 2 + (1 / 4 * 8 * (1 : ℝ) ^ (1 / 4 - 1 : ℝ)
        * (1 / 4 : ℝ) ^ (1 - 1 / 4 - 1 / 4)
        * (1 : ℝ) ^ (1 / 4 : ℝ)) = 3 / 2
    rw [show (1 : ℝ) - 1 / 4 - 1 / 4 = 1 / 2 by norm_num, hpow]
    norm_num
  have hRcVal : EndogenousDateConsistency.computeReturnOf
      witnessParams2 = 3 / 2 := by
    unfold EndogenousDateConsistency.computeReturnOf
      HouseholdPortfolioComputeEquilibrium.computeReturn
      outflowRate
    rw [hucostVal]
    norm_num [witnessParams2]
  have hfix : EndogenousFiniteHorizonExistence.stationarySelection.L
      = EndogenousLabourAndHours.labourMap witnessParams2
        witnessState2.toDynamicState
        (EndogenousDateConsistency.computeQty witnessParams2
          witnessState2
          EndogenousFiniteHorizonExistence.stationarySelection.L)
        EndogenousFiniteHorizonExistence.stationarySelection.L := by
    have hhours : ∀ i, EndogenousLabourAndHours.hoursOf
        witnessParams2 witnessState2.toDynamicState (1 / 4)
        (EndogenousDateConsistency.computeQty witnessParams2
          witnessState2 (1 / 4)) i = 1 / 4 := by
      intro i
      rw [EndogenousLabourAndHours.hoursOf_eq witnessParams2
        witnessState2.toDynamicState
        (EndogenousDateConsistency.computeQty witnessParams2
          witnessState2 (1 / 4)) (1 / 4) hV hμpos
        (by norm_num [witnessState2])
        (by rw [hCqty]; norm_num) (by norm_num) i, hx2 i, hμ2 i]
      norm_num [witnessParams2]
    show (1 / 4 : ℝ) = EndogenousLabourAndHours.labourMap
      witnessParams2 witnessState2.toDynamicState
      (EndogenousDateConsistency.computeQty witnessParams2
        witnessState2 (1 / 4)) (1 / 4)
    unfold EndogenousLabourAndHours.labourMap
    rw [Fin.sum_univ_two, hhours 0, hhours 1, hμ2 0, hμ2 1]
    norm_num
  have hid := EndogenousIncomeExpenditureSaving.savings_nonneg_identity witnessParams2
    witnessState2.toDynamicState (1 / 4)
    (EndogenousDateConsistency.computeQty witnessParams2
      witnessState2 (1 / 4))
    (EndogenousDateConsistency.goodsReturn witnessParams2
      witnessState2 (1 / 4)) hV hμpos hsimplex
    (by norm_num [witnessState2]) (by rw [hCqty]; norm_num)
    (by norm_num) hfix (by rw [hRgVal]; norm_num) (1 / 2)
  have hsavings : EndogenousIncomeExpenditureSaving.savingsAgg
      witnessParams2 witnessState2.toDynamicState (1 / 4)
      (EndogenousDateConsistency.computeQty witnessParams2
        witnessState2 (1 / 4)) (1 / 2)
      (EndogenousDateConsistency.goodsReturn witnessParams2
        witnessState2 (1 / 4)) = 0 := by
    unfold EndogenousIncomeExpenditureSaving.savingsAgg
    rw [Fin.sum_univ_two, (hid.1 0 (by norm_num)).2,
      (hid.1 1 (by norm_num)).2, hμ2 0, hμ2 1]
    unfold EndogenousIncomeExpenditureSaving.marginalSavingRate
    rw [hRgVal]
    norm_num [witnessParams2]
  have hexp : EndogenousDateConsistency.expenditureAt
      witnessParams2 witnessState2
      EndogenousFiniteHorizonExistence.stationarySelection
      = 7 / 2 := by
    have hfs := ComputeAugmentedProduction.factor_shares
      witnessParams2.A witnessParams2.α witnessParams2.γ
      witnessState2.toDynamicState.K (1 / 4)
      (EndogenousDateConsistency.computeQty witnessParams2
        witnessState2 (1 / 4))
      (by norm_num [witnessState2]) (by norm_num)
      (by rw [hCqty]; norm_num)
    have hY' : ComputeAugmentedProduction.Y witnessParams2.A
        witnessParams2.α witnessParams2.γ witnessState2.toDynamicState.K (1 / 4)
        (EndogenousDateConsistency.computeQty witnessParams2
          witnessState2 (1 / 4)) = 4 := hY
    rw [hY'] at hfs
    have hγ : witnessParams2.γ = 1 / 4 := rfl
    show EndogenousIncomeExpenditureSaving.expenditureOf
      witnessParams2 witnessState2.toDynamicState (1 / 4)
      (EndogenousDateConsistency.computeQty witnessParams2
        witnessState2 (1 / 4)) (1 / 2)
      (EndogenousDateConsistency.goodsReturn witnessParams2
        witnessState2 (1 / 4)) = 7 / 2
    have h := hid.2.2.1
    rw [hsavings] at h
    linarith [h, hfs.1, hfs.2.1, hγ]
  have hs : witnessState2
      ∈ InvariantDomainAndTruncation.InvariantStates
        witnessParams2 witnessMenu2
        EndogenousDateConsistency.witnessBounds := by
    refine ⟨by norm_num [EndogenousDateConsistency.witnessBounds,
        witnessState2],
      by norm_num [EndogenousDateConsistency.witnessBounds,
        witnessState2],
      by norm_num [EndogenousDateConsistency.witnessBounds,
        witnessState2],
      by norm_num [EndogenousDateConsistency.witnessBounds,
        witnessState2], ?_, hsimplex,
      by norm_num [EndogenousDateConsistency.witnessBounds,
        witnessState2],
      by norm_num [EndogenousDateConsistency.witnessBounds,
        witnessState2],
      by norm_num [witnessState2], by norm_num [witnessState2],
      Finset.mem_singleton_self _, Finset.mem_singleton_self _,
      ⟨by norm_num [witnessState2], by norm_num [witnessState2],
        by norm_num [witnessState2], by norm_num [witnessState2],
        by norm_num [witnessState2], by norm_num [witnessState2],
        by norm_num [witnessState2], by norm_num [witnessState2],
        by norm_num [witnessState2], by norm_num [witnessState2]⟩,
      ?_, fun _ => by norm_num [witnessParams2]⟩
    · unfold InvariantDomainAndTruncation.Adequate
      rw [hlabour]
      show EndogenousDateConsistency.computeQty witnessParams2
          witnessState2 (1 / 4)
        ≤ witnessState2.Kc
      rw [hCqty]
      norm_num [witnessState2]
    · funext t
      simp [witnessState2, RecognisedReceipts.receipts,
        RecognisedReceipts.settledDone,
        RecognisedReceipts.settledOutage, EscPrimitives.triggered,
        RightsObligations.total]
  have hfunds : FundingPortfolioAndGoodsClosure.fundsOf
      (EndogenousDateConsistency.savingsAt witnessParams2
        witnessState2
        EndogenousFiniteHorizonExistence.stationarySelection)
      EndogenousFiniteHorizonExistence.stationarySelection.retained = 1 := by
    unfold FundingPortfolioAndGoodsClosure.fundsOf
      EndogenousDateConsistency.savingsAt
    rw [show EndogenousFiniteHorizonExistence.stationarySelection.L = 1 / 4 from rfl,
      show EndogenousFiniteHorizonExistence.stationarySelection.D = 1 / 2 from rfl, hsavings]
    norm_num [EndogenousFiniteHorizonExistence.stationarySelection]
  have hr : EndogenousDateConsistency.DerivedRegime
      witnessParams2 EndogenousDateConsistency.witnessBounds
      witnessState2
      EndogenousFiniteHorizonExistence.stationarySelection := by
    refine ⟨hμpos,
      by rw [Fin.sum_univ_two, hμ2 0, hμ2 1]; norm_num,
      by norm_num [witnessParams2],
      by norm_num [witnessParams2], by rw [hucostVal]; norm_num,
      by norm_num [EndogenousFiniteHorizonExistence.stationarySelection], by
        show (1 / 4 : ℝ)
          = ∑ i, witnessParams2.μ i * witnessState2.ℓ i
        rw [Fin.sum_univ_two, hμ2 0, hμ2 1]
        norm_num [witnessState2],
      hfix,
      by norm_num [EndogenousFiniteHorizonExistence.stationarySelection], ?_, ?_, ?_,
      by norm_num [witnessParams2,
        EndogenousDateConsistency.witnessBounds,
        EndogenousFiniteHorizonExistence.stationarySelection],
      by norm_num [EndogenousFiniteHorizonExistence.stationarySelection], ?_,
      by norm_num [EndogenousFiniteHorizonExistence.stationarySelection], Or.inl rfl, ?_, ?_⟩
    · rw [hexp, hY]
      norm_num [witnessParams2]
    · show EndogenousFiniteHorizonExistence.stationarySelection.alloc
        = FundingPortfolioAndGoodsClosure.allocRequired
          witnessParams2.θ
          (EndogenousDateConsistency.outputAt witnessParams2
            witnessState2
            EndogenousFiniteHorizonExistence.stationarySelection)
          (EndogenousDateConsistency.expenditureAt
            witnessParams2 witnessState2
            EndogenousFiniteHorizonExistence.stationarySelection)
          (GoodsComputeResourceConstraint.resourceCostOf
            witnessParams2.q witnessParams2.a
            (EndogenousDateConsistency.computeQty witnessParams2
              witnessState2
              EndogenousFiniteHorizonExistence.stationarySelection.L))
      rw [hY, hexp, show EndogenousFiniteHorizonExistence.stationarySelection.L = 1 / 4 from rfl, hCqty]
      unfold FundingPortfolioAndGoodsClosure.allocRequired
        GoodsComputeResourceConstraint.resourceCostOf
      rw [hucostVal]
      norm_num [witnessParams2,
        EndogenousFiniteHorizonExistence.stationarySelection]
    · show EndogenousFiniteHorizonExistence.stationarySelection.alloc
        ∈ HouseholdBestResponseCorrespondence.portfolioBR
          (EndogenousDateConsistency.goodsReturn witnessParams2
            witnessState2
            EndogenousFiniteHorizonExistence.stationarySelection.L)
          (EndogenousDateConsistency.computeReturnOf
            witnessParams2)
          (FundingPortfolioAndGoodsClosure.fundsOf
            (EndogenousDateConsistency.savingsAt witnessParams2
              witnessState2
              EndogenousFiniteHorizonExistence.stationarySelection)
            EndogenousFiniteHorizonExistence.stationarySelection.retained)
      rw [show EndogenousFiniteHorizonExistence.stationarySelection.L = 1 / 4 from rfl, hRgVal,
        hRcVal, hfunds,
        (HouseholdBestResponseCorrespondence.portfolioBR_interval
          (Rg := (3 / 2 : ℝ)) (Rc := (3 / 2 : ℝ)) (F := (1 : ℝ))
          (by norm_num)).2.2.1 rfl]
      exact ⟨by norm_num [EndogenousFiniteHorizonExistence.stationarySelection],
        by norm_num [EndogenousFiniteHorizonExistence.stationarySelection]⟩
    · show FundingPortfolioAndGoodsClosure.invCOf
          witnessParams2.ph
          (FundingPortfolioAndGoodsClosure.fundsOf
            (EndogenousDateConsistency.savingsAt witnessParams2
              witnessState2
              EndogenousFiniteHorizonExistence.stationarySelection)
            EndogenousFiniteHorizonExistence.stationarySelection.retained)
          EndogenousFiniteHorizonExistence.stationarySelection.alloc
        ≤ outflowRate witnessParams2
          * EndogenousDateConsistency.witnessBounds.Kcmax
      rw [hfunds]
      unfold FundingPortfolioAndGoodsClosure.invCOf outflowRate
      norm_num [witnessParams2,
        EndogenousDateConsistency.witnessBounds,
        EndogenousFiniteHorizonExistence.stationarySelection]
    · show (∑ j, EndogenousFiniteHorizonExistence.stationarySelection.x j)
        = EndogenousDateConsistency.computeQty witnessParams2
          witnessState2
          EndogenousFiniteHorizonExistence.stationarySelection.L
      rw [show EndogenousFiniteHorizonExistence.stationarySelection.L = 1 / 4 from rfl, hCqty]
      simp [EndogenousFiniteHorizonExistence.stationarySelection]
    · show EndogenousFiniteHorizonExistence.stationarySelection.x
        ∈ OperatorBestResponseCorrespondence.supplyBR
          witnessParams2.q (fun _ => witnessParams2.a)
          (OperatorSupplyAttainability.capOf
            witnessState2.toDynamicState)
          (JointComputeFactorChoice.unitCost witnessParams2.q
            witnessParams2.a)
      rw [hucostVal,
        OperatorBestResponseCorrespondence.supplyBR_characterisation]
      refine ⟨fun j => ⟨by norm_num
          [EndogenousFiniteHorizonExistence.stationarySelection], ?_⟩,
        fun j => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
      · unfold OperatorSupplyAttainability.capOf
        norm_num [witnessState2,
          EndogenousFiniteHorizonExistence.stationarySelection]
      · exfalso
        unfold HeterogeneousComputeOperators.unitCostOp at hlt
        rw [show JointComputeFactorChoice.unitCost
            witnessParams2.q
            ((fun _ => witnessParams2.a) j) = 1 from hucostVal]
          at hlt
        exact lt_irrefl 1 hlt
      · exfalso
        unfold HeterogeneousComputeOperators.unitCostOp at hgt
        rw [show JointComputeFactorChoice.unitCost
            witnessParams2.q
            ((fun _ => witnessParams2.a) j) = 1 from hucostVal]
          at hgt
        exact lt_irrefl 1 hgt
  have hstep : EndogenousFiniteHorizonExistence.Step'
      witnessParams2
      EndogenousFiniteHorizonExistence.stationarySelection
      witnessState2 witnessState2 := by
    refine ⟨⟨by
        show (∑ i, witnessParams2.μ i * witnessState2.ℓ i)
          = EndogenousFiniteHorizonExistence.stationarySelection.L
        rw [Fin.sum_univ_two, hμ2 0, hμ2 1]
        norm_num [witnessState2,
          EndogenousFiniteHorizonExistence.stationarySelection],
      by norm_num [witnessParams2, witnessState2,
        EndogenousFiniteHorizonExistence.stationarySelection],
      ?_, ?_, Or.inl rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩,
      0, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        fun _ => 1, [], witnessState2.stocks.dispute⟩, ?_⟩
    · show witnessState2.Kc
        = (1 - outflowRate witnessParams2) * witnessState2.Kc
          + FundingPortfolioAndGoodsClosure.invCOf
            witnessParams2.ph
            (FundingPortfolioAndGoodsClosure.fundsOf
              (EndogenousDateConsistency.savingsAt witnessParams2
                witnessState2
                EndogenousFiniteHorizonExistence.stationarySelection)
              EndogenousFiniteHorizonExistence.stationarySelection.retained)
            EndogenousFiniteHorizonExistence.stationarySelection.alloc
      rw [hfunds]
      unfold FundingPortfolioAndGoodsClosure.invCOf outflowRate
      norm_num [witnessParams2, witnessState2,
        EndogenousFiniteHorizonExistence.stationarySelection]
    · show witnessState2.x
        = ConstrainedShares.stepK
          EndogenousFiniteHorizonExistence.stationarySelection.γi
          EndogenousFiniteHorizonExistence.stationarySelection.lamUsed witnessParams2.κ
          witnessState2.x
      funext i
      rw [hx2 i]
      simp only [ConstrainedShares.stepK,
        ConstrainedShares.saveStep, VotedOwnership.issue]
      rw [hx2 i, Fin.sum_univ_two, hx2 0, hx2 1]
      norm_num [witnessParams2,
        EndogenousFiniteHorizonExistence.stationarySelection]
    · simp [ESCBookBudgetDynamics.stepStocks,
        ESCBookBudgetDynamics.netOf,
        ESCBookBudgetDynamics.budgetLinesOf, witnessState2]
  let st2 : StationaryIntegratedPath.StationaryIntegrated (P := Unit)
      witnessParams2 witnessMenu2
      EndogenousDateConsistency.witnessBounds :=
    ⟨witnessState2,
      EndogenousFiniteHorizonExistence.stationarySelection,
      hs, hr, hstep⟩
  have hδ0 : 0 < witnessParams2.δ := hV.toValid.hδ
  have hδ1 : witnessParams2.δ < 1 := hV.toValid.hδ1
  have hKstar : st2.sStar.K = 1 := rfl
  let B2 : IntegratedConvergence.Basin (P := Unit) witnessParams2
      witnessMenu2 EndogenousDateConsistency.witnessBounds
      st2 :=
    { state := fun _ => st2.sStar
      sel := fun _ => st2.sel
      alloc := fun _ => witnessParams2.δ
      q := 1 - witnessParams2.δ
      inDomain := fun _ => st2.inDomain
      regime := fun _ => st2.regime
      step := fun _ => st2.step_self
      reduced := by
        intro t
        show st2.sStar.K
          = (1 - witnessParams2.δ) * st2.sStar.K
            + witnessParams2.δ
        rw [hKstar]
        ring
      alloc_fix := by rw [hKstar]; ring
      map_mono := by
        intro a b' _ hab
        show (1 - witnessParams2.δ) * a + witnessParams2.δ
          ≤ (1 - witnessParams2.δ) * b' + witnessParams2.δ
        have h1 : (0 : ℝ) ≤ 1 - witnessParams2.δ := by linarith
        linarith [mul_le_mul_of_nonneg_left hab h1]
      map_up := by
        intro K hKpos hKlt
        rw [hKstar] at hKlt
        show K < (1 - witnessParams2.δ) * K + witnessParams2.δ
        nlinarith [mul_pos hδ0 (sub_pos.mpr hKlt)]
      map_down := by
        intro K hKgt
        rw [hKstar] at hKgt
        show (1 - witnessParams2.δ) * K + witnessParams2.δ < K
        nlinarith [mul_pos hδ0 (sub_pos.mpr hKgt)]
      map_cont := by
        intro K _
        show ContinuousAt
          (fun K : ℝ => (1 - witnessParams2.δ) * K
            + witnessParams2.δ) K
        exact (continuousAt_const.mul continuousAt_id).add
          continuousAt_const
      map_contract := by
        intro K _
        show |(1 - witnessParams2.δ) * K + witnessParams2.δ
            - st2.sStar.K|
          ≤ (1 - witnessParams2.δ) * |K - st2.sStar.K|
        rw [hKstar, show (1 - witnessParams2.δ) * K
            + witnessParams2.δ - 1
            = (1 - witnessParams2.δ) * (K - 1) by ring, abs_mul,
          abs_of_nonneg (by linarith :
            (0 : ℝ) ≤ 1 - witnessParams2.δ)]
      Kstar_pos := by rw [hKstar]; norm_num
      K_pos := fun _ => by rw [hKstar]; norm_num
      q_nonneg := by linarith
      q_lt_one := by linarith
      kc_gap := fun _ => by simp
      x_gap := fun _ _ => by simp
      ell_gap := fun _ _ => by simp
      serv_gap := fun _ _ => by simp
      cash_gap := fun _ => by simp
      reserve_gap := fun _ => by simp
      labour_gap := fun _ => by simp
      constitution_eventually := ⟨0, fun _ _ => rfl⟩
      access_eventually := ⟨0, fun _ _ => rfl⟩ }
  refine ⟨⟨witnessParams2, witnessMenu2,
      EndogenousDateConsistency.witnessBounds, hV,
      by norm_num [EndogenousDateConsistency.witnessBounds],
      by norm_num [EndogenousDateConsistency.witnessBounds],
      st2, B2⟩,
    rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
    rfl, rfl, rfl, rfl, hV, hs, hr, hstep⟩

#print axioms FinalCapstone.infinite_assumptions_witness2


namespace StochasticTwoAgentWitness

open DynamicComputeEquilibriumState
open EndogenousDateConsistency

/-- Two-state, two-agent dated economy: the Stage 1278 witness agent
duplicated, so each agent is identical to the witness household. -/
def economy2 : StochasticFiniteCRRA.Economy (Fin 2) (Fin 2) where
  P := fun _ _ => 1 / 2
  hP := ⟨fun _ _ => by norm_num, fun s => by
    rw [Fin.sum_univ_two]; norm_num⟩
  σ := fun _ => 2
  θ := fun _ => 1 / 4
  ω := fun _ _ => 2
  U := fun _ => StochasticFiniteCRRA.crraUtility 2 (fun _ => 1 / 2)
  M := 5
  qmin := 1 / 4

/-- Validity of the duplicated economy, field by field as in
`StochasticFiniteCRRA.crra_witness`; no field depends on the agent
index, so duplication changes nothing. -/
theorem economy2_valid : StochasticFiniteCRRA.Valid economy2 :=
  { hσ := fun _ => by show (0 : ℝ) < 2; norm_num
    hθ0 := fun _ => by show (0 : ℝ) < 1 / 4; norm_num
    hθ1 := fun _ => by show (1 : ℝ) / 4 < 1; norm_num
    hω := fun _ _ => by show (0 : ℝ) < 2; norm_num
    hM := by show (0 : ℝ) ≤ 5; norm_num
    hqmin := by show (0 : ℝ) < 1 / 4; norm_num
    hUcont := fun _ =>
      StochasticFiniteCRRA.crraUtility_continuous 2 (fun _ => 1 / 2)
    hUq := fun _ q =>
      StochasticFiniteCRRA.crraUtility_quasiconcaveOn_budget
        (σ := 2) (w := fun _ => 1 / 2) (by norm_num)
        (fun _ => by norm_num) 5 (fun _ => 2) q }

/-- Duplicated stationary parameters over two agents. Positional, in
the `witnessParams` order: `⟨μ, φ, m, κ, i0, A, α, δ, s, lam, g, K0,
x0⟩` then `γ, δw, δr, δo, θ, σ, uc, ph, βi, q, a, lo`. -/
def par2 : ComputeEquilibriumParams (Fin 2) (Fin 1) (Fin 1) :=
  ⟨⟨![(1 / 2 : ℝ), 1 / 2], fun _ => 2, fun _ => 0, fun _ => 1 / 2, 0,
      8, 1 / 4, 1 / 2, 1 / 2, 0, 0, 1, ![(1 / 2 : ℝ), 1 / 2]⟩,
    1 / 4, 1 / 2, 0, 0, 2 / 7, 2, 1, 1, fun _ => 1 / 2, fun _ => 1,
    fun _ => 1, 0⟩

/-- Duplicated governance menu: singleton constitution and access
regime (access sets now over `Fin 2`), identity agendas, zero payoff
channels, as in `witnessMenu`. -/
def menu2 :
    GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 2) :=
  ⟨{⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩}, {⟨∅, ∅, 1 / 2, 0⟩},
    id, id, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- Domain bounds, unchanged from `witnessBounds`:
`Kmin = 1`, `Kmax = 4`, `Kcmin = 1`, `Kcmax = 2`, zero cash/reserve
floors. -/
def bounds : InvariantDomainAndTruncation.DomainBounds :=
  ⟨1, 4, 1, 2, 0, 0⟩

/-- Duplicated stationary state: unit goods and compute stocks,
shares `![1 / 2, 1 / 2]`, hours `1 / 4` per agent, zero
budget/book/dated stocks at the menu constitution and access
regime, as in `witnessState`. -/
def state2 :
    ESCBookBudgetDynamics.EndogenousState (Fin 2) Unit (Fin 1) :=
  ⟨⟨1, 1, ![(1 / 2 : ℝ), 1 / 2], fun _ => 1 / 4,
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        0, 0⟩,
      ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩,
      ⟨∅, ∅, 1 / 2, 0⟩,
      ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩⟩,
    ⟨0, 0, 0, 0, fun _ => 1, [], DisputeFinality.init⟩⟩

/-- Stationary selection: labour `1 / 4`, distribution `1 / 2`,
allocation `1 / 2`, operator fill `1`, no issuance, retained cash
`1`. Positional, in the `DerivedSelection` order
`L, D, alloc, x, γi, lamUsed, retained`. -/
def sel : DerivedSelection (Fin 1) :=
  ⟨1 / 4, 1 / 2, 1 / 2, fun _ => 1, 0, 0, 1⟩

/-- Derived selection constant across the two states. -/
def sd2 : StochasticContextFromChoices.StochasticDerivedSelection
    (Fin 2) (Fin 2) Unit (Fin 1) :=
  ⟨fun _ => state2, fun _ => sel⟩

/-- **Two-agent capstone assumptions from the three sibling legs.**
Given parameter validity, domain membership and the derived regime
at the duplicated stationary instance (named hypotheses, supplied
by the sibling block), every remaining field of
`StochasticCapstone.Assumptions (Fin 2) (Fin 2) (Fin 1) (Fin 1) Unit
(Fin 2) (Fin 2)` is evaluated here: dated duplicated economies with
validity proved above, uniform bound `B = 5` rechecked
(`M = 5 ≤ 5`, `ω = 2 ≤ 5` for both agents), positive floors from
`bounds`, per-state domain/regime legs by constancy of `sd2`, and
the Stage 1281 witness grid data. The capstone conclusions are then
read back as in `StochasticCapstone.capstone_witness`, with the
infinite-horizon excess bound now carrying `Fintype.card (Fin 2)`. -/
theorem assumptions_two_agent
    (hVpar : ParamsValid par2)
    (hstate : state2
      ∈ InvariantDomainAndTruncation.InvariantStates par2 menu2
        bounds)
    (hregime : DerivedRegime par2 bounds state2 sel) :
    ∃ A : StochasticCapstone.Assumptions (Fin 2) (Fin 2) (Fin 1)
        (Fin 1) Unit (Fin 2) (Fin 2),
      A.B = 5
        ∧ (∀ t : ℕ, (A.E t).qmin = 1 / 4 ∧ (A.E t).M = 5
            ∧ ∀ i : Fin 2, (A.E t).σ i = 2 ∧ (A.E t).θ i = 1 / 4
              ∧ ∀ s : Fin 2, (A.E t).ω i s = 2)
        ∧ A.par = par2 ∧ A.menu = menu2 ∧ A.b = bounds
        ∧ A.sd = sd2
        ∧ StochasticContextFromChoices.PathwiseConsistent A.par A.b
            A.sd
        ∧ (∃ eq : StochasticCRRAInfinite.InfiniteEquilibrium A.E,
            (∀ (t : ℕ) (s : Fin 2), 0 ≤ eq.q t s ∧ eq.q t s ≤ 1)
              ∧ ∀ (t : ℕ) (s : Fin 2),
                |eq.x t s| ≤ 2 * (Fintype.card (Fin 2) : ℝ) * A.B)
        ∧ (∃ μ : Fin 2 × Fin 2 → ℝ, MarkovStationary.Law μ
            ∧ InvariantLaws.Stationary
                (ComputeCapitalInvariantLaw.gridKernel A.tech
                  A.policy A.grid) μ
            ∧ ∀ B' : ℝ, (∀ g : Fin 2, |A.grid.point g| ≤ B') →
                |∑ a : Fin 2 × Fin 2, μ a * A.grid.point a.2| ≤ B')
        ∧ CaptureConcentration.herf
            StochasticOwnershipLimit.luckStart = 1 / 2 := by
  set A : StochasticCapstone.Assumptions (Fin 2) (Fin 2) (Fin 1)
      (Fin 1) Unit (Fin 2) (Fin 2) :=
    { E := fun _ => economy2
      hV := fun _ => economy2_valid
      B := 5
      hB := fun _ => ⟨by show (5 : ℝ) ≤ 5; norm_num,
        fun _ _ => by show (2 : ℝ) ≤ 5; norm_num⟩
      par := par2
      Vpar := hVpar
      menu := menu2
      b := bounds
      sd := sd2
      hs := fun _ => hstate
      hbK := by show (0 : ℝ) < 1; norm_num
      hbKc := by show (0 : ℝ) ≤ 1; norm_num
      hr := fun _ => hregime
      tech := ComputeCapitalInvariantLaw.witnessTech
      policy := ComputeCapitalInvariantLaw.witnessPolicy
      grid := ComputeCapitalInvariantLaw.witnessGrid } with hA
  obtain ⟨-, hctx, hinf, hgrid, hluck, -, -, -⟩ :=
    StochasticCapstone.stochastic_crra_capstone A
  refine ⟨A, rfl, fun t => ⟨rfl, rfl, fun i => ⟨rfl, rfl,
      fun s => rfl⟩⟩, rfl, rfl, rfl, rfl, hctx.2.1, hinf, hgrid,
    hluck.1⟩

#print axioms FinalCapstone.StochasticTwoAgentWitness.assumptions_two_agent

end StochasticTwoAgentWitness

/-- Two-holder status-quo constitution: the Stage 1270 witness
constitution unchanged. Ordinary quota `1 / 2` is kept, not lowered:
at equal shares `![1 / 2, 1 / 2]` strict decisiveness at quota
`1 / 2` requires weight above `1 / 2` of total weight `1`, so no
singleton is decisive and the unique decisive coalition is the full
pair. Adoption therefore needs both holders, and both strictly
prefer the challenger through the distribution channel below. -/
def gov2C0 : ComputeConstitutionalAmendments.Constitution :=
  ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩

#print axioms FinalCapstone.gov2C0

/-- Two-holder challenger constitution: identical ranges, version
one. The distribution channel reads the version, so each holder's
payoff rises from `(1 / 2) * 0` to `(1 / 2) * 1` at equal shares. -/
def gov2C1 : ComputeConstitutionalAmendments.Constitution :=
  ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 1⟩

#print axioms FinalCapstone.gov2C1

/-- The challenger differs from the status quo, by version. -/
theorem gov2C1_ne_gov2C0 : gov2C1 ≠ gov2C0 := by
  intro h
  have hv := congrArg
    ComputeConstitutionalAmendments.Constitution.version h
  norm_num [gov2C0, gov2C1] at hv

#print axioms FinalCapstone.gov2C1_ne_gov2C0

/-- Two-holder access regime: the Stage 1270 witness regime over
`Fin 2`. -/
def gov2R0 :
    ComputeParticipationAccessGovernance.AccessRegime (Fin 2) :=
  ⟨∅, ∅, 1 / 2, 0⟩

#print axioms FinalCapstone.gov2R0

open Classical in
/-- Two-holder two-constitution menu: agenda proposes the
challenger against the status quo and itself thereafter, access
agenda is the identity, distribution channel is the constitution
version, audit and access channels are zero. The sibling block's
`menu2` is assumed equal to this menu. -/
def gov2Menu :
    GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 2) where
  constitutions := {gov2C0, gov2C1}
  accessRegimes := {gov2R0}
  agenda := fun c => if c = gov2C0 then gov2C1 else c
  agendaAccess := id
  distribution := fun c => c.version
  auditIncidence := fun _ => 0
  accessValue := fun _ => 0

#print axioms FinalCapstone.gov2Menu

/-- Two-holder governance game at the supplied menu: majority rule
(quota `1 / 2`, kept as in `gov2C0`), equal supplied shares,
zero discount, horizon two. The supplied share interface is
irrelevant to compatibility — the realised game replaces it by the
path shares — and is set to the equal split. -/
def gov2Game
    (menu2 : GovernanceFeedbackAndAmendment.GovernanceMenu
      (Fin 2)) :
    AmendmentBackwardInduction.GovernanceGame (Fin 2) where
  menu := menu2
  rule := VotingRulesOnMenu.majorityRule
  shares := fun _ => ![1 / 2, 1 / 2]
  discount := 0
  horizon := 2

#print axioms FinalCapstone.gov2Game

/-- The full pair is decisive at equal shares and quota `1 / 2`:
total weight `1`, coalition weight `1`, and `1 / 2 * 1 < 1`.
No singleton is decisive, since `1 / 2` is not above `1 / 2`;
adoption at this quota is a both-holders event. -/
theorem gov2_decisive_univ :
    VotingPower.Decisive (fun _ : Fin 2 => (1 / 2 : ℝ)) (1 / 2)
      Finset.univ := by
  unfold VotingPower.Decisive VotingPower.weight
  rw [Fin.sum_univ_two]
  norm_num

#print axioms FinalCapstone.gov2_decisive_univ

omit [Fintype J] [DecidableEq J] [Nonempty J] in
/-- **Adoption computation at equal shares.** For any game with
the two-holder menu, majority rule and zero discount, evaluated
at a path whose date-`t` shares are `![1 / 2, 1 / 2]`, the
backward-induction successor adopts the challenger against the
status quo and keeps it thereafter, access unchanged. The
decisive coalition is the full pair — the only coalition above
quota `1 / 2` at equal weights — and both members strictly
prefer the challenger through the distribution channel, payoff
`1 / 2` against `0` each. No constitution or access regime beats
itself, so the challenger rests once adopted. -/
theorem gov2Successor
    (game : AmendmentBackwardInduction.GovernanceGame (Fin 2))
    (state : ℕ → ESCBookBudgetDynamics.EndogenousState (Fin 2)
      P J)
    (t k : ℕ) (hmenu : game.menu = gov2Menu)
    (hrule : game.rule = VotingRulesOnMenu.majorityRule)
    (hdisc : game.discount = 0)
    (hx : (state t).x = ![1 / 2, 1 / 2]) :
    AmendmentBackwardInduction.govSuccessor
        (GovernedEconomyFinite.realisedGame game state) t k
        gov2C0 gov2R0 = (gov2C1, gov2R0) ∧
      AmendmentBackwardInduction.govSuccessor
        (GovernedEconomyFinite.realisedGame game state) t k
        gov2C1 gov2R0 = (gov2C1, gov2R0) := by
  have hx' : (state t).x = fun _ => 1 / 2 := by
    rw [hx]
    funext i
    fin_cases i <;> simp
  have hpay : ∀ (c' : ComputeConstitutionalAmendments.Constitution)
      (r' : ComputeParticipationAccessGovernance.AccessRegime
        (Fin 2)) (i : Fin 2),
      AmendmentBackwardInduction.continuationPayoff
          (GovernedEconomyFinite.realisedGame game state) t k
          c' r' i
        = 1 / 2 * c'.version := by
    intro c' r' i
    unfold AmendmentBackwardInduction.continuationPayoff
      GovernanceFeedbackAndAmendment.amendmentPayoff
    simp [GovernedEconomyFinite.realisedGame, hmenu, hx', gov2Menu,
      hdisc]
  have hempty : ¬ VotingPower.Decisive
      (fun _ : Fin 2 => (1 / 2 : ℝ)) (1 / 2) ∅ := by
    unfold VotingPower.Decisive VotingPower.weight
    rw [Finset.sum_empty, Fin.sum_univ_two]
    norm_num
  have hbeats : VotingRulesOnMenu.Beats
      VotingRulesOnMenu.majorityRule
      (fun c' i =>
        AmendmentBackwardInduction.continuationPayoff
          (GovernedEconomyFinite.realisedGame game state) t k
          c' gov2R0 i)
      ((GovernedEconomyFinite.realisedGame game state).shares t)
      gov2C1 gov2C0 := by
    refine ⟨Finset.univ, ?_, fun i _ => ?_⟩
    · show VotingPower.Decisive
        (VotingRulesOnMenu.majorityRule.weights
          ((GovernedEconomyFinite.realisedGame game state).shares
            t))
        VotingRulesOnMenu.majorityRule.quota Finset.univ
      simp only [GovernedEconomyFinite.realisedGame, hx']
      exact gov2_decisive_univ
    · show AmendmentBackwardInduction.continuationPayoff
            (GovernedEconomyFinite.realisedGame game state) t k
            gov2C0 gov2R0 i
          < AmendmentBackwardInduction.continuationPayoff
            (GovernedEconomyFinite.realisedGame game state) t k
            gov2C1 gov2R0 i
      rw [hpay gov2C0 gov2R0 i, hpay gov2C1 gov2R0 i]
      norm_num [gov2C0, gov2C1]
  have hnoBeats : ¬ VotingRulesOnMenu.Beats
      VotingRulesOnMenu.majorityRule
      (fun c' i =>
        AmendmentBackwardInduction.continuationPayoff
          (GovernedEconomyFinite.realisedGame game state) t k
          c' gov2R0 i)
      ((GovernedEconomyFinite.realisedGame game state).shares t)
      gov2C1 gov2C1 := by
    rintro ⟨S, hdecS, hlt⟩
    have hne : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [GovernedEconomyFinite.realisedGame, hx'] at hdecS
      exact hempty hdecS
    obtain ⟨i, hi⟩ := hne
    exact lt_irrefl _ (hlt i hi)
  have hnoAccess : ∀ c :
        ComputeConstitutionalAmendments.Constitution,
      ¬ AmendmentBackwardInduction.AccessBeats
        VotingRulesOnMenu.majorityRule
        (fun r' i =>
          AmendmentBackwardInduction.continuationPayoff
            (GovernedEconomyFinite.realisedGame game state) t k
            c r' i)
        ((GovernedEconomyFinite.realisedGame game state).shares t)
        gov2R0 gov2R0 := by
    intro c hacc
    obtain ⟨S, hdecS, hlt⟩ := hacc
    have hne : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp only [GovernedEconomyFinite.realisedGame, hx'] at hdecS
      exact hempty hdecS
    obtain ⟨i, hi⟩ := hne
    exact lt_irrefl _ (hlt i hi)
  constructor
  · apply Prod.ext
    · show (AmendmentBackwardInduction.adoptStep
          (GovernedEconomyFinite.realisedGame game state)
          (AmendmentBackwardInduction.continuationPayoff
            (GovernedEconomyFinite.realisedGame game state) t k)
          ((GovernedEconomyFinite.realisedGame game state).shares
            t) gov2C0 gov2R0).1
        = gov2C1
      have hag0 : (GovernedEconomyFinite.realisedGame game
            state).menu.agenda gov2C0 = gov2C1 := by
        simp [GovernedEconomyFinite.realisedGame, hmenu, gov2Menu]
      have hcond : (GovernedEconomyFinite.realisedGame game
              state).menu.agenda gov2C0
            ∈ (GovernedEconomyFinite.realisedGame game
              state).menu.constitutions ∧
          VotingRulesOnMenu.Beats
            (GovernedEconomyFinite.realisedGame game state).rule
            (fun c' i =>
              AmendmentBackwardInduction.continuationPayoff
                (GovernedEconomyFinite.realisedGame game state) t k
                c' gov2R0 i)
            ((GovernedEconomyFinite.realisedGame game state).shares
              t)
            ((GovernedEconomyFinite.realisedGame game
              state).menu.agenda gov2C0) gov2C0 := by
        refine ⟨by simp [GovernedEconomyFinite.realisedGame, hmenu,
          gov2Menu], ?_⟩
        rw [hag0, show (GovernedEconomyFinite.realisedGame game
            state).rule
            = VotingRulesOnMenu.majorityRule from hrule]
        exact hbeats
      unfold AmendmentBackwardInduction.adoptStep
      dsimp only
      rw [ite_eq_left hcond]
      exact hag0
    · show (AmendmentBackwardInduction.adoptStep
          (GovernedEconomyFinite.realisedGame game state)
          (AmendmentBackwardInduction.continuationPayoff
            (GovernedEconomyFinite.realisedGame game state) t k)
          ((GovernedEconomyFinite.realisedGame game state).shares
            t) gov2C0 gov2R0).2
        = gov2R0
      have hagR : (GovernedEconomyFinite.realisedGame game
            state).menu.agendaAccess gov2R0 = gov2R0 := by
        simp [GovernedEconomyFinite.realisedGame, hmenu, gov2Menu]
      have hcond : ¬ ((GovernedEconomyFinite.realisedGame game
              state).menu.agendaAccess gov2R0
            ∈ (GovernedEconomyFinite.realisedGame game
              state).menu.accessRegimes ∧
          AmendmentBackwardInduction.AccessBeats
            (GovernedEconomyFinite.realisedGame game state).rule
            (fun r' i =>
              AmendmentBackwardInduction.continuationPayoff
                (GovernedEconomyFinite.realisedGame game state) t k
                gov2C0 r' i)
            ((GovernedEconomyFinite.realisedGame game state).shares
              t)
            ((GovernedEconomyFinite.realisedGame game
              state).menu.agendaAccess gov2R0) gov2R0) := by
        rintro ⟨-, hacc⟩
        rw [hagR, show (GovernedEconomyFinite.realisedGame game
            state).rule
            = VotingRulesOnMenu.majorityRule from hrule] at hacc
        exact hnoAccess gov2C0 hacc
      unfold AmendmentBackwardInduction.adoptStep
      dsimp only
      rw [ite_eq_right hcond]
  · apply Prod.ext
    · show (AmendmentBackwardInduction.adoptStep
          (GovernedEconomyFinite.realisedGame game state)
          (AmendmentBackwardInduction.continuationPayoff
            (GovernedEconomyFinite.realisedGame game state) t k)
          ((GovernedEconomyFinite.realisedGame game state).shares
            t) gov2C1 gov2R0).1
        = gov2C1
      have hag : (GovernedEconomyFinite.realisedGame game
            state).menu.agenda gov2C1 = gov2C1 := by
        simp [GovernedEconomyFinite.realisedGame, hmenu, gov2Menu,
          gov2C1_ne_gov2C0]
      have hcond : ¬ ((GovernedEconomyFinite.realisedGame game
              state).menu.agenda gov2C1
            ∈ (GovernedEconomyFinite.realisedGame game
              state).menu.constitutions ∧
          VotingRulesOnMenu.Beats
            (GovernedEconomyFinite.realisedGame game state).rule
            (fun c' i =>
              AmendmentBackwardInduction.continuationPayoff
                (GovernedEconomyFinite.realisedGame game state) t k
                c' gov2R0 i)
            ((GovernedEconomyFinite.realisedGame game state).shares
              t)
            ((GovernedEconomyFinite.realisedGame game
              state).menu.agenda gov2C1) gov2C1) := by
        rintro ⟨-, hbeats'⟩
        rw [hag, show (GovernedEconomyFinite.realisedGame game
            state).rule
            = VotingRulesOnMenu.majorityRule from hrule] at hbeats'
        exact hnoBeats hbeats'
      unfold AmendmentBackwardInduction.adoptStep
      dsimp only
      rw [ite_eq_right hcond]
    · show (AmendmentBackwardInduction.adoptStep
          (GovernedEconomyFinite.realisedGame game state)
          (AmendmentBackwardInduction.continuationPayoff
            (GovernedEconomyFinite.realisedGame game state) t k)
          ((GovernedEconomyFinite.realisedGame game state).shares
            t) gov2C1 gov2R0).2
        = gov2R0
      have hagR : (GovernedEconomyFinite.realisedGame game
            state).menu.agendaAccess gov2R0 = gov2R0 := by
        simp [GovernedEconomyFinite.realisedGame, hmenu, gov2Menu]
      have hcond : ¬ ((GovernedEconomyFinite.realisedGame game
              state).menu.agendaAccess gov2R0
            ∈ (GovernedEconomyFinite.realisedGame game
              state).menu.accessRegimes ∧
          AmendmentBackwardInduction.AccessBeats
            (GovernedEconomyFinite.realisedGame game state).rule
            (fun r' i =>
              AmendmentBackwardInduction.continuationPayoff
                (GovernedEconomyFinite.realisedGame game state) t k
                gov2C1 r' i)
            ((GovernedEconomyFinite.realisedGame game state).shares
              t)
            ((GovernedEconomyFinite.realisedGame game
              state).menu.agendaAccess gov2R0) gov2R0) := by
        rintro ⟨-, hacc⟩
        rw [hagR, show (GovernedEconomyFinite.realisedGame game
            state).rule
            = VotingRulesOnMenu.majorityRule from hrule] at hacc
        exact hnoAccess gov2C1 hacc
      unfold AmendmentBackwardInduction.adoptStep
      dsimp only
      rw [ite_eq_right hcond]

#print axioms FinalCapstone.gov2Successor

/-- The challenger state over a supplied two-holder state: every
field of the supplied state, constitution replaced by `gov2C1`.
All projections except `constitution` are definitionally those of
the supplied state, which is what lets the domain, regime and
step legs transfer below. -/
def gov2ChallengerState
    (s : ESCBookBudgetDynamics.EndogenousState (Fin 2) P J) :
    ESCBookBudgetDynamics.EndogenousState (Fin 2) P J :=
  ⟨⟨s.K, s.Kc, s.x, s.ℓ, s.budget, gov2C1, s.access, s.book⟩,
    s.stocks⟩

#print axioms FinalCapstone.gov2ChallengerState

omit [DecidableEq J] in
/-- **Governed compatibility at two holders.** From the sibling
block's supplied two-holder economy — parameters `par2` with
validity, menu `menu2` equal to the two-constitution menu above,
bounds, state `state2` at equal shares `![1 / 2, 1 / 2]` under
the status-quo constitution and witness access regime, selection
`sel2`, invariant-domain membership, derived regime, and the
derived self-step — the constructed game `gov2Game menu2` and
initial state `state2` satisfy `GovernedCompatibility`: the path
steps from `state2` to its challenger state at date `0`, the
challenger being adopted by the full pair through the
distribution channel at the unchanged quota `1 / 2`, and rests
there at date `1`. The constitution leg actually moves:
`gov2C1 ≠ gov2C0`, and the date-`0` backward-induction successor
of the initial governance pair is the challenger pair. Validity
is part of the supplied interface; compatibility itself does not
consume it. -/
theorem governed_compatibility_fin2
    (par2 : DynamicComputeEquilibriumState.ComputeEquilibriumParams (Fin 2) κ J)
    (_hV : DynamicComputeEquilibriumState.ParamsValid par2)
    (menu2 : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 2))
    (hmenu2 : menu2 = gov2Menu)
    (bounds : InvariantDomainAndTruncation.DomainBounds)
    (state2 : ESCBookBudgetDynamics.EndogenousState (Fin 2) P J)
    (sel2 : EndogenousDateConsistency.DerivedSelection J)
    (hx2 : state2.x = ![1 / 2, 1 / 2])
    (hconst2 : state2.constitution = gov2C0)
    (hacc2 : state2.access = gov2R0)
    (hdom : state2
      ∈ InvariantDomainAndTruncation.InvariantStates par2 menu2
        bounds)
    (hr : EndogenousDateConsistency.DerivedRegime par2 bounds
      state2 sel2)
    (hstep : EndogenousFiniteHorizonExistence.Step' par2 sel2
      state2 state2) :
    ∃ (game : AmendmentBackwardInduction.GovernanceGame (Fin 2))
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 2) P J),
      game = gov2Game menu2 ∧ s0 = state2 ∧
      GovernedEconomyFinite.GovernedCompatibility par2 bounds
        game s0 ∧
      s0.constitution = gov2C0 ∧
      (AmendmentBackwardInduction.govSuccessor
          (GovernedEconomyFinite.realisedGame game
            (fun _ => state2)) 0 1 s0.constitution
          s0.access).1 = gov2C1 ∧
      gov2C1 ≠ s0.constitution := by
  set s1 : ESCBookBudgetDynamics.EndogenousState (Fin 2) P J :=
    gov2ChallengerState state2 with hs1
  have hdom1 : s1
      ∈ InvariantDomainAndTruncation.InvariantStates par2 menu2
        bounds := by
    obtain ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex, hcash,
      hres, hresle, hesc, -, hrmem, -, hreceipts, hκpos⟩ := hdom
    refine ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex, hcash,
      hres, hresle, hesc, ?_, hrmem, ?_, hreceipts, hκpos⟩
    · show gov2C1 ∈ menu2.constitutions
      rw [hmenu2]
      simp [gov2Menu]
    · show ComputeFeasibleStateInvariant.GovRanges gov2C1
        state2.access
      rw [hacc2]
      refine ⟨by norm_num [gov2C1], by norm_num [gov2C1],
        by norm_num [gov2C1], by norm_num [gov2C1],
        by norm_num [gov2C1], by norm_num [gov2C1],
        by norm_num [gov2C1], by norm_num [gov2C1],
        by norm_num [gov2R0], by norm_num [gov2R0]⟩
  have hr1 : EndogenousDateConsistency.DerivedRegime par2 bounds
      s1 sel2 :=
    ⟨hr.hμ, hr.hμsum, hr.hθ0, hr.hθ1, hr.hucost, hr.hLpos,
      hr.hLeq, hr.hfix, hr.hD, hr.hspend, hr.hallocReq,
      hr.hallocBR, hr.hallocLe, hr.hret, hr.hinvCLe, hr.hγi,
      hr.hlam, hr.hxsum, hr.hxBR⟩
  obtain ⟨hstepWith, ψ, q, hstocks⟩ := hstep
  obtain ⟨hlab, hKstep, hKcstep, hxstep, hlam, hbudget, hbook,
    -, haccess⟩ := hstepWith
  have hx2' : state2.x = fun _ => 1 / 2 := by
    rw [hx2]
    funext i
    fin_cases i <;> simp
  have hconstStep : s1.constitution = state2.constitution ∨
      ∃ (a : ComputeConstitutionalAmendments.Amendment)
        (S : Finset (Fin 2)),
        ComputeConstitutionalAmendments.Amends state2.x
          state2.constitution a S ∧
        s1.constitution
          = ComputeConstitutionalAmendments.applyAmendment
              state2.constitution a := by
    refine Or.inr ⟨⟨fun _ => gov2C1, 0, false⟩, Finset.univ, ?_,
      ?_⟩
    · show VotingPower.Decisive state2.x
        (if false then state2.constitution.amendQuota
          else state2.constitution.quota) Finset.univ
      simpa [hconst2, hx2', gov2C0] using gov2_decisive_univ
    · simp only [hconst2]
      rfl
  have hstep01 : EndogenousFiniteHorizonExistence.Step' par2 sel2
      state2 s1 :=
    ⟨⟨hlab, hKstep, hKcstep, hxstep, hlam, hbudget, hbook,
      hconstStep, haccess⟩, ψ, q, hstocks⟩
  have hstep11 : EndogenousFiniteHorizonExistence.Step' par2 sel2
      s1 s1 :=
    ⟨⟨hlab, hKstep, hKcstep, hxstep, hlam, hbudget, hbook,
      Or.inl rfl, Or.inl rfl⟩, ψ, q, hstocks⟩
  set path : ℕ → ESCBookBudgetDynamics.EndogenousState (Fin 2)
      P J :=
    fun t => if t = 0 then state2 else s1 with hpathdef
  have hpath0 : path 0 = state2 := ite_eq_left rfl
  have hpath1 : ∀ t : ℕ, t ≠ 0 → path t = s1 :=
    fun t ht => ite_eq_right ht
  have hsucc0 := (gov2Successor (gov2Game menu2) path 0 1 hmenu2
    rfl rfl (by rw [hpath0]; exact hx2)).1
  have hsucc1 := (gov2Successor (gov2Game menu2) path 1 0 hmenu2
    rfl rfl (by rw [hpath1 1 (by norm_num)]; exact hx2)).2
  have hcomp : GovernedEconomyFinite.GovernedCompatibility par2
      bounds (gov2Game menu2) state2 := by
    refine ⟨path, fun _ => sel2, hpath0, fun t => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨by rw [hpath0]; exact hdom,
        by rw [hpath0]; exact hr,
        by rw [hpath0, hpath1 1 (by norm_num)]; exact hstep01,
        fun _ => ?_⟩
      show (path 1).constitution
            = (AmendmentBackwardInduction.govSuccessor
                (GovernedEconomyFinite.realisedGame
                  (gov2Game menu2) path) 0 1
                (path 0).constitution (path 0).access).1 ∧
          (path 1).access
            = (AmendmentBackwardInduction.govSuccessor
                (GovernedEconomyFinite.realisedGame
                  (gov2Game menu2) path) 0 1
                (path 0).constitution (path 0).access).2
      rw [hpath0, hconst2, hacc2, hpath1 1 (by norm_num), hsucc0]
      exact ⟨rfl, hacc2⟩
    · refine ⟨by rw [hpath1 t ht0]; exact hdom1,
        by rw [hpath1 t ht0]; exact hr1,
        by rw [hpath1 t ht0, hpath1 (t + 1) (by omega)]; exact hstep11,
        fun ht => ?_⟩
      have ht1 : t = 1 := by
        have hlt : t < 2 := ht
        omega
      subst ht1
      show (path 2).constitution
            = (AmendmentBackwardInduction.govSuccessor
                (GovernedEconomyFinite.realisedGame
                  (gov2Game menu2) path) 1 0
                (path 1).constitution (path 1).access).1 ∧
          (path 2).access
            = (AmendmentBackwardInduction.govSuccessor
                (GovernedEconomyFinite.realisedGame
                  (gov2Game menu2) path) 1 0
                (path 1).constitution (path 1).access).2
      rw [hpath1 2 (by norm_num), hpath1 1 (by norm_num),
        show s1.constitution = gov2C1 from rfl,
        show s1.access = gov2R0 from hacc2, hsucc1]
      exact ⟨rfl, rfl⟩
  have hmove : (AmendmentBackwardInduction.govSuccessor
        (GovernedEconomyFinite.realisedGame (gov2Game menu2)
          (fun _ => state2)) 0 1 state2.constitution
        state2.access).1 = gov2C1 := by
    rw [hconst2, hacc2]
    exact congrArg Prod.fst
      (gov2Successor (gov2Game menu2) (fun _ => state2) 0 1
        hmenu2 rfl rfl hx2).1
  exact ⟨gov2Game menu2, state2, rfl, rfl, hcomp, hconst2, hmove,
    by rw [hconst2]; exact gov2C1_ne_gov2C0⟩

#print axioms FinalCapstone.governed_compatibility_fin2

/-- **Joint non-vacuity witness for the final assembly.**
Two holders and two states: the Milestone 2 package at its
landed two-holder witness; the Milestone 5 package at the
duplicated stationary economy (`infinite_assumptions_witness2`,
shares `![1 / 2, 1 / 2]`, unit stocks, labour `1 / 4`); the
Milestone 6 package at two states and two agents
(`StochasticTwoAgentWitness.assumptions_two_agent`, bound
`B = 5` rechecked); governance compatibility at the same
parameters and bounds with the constitution actually moving
(`governed_compatibility_fin2`: both holders strictly prefer
the challenger at equal shares, quota `1 / 2` unchanged, so
adoption is a both-holders event); regime constants
`γ = 1 / 4`, `lam = 0`; Markov data at discount `1 / 2` and
quota `1 / 2`; entrenchment data at equal shares with floor
`1 / 4` and quota `3 / 4 ∈ [1 - 1 / 4, 1)`, constant
constitution path. Every field of `FinalAssumptions` is
discharged at these numbers; the headline hypothesis is
inhabited, with more than one agent and more than one state.
The packages remain separate instantiations at shared types,
as the header states; what is new is that one term of the
assembled type exists and `final_capstone` applies to it. -/
theorem final_assumptions_witness :
    ∃ A : FinalAssumptions (S := Fin 2) (I := Fin 2)
        (κ := Fin 1) (J := Fin 1) (P := Unit) (SG := Fin 2)
        (G := Fin 3),
      A.own = OwnershipCapstone.witnessAssumptions ∧
      A.inf.par = witnessParams2 ∧
      A.inf.st.sStar.x = ![1 / 2, 1 / 2] ∧
      A.stoch.B = 5 ∧
      A.s0 = witnessState2 ∧
      A.s0.x = ![1 / 2, 1 / 2] ∧
      A.γ = 1 / 4 ∧ A.lam = 0 ∧
      (AmendmentBackwardInduction.govSuccessor
          (GovernedEconomyFinite.realisedGame A.game
            (fun _ => witnessState2)) 0 1 A.s0.constitution
          A.s0.access).1 = gov2C1 ∧
      gov2C1 ≠ A.s0.constitution := by
  obtain ⟨Ainf, hpar, -, hb, -, -, -, -, -, -, -, hxinf, hV, hs,
    hr, hstep⟩ := infinite_assumptions_witness2
  obtain ⟨Astoch, hB5, -⟩ :=
    StochasticTwoAgentWitness.assumptions_two_agent hV hs hr
  -- The final assembly reads the grid type as the governance type
  -- `Fin 3`; every stochastic field is unchanged and only the grid
  -- is replaced, by the constant zero grid on `Fin 3`.
  let Astoch3 : StochasticCapstone.Assumptions (Fin 2) (Fin 2)
      (Fin 1) (Fin 1) Unit (Fin 2) (Fin 3) :=
    { E := Astoch.E
      hV := Astoch.hV
      B := Astoch.B
      hB := Astoch.hB
      par := Astoch.par
      Vpar := Astoch.Vpar
      menu := Astoch.menu
      b := Astoch.b
      sd := Astoch.sd
      hs := Astoch.hs
      hbK := Astoch.hbK
      hbKc := Astoch.hbKc
      hr := Astoch.hr
      tech := Astoch.tech
      policy := Astoch.policy
      grid := { point := fun _ => 0
                project := fun _ => 0
                point_nonneg := fun _ => le_rfl } }
  have hdomGov : witnessState2
      ∈ InvariantDomainAndTruncation.InvariantStates
        witnessParams2 gov2Menu
        EndogenousDateConsistency.witnessBounds := by
    obtain ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex,
      hcash, hres, hresle, hesc, -, -, hgov, hreceipts,
      hκpos⟩ := hs
    refine ⟨hKmin, hKmax, hKcmin, hKcmax, hadeq, hsimplex,
      hcash, hres, hresle, hesc, ?_, ?_, hgov, hreceipts,
      hκpos⟩
    · show gov2C0 ∈ gov2Menu.constitutions
      simp [gov2Menu]
    · show gov2R0 ∈ gov2Menu.accessRegimes
      simp [gov2Menu]
  obtain ⟨game, s0, -, hs0, hcomp, hconst, hmove, hne⟩ :=
    governed_compatibility_fin2 witnessParams2 hV gov2Menu rfl
      EndogenousDateConsistency.witnessBounds witnessState2
      EndogenousFiniteHorizonExistence.stationarySelection rfl
      rfl rfl hdomGov hr hstep
  have hcomp' : GovernedEconomyFinite.GovernedCompatibility
      Ainf.par Ainf.b game s0 := by
    rw [hpar, hb]
    exact hcomp
  let A : FinalAssumptions (S := Fin 2) (I := Fin 2)
      (κ := Fin 1) (J := Fin 1) (P := Unit) (SG := Fin 2)
      (G := Fin 3) :=
    { own := OwnershipCapstone.witnessAssumptions
      inf := Ainf
      stoch := Astoch3
      game := game
      s0 := s0
      hcomp := hcomp'
      γ := 1 / 4
      lam := 0
      hγ := by norm_num
      hlam0 := le_rfl
      hlam1 := by norm_num
      govW := fun _ _ => 1 / 3
      govQ := fun _ => 1 / 2
      govProp := MarkovGovernance.cyclePropG
      govPay := fun _ _ => 0
      govBeta := 1 / 2
      hw := fun _ _ => by norm_num
      hq := fun _ => le_rfl
      hβ0 := by norm_num
      hβ1 := by norm_num
      govB := 0
      hB0 := le_rfl
      hB := fun _ _ => by simp
      entPay := fun _ _ => 0
      entX := fun _ => ![1 / 2, 1 / 2]
      entSum := fun _ => by
        rw [Fin.sum_univ_two]
        norm_num
      entF := 1 / 4
      entQ := 3 / 4
      entFloor := fun _ i => by
        fin_cases i <;> norm_num
      entQlo := by norm_num
      entQhi := by norm_num
      entC := fun _ => 0
      entStep := fun _ => Or.inl rfl }
  refine ⟨A, rfl, hpar, ?_, hB5, hs0, ?_, rfl, rfl, ?_, ?_⟩
  · exact hxinf
  · show s0.x = ![1 / 2, 1 / 2]
    rw [hs0]
    rfl
  · show (AmendmentBackwardInduction.govSuccessor
        (GovernedEconomyFinite.realisedGame game
          (fun _ => witnessState2)) 0 1 s0.constitution
        s0.access).1 = gov2C1
    exact hmove
  · show gov2C1 ≠ s0.constitution
    exact hne

#print axioms FinalCapstone.final_assumptions_witness

/-- **The headline applied at the joint witness.** From
`final_assumptions_witness`, `final_capstone` yields its
conclusions at two holders and two states; evaluated here:
the ownership successor split `![3 / 8, 5 / 8]` at issuance
`1 / 4` with its positive floor leg, the infinite path at
unit-cost price `1`, and the governance constitution
actually moving at date zero. Non-vacuity of the assembly,
not only of its legs separately, is thereby exhibited. -/
theorem final_capstone_witness :
    ∃ A : FinalAssumptions (S := Fin 2) (I := Fin 2)
        (κ := Fin 1) (J := Fin 1) (P := Unit) (SG := Fin 2)
        (G := Fin 3),
      OwnershipShareMap.shareSuccessor A.own.par A.own.con A.γ
          A.own.x0 = ![3 / 8, 5 / 8] ∧
      (∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed
            A.own.con A.own.x0) * A.γ
          / (Fintype.card (Fin 2) : ℝ) / (1 + A.γ)
          ≤ OwnershipShareMap.shareSuccessor A.own.par
            A.own.con A.γ A.own.x0 i) ∧
      (∃ infEq :
          FiniteToInfinite.InfiniteEndogenousEquilibrium (P := Unit)
            A.inf.par A.inf.menu A.inf.b,
        ∀ t, infEq.price t = 1) ∧
      A.stoch.B = 5 ∧
      A.s0.x = ![1 / 2, 1 / 2] ∧
      (AmendmentBackwardInduction.govSuccessor
          (GovernedEconomyFinite.realisedGame A.game
            (fun _ => witnessState2)) 0 1 A.s0.constitution
          A.s0.access).1 = gov2C1 ∧
      gov2C1 ≠ A.s0.constitution := by
  obtain ⟨A, hown, hpar, -, hB5, -, hx, hγ, -, hmove, hne⟩ :=
    final_assumptions_witness
  have hcap := final_capstone A
  obtain ⟨infEq, -, -, hprice, -⟩ := hcap.2.2.1
  refine ⟨A, ?_, hcap.1.2, ⟨infEq, fun t => ?_⟩, hB5, hx,
    hmove, hne⟩
  · rw [hown, hγ]
    exact OwnershipCapstone.worked_example_ownership.2.2.2.1
  · rw [hprice t, hpar]
    unfold JointComputeFactorChoice.unitCost
    simp [witnessParams2]

#print axioms FinalCapstone.final_capstone_witness


end FinalCapstone
