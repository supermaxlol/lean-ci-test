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

**No single witness economy.** The landed milestone
witnesses are incompatible by proved dichotomies, not by
taste: the Milestone 4/5 chain witnesses sit at a singleton
holder type with unit stocks and zero issuance, degenerate
for ownership (two holders, unequal patience), for the
majority cycle (three holders, equal shares, abstract
payoff), and for safeguards (four holders); equal patience
freezes shares while unequal patience concentrates them;
majority cycles while a supermajority stabilises and quota
one paralyses; closure is absorbing without safeguards and
unsustainable under an entry floor; the stationary constant
path coexists with grant-moves-shares, amendment and luck
only at different parameter instances. The headline is
therefore quantified over the listed assumption packages,
and the worked example is a witness panel with a
hypothesis table in the stage note. No identification
between the packages is claimed beyond the joins stated in
`FinalAssumptions`: the governed leg runs at the infinite
package's parameters and domain bounds, and every other
package is a separate instantiation. A unified nondegenerate
witness would be a stage of its own; its absence is stated,
not papered over.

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
* `no_complete_economy_claim` (NEGATIVE): the honesty
  bundle in the Stage 1196/1284 lineage with the final
  list — governance cycles forever at every discount below
  one, no canonical clearing price under curvature above
  one, welfare sign of the floor not unambiguous, pure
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
joins stated and no unified witness. Retained opens, named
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
law on the reals; price multiplicity above unit curvature
with no canonical selection; grid law not a capital law;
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
    ∧ (∃ ge : GovernedEconomyFinite.GovernedEquilibrium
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
                  * GovernanceFeedbackAndAmendment
                      .amendmentPayoff A.game.menu
                      (ge.eq.state s).x
                      (AmendmentBackwardInduction.govPath
                        (GovernedEconomyFinite.realisedGame
                          A.game ge.eq.state)
                        (ge.eq.state 0).constitution
                        (ge.eq.state 0).access (s + 1)).1 i)
    ∧ (∃ infEq :
          FiniteToInfinite.InfiniteEndogenousEquilibrium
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
    ∧ Nonempty (MarkovGovernance
        .MixedStationaryVotingEquilibrium A.govW A.govQ
        A.govProp A.govPay A.govBeta)
    ∧ ((∃ eq : MarkovGovernance
            .MixedStationaryVotingEquilibrium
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
  have hgov := GovernedEconomyFinite
    .governed_equilibrium_exists A.inf.par A.inf.V A.inf.b
    A.game A.s0 A.inf.hbK A.inf.hbKc A.hcomp
  obtain ⟨infEq, hstate, hsel, hprice, -, htvc, -⟩ :=
    InfiniteCapstone.infinite_capstone A.inf
  have hstoch := StochasticCapstone
    .stochastic_crra_capstone A.stoch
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
      A.entC A.entStep⟩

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
          (V : ParamsValid par)
          (b : InvariantDomainAndTruncation.DomainBounds)
          (game : AmendmentBackwardInduction
            .GovernanceGame (Fin 1))
          (s0 : ESCBookBudgetDynamics.EndogenousState
            (Fin 1) Unit (Fin 1)),
          0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
          GovernedEconomyFinite.GovernedCompatibility par b
            game s0 ∧
          ∃ ge : GovernedEconomyFinite.GovernedEquilibrium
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
              EndogenousFiniteHorizonExistence
                .EndogenousEquilibrium A.par A.menu A.b T,
            eq.state = A.B.state ∧ eq.sel = A.B.sel)
    ∧ (∃ A : StochasticCapstone.Assumptions (Fin 2) (Fin 1)
            (Fin 1) (Fin 1) Unit (Fin 2) (Fin 2),
          A.B = 5
            ∧ (∀ t : ℕ, (A.E t).qmin = 1 / 4
                ∧ (A.E t).M = 5
                ∧ ∀ i : Fin 1, (A.E t).σ i = 2
                    ∧ (A.E t).θ i = 1 / 4)
            ∧ StochasticContextFromChoices
                .PathwiseConsistent A.par A.b A.sd
            ∧ (∃ eq : StochasticCRRAInfinite
                  .InfiniteEquilibrium A.E,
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
    ∧ ((∀ c i, 0 ≤ (fun _ _ => (1 : ℝ) / 3) c i) ∧
        (∀ c, 1 / 2 ≤ (fun _ => (1 : ℝ) / 2) c) ∧
        (0 : ℝ) ≤ 1 / 2 ∧ (1 : ℝ) / 2 < 1 ∧
        (∀ c i, |MarkovGovernance.cyclePayG c i| ≤ 2) ∧
        ∃ eq : MarkovGovernance
            .MixedStationaryVotingEquilibrium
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
    ∧ (∃ eq₀ eq₁ : MarkovGovernance
          .MixedStationaryVotingEquilibrium
          (fun _ _ => (1 : ℝ)) (fun _ => 1 / 2)
          (fun c : Fin 2 => 1 - c) (fun _ _ => 0) (1 / 2),
        (∀ c, eq₀.p c = 0) ∧ (∀ c, eq₁.p c = 1))
    ∧ (MarkovStationary.Law (fun _ : Fin 2 => (1 : ℝ) / 2)
        ∧ InvariantLaws.Stationary
            (MarkovGovernance.kernelOf
              (fun c : Fin 2 => 1 - c) (fun _ => 0))
            (fun _ => (1 : ℝ) / 2)
        ∧ MarkovGovernance.BeatsG (fun _ _ => (1 : ℝ))
            (fun _ => 1 / 2)
            (fun c _ => if c = 0 then 0 else 1) 1 0)
    ∧ (∀ q : ℝ, 0 ≤ q → q < 1 →
          ∃ x : Fin 2 → ℝ, VotedOwnership.Simplex x ∧
            VotingPower.Decisive x q {0} ∧
            x 1 < (1 - q) / 2)
    ∧ (∀ (x : I → ℝ)
          (c : ComputeConstitutionalAmendments
            .Constitution)
          (S : Finset I) (q' : ℝ),
          VotingPower.Decisive x c.amendQuota S →
          ComputeConstitutionalAmendments.Amends x c
              ⟨fun c' => { c' with amendQuota := q' }, 0,
                true⟩ S ∧
            (ComputeConstitutionalAmendments
                .applyAmendment c
                ⟨fun c' => { c' with amendQuota := q' }, 0,
                  true⟩).amendQuota = q' ∧
            (ComputeConstitutionalAmendments
                .applyAmendment c
                ⟨fun c' => { c' with amendQuota := q' }, 0,
                  true⟩).version = c.version + 1)
    ∧ (∀ (prop : G → G) (p : G → ℝ),
          ¬ ∃ V : G → I → ℝ,
            V = MarkovGovernance.valueOp prop
              (fun _ _ => 1) 1 p V) :=
  ⟨IssuanceFloorFixedPoint.pure_fixed_point_may_not_exist,
    GovernedEconomyFinite.governed_clearing_can_fail,
    MarkovGovernance.equilibrium_not_unique,
    MarkovGovernance.invariant_law_not_equilibrium,
    Entrenchment.no_floor_fixed_quota_fails,
    Entrenchment.self_entrenchment_impossible (I := I),
    fun prop p => MarkovGovernance.beta_one_no_value
      prop p⟩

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
    IssuanceFloorFixedPoint
      .governance_witness_fin3.2.2.2.2.2.1,
    FloorDesignCosts.floor_cost_witness.2.2.2.1,
    FloorDesignCosts.floor_cost_witness.2.2.2.2.1,
    InfiniteAmendmentCycles
      .infinite_cycles_witness.2.2.2.1⟩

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
        (∀ i j, β i = β j) →
          ∃ x : I → ℝ, VotedOwnership.Simplex x ∧
            (∀ i, 0 < x i) ∧
            ConstrainedShares.stepK γ 1 β x = x)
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
              (GovernanceFeedbackAndAmendment
                .amendmentPayoff menu
                AmendmentCycles.cycleShares)
              AmendmentCycles.cycleShares
              AmendmentCycles.cycleA AmendmentCycles.cycleB ∧
          VotingRulesOnMenu.Beats
              VotingRulesOnMenu.majorityRule
              (GovernanceFeedbackAndAmendment
                .amendmentPayoff menu
                AmendmentCycles.cycleShares)
              AmendmentCycles.cycleShares
              AmendmentCycles.cycleB AmendmentCycles.cycleC ∧
          VotingRulesOnMenu.Beats
              VotingRulesOnMenu.majorityRule
              (GovernanceFeedbackAndAmendment
                .amendmentPayoff menu
                AmendmentCycles.cycleShares)
              AmendmentCycles.cycleShares
              AmendmentCycles.cycleC
              AmendmentCycles.cycleA)
    ∧ ((∀ (pay : ComputeConstitutionalAmendments
              .Constitution → I → ℝ)
            (x : I → ℝ), (∀ i, 0 ≤ x i) →
            ∀ c c' : ComputeConstitutionalAmendments
              .Constitution,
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
unique positive clearing price in the curvature-above-one
exhibit, so selection is not canonical (Stage 1283); the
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
  ⟨(InfiniteAmendmentCycles
      .cycle_is_stationary_equilibrium (β := 1 / 2)
      (by norm_num) (by norm_num)).2.2.2,
    CRRAMultiplicity.selection_not_canonical,
    FloorDesignCosts.welfare_sign_not_unambiguous,
    IssuanceFloorFixedPoint
      .pure_fixed_point_may_not_exist.2.2.2.2⟩

#print axioms FinalCapstone.no_complete_economy_claim

end FinalCapstone
