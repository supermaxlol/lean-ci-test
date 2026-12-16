/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import FinalCapstone

/-!
# Joint equilibrium flagship theorem (Stage 1665)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1665: `JointEquilibriumFlagshipTheorem`. Separate draft; not
integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: this is the paper-ready assembly of
the Stage 1656 capstone and Stages 1657--1664 with their boundary
and negative atlas, and any theorem content beyond Stage 1656
belongs in Stage 1656, not here. Draft Stage 1615 is a name only
and is not composed; the near-name collision with it and with
Stage 1290 `FinalCapstone.final_capstone` is differentiated by
this header. Draft stages 1656--1664 are separate drafts and are
not imported, so their conclusions are not discharged here: the
formal assembly composed inside the headline proof is Stage 1290
`FinalCapstone.final_capstone`, read off at one supplied
assumption package in the grant/floor regime, with the Stage 1656
PARTIAL residuals carried in the table below rather than hidden.

**Headline.** `joint_equilibrium_flagship_PARTIAL` states, in one
paper-ready statement at one package `A`, the regime facts
`0 < A.γ`, `0 ≤ A.lam`, `A.lam < 1` and every leg of
`FinalCapstone.final_capstone A`: ownership successor on the
simplex above its positive floor; governed equilibrium existence
with subgame perfection at realised shares; infinite endogenous
equilibrium at unit-cost price with derived transversality;
pathwise-consistent stochastic context with bounded infinite
equilibrium and invariant grid law; the issuance floor never
binding at an interior fixed point; mixed stationary voting
equilibrium; the amendment cycle stationary, recurrent and never
settling; and entrenchment absorption with non-paralysis and no
single decisive holder. Assembly only: no leg is proved here that
an earlier stage did not prove, and the conjunction format is the
Stage 1290 format, which the Stage 1656 Gate D rule explicitly
does not accept as joint-equilibrium closure by itself.

**Supplied vs derived, with the boundary atlas.**

| Object | Status in this stage |
| --- | --- |
| Assumption package `A`: ownership, infinite-horizon and stochastic packages, governance game and compatibility, grant/floor constants, Markov governance and entrenchment data | Supplied (Stage 1290 `FinalAssumptions` fields) |
| Grant/floor regime `0 < A.γ`, `0 ≤ A.lam < 1` | Supplied fields of `A`, restated in the headline so the regime cannot be dropped when quoting it; the concentration regime at sale fraction one is excluded, not conjoined |
| Every headline leg listed above | Derived (Stage 1290 `final_capstone` in the headline proof) |
| Stage 1656 common fixed point in the Stage 1024 economy | Not imported and not discharged here; draft Stage 1656 is PARTIAL, conditional on kernel selection, with household fractions identified only up to scale, supergradients discharged only on the interior subclass, price at the unit-cost pin, supplied saving-share and non-labour-income fields, and the stochastic leg unidentified with the deterministic tuple |
| Governance, claim-conversion power, contestability, multi-sector, heterogeneous and post-wage generality (Stages 1657--1662) | Not composed here; separate drafts, each with its own supplied-vs-derived table and label |
| Identification and falsifiers (Stage 1664) | Not composed here; the flagship prediction is falsifiable only through that stage's observed-income contrapositives and separator data |
| Comparative debt-versus-ownership claim (dropped Stage 1663) | DROP-DUPLICATE per the overlap audit: matched comparison already proved at Stages 1293, 1302 and 1410. Folded into this boundary table only; no comparative superiority is claimed by the flagship |
| Release (dropped Stage 1666, Gate E) | DROP-DUPLICATE as a theorem stage per the overlap audit; scalar release gates already exist at Stages 1366 and 1416. Gate E is a process checklist and is not discharged by this file: green full build, zero warnings, axiom audit, manifest and documentation sync, identity verification and DOI all remain to be earned at release time, after Gate D closes with its label earned |
| Unconditional joint endogenous equilibrium with saving share, household fractions, non-labour incomes, returns and supergradients all derived | Not claimed; quoting this flagship without the regime facts and the Stage 1656 residuals overclaims by exactly those items |

**NEGATIVE.** `flagship_boundary_NEGATIVE` is the negative atlas
in miniature, from the same package: the grant/floor regime
excludes the concentration boundary `A.lam = 1`, and the
amendment cycle does not settle, so no date exists after which
the constitution is constant. A flagship quoted as convergence
to a settled constitution, or at full pro-rata sale, is false in
this regime.

**Non-vacuity.** `witness_concrete` reuses Stage 1290
`final_capstone_witness`: the assumption package is inhabited at
two holders and two states, the ownership successor split is
`![3 / 8, 5 / 8]` above its floor, the infinite equilibrium price
is `1`, and the governance constitution actually moves at date
zero. The headline hypothesis is therefore inhabited, not only
its legs separately.

**Status: PARTIAL (BRIDGE).** The paper-ready assembly and its
negative boundary are proved as stated from Stage 1290. This is
not a new equilibrium theorem, not Stage 1656 closure, and not a
release: Gate D remains conditional on the residuals tabled
above, Stages 1657--1664 are not composed here, dropped Stages
1663 and 1666 add no formal content, and Gate E remains an
unearned process gate exactly as tabled.
-/

namespace JointEquilibriumFlagshipTheorem

/-- **Headline (BRIDGE, PARTIAL).** Paper-ready flagship assembly:
the grant/floor regime facts and every leg of Stage 1290
`FinalCapstone.final_capstone` at one supplied package `A`. No
leg beyond Stage 1290 is proved here, and the Stage 1656 PARTIAL
residuals in the header table are not discharged. -/
theorem joint_equilibrium_flagship_PARTIAL
    {S I κ J P SG G : Type*} [Fintype S] [Nonempty S]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype SG]
    [Nonempty SG] [Fintype G] [DecidableEq G] [Nonempty G]
    (A : FinalCapstone.FinalAssumptions (S := S) (I := I)
      (κ := κ) (J := J) (P := P) (SG := SG) (G := G)) :
    0 < A.γ ∧ 0 ≤ A.lam ∧ A.lam < 1 ∧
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
  obtain ⟨hown, hgov, hinf, hstoch, hfloor, hmixed, hcycle,
    hentrench⟩ := FinalCapstone.final_capstone A
  exact ⟨A.hγ, A.hlam0, A.hlam1, hown, hgov, hinf, hstoch, hfloor,
    hmixed, hcycle, hentrench⟩

/-- **NEGATIVE.** The flagship regime excludes the concentration
boundary, and the amendment cycle never settles: no constant
constitution date exists in this regime. -/
theorem flagship_boundary_NEGATIVE
    {S I κ J P SG G : Type*} [Fintype S] [Nonempty S]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype SG]
    [Nonempty SG] [Fintype G] [DecidableEq G] [Nonempty G]
    (A : FinalCapstone.FinalAssumptions (S := S) (I := I)
      (κ := κ) (J := J) (P := P) (SG := SG) (G := G)) :
    A.lam ≠ 1 ∧
    ¬ ∃ T : ℕ, ∀ t ≥ T,
      InfiniteAmendmentCycles.cyclePath t
        = InfiniteAmendmentCycles.cyclePath T := by
  obtain ⟨-, -, -, -, -, -, hcycle, -⟩ :=
    FinalCapstone.final_capstone A
  exact ⟨ne_of_lt A.hlam1, hcycle.2.2.2⟩

/-- **Non-vacuity witness.** Stage 1290 `final_capstone_witness`:
the flagship package is inhabited at two holders and two states,
with successor split `![3 / 8, 5 / 8]`, unit infinite price and a
constitution that moves at date zero. -/
theorem witness_concrete :
    ∃ A : FinalCapstone.FinalAssumptions (S := Fin 2) (I := Fin 2)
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
            (fun _ => FinalCapstone.witnessState2)) 0 1 A.s0.constitution
          A.s0.access).1 = FinalCapstone.gov2C1 ∧
      FinalCapstone.gov2C1 ≠ A.s0.constitution :=
  FinalCapstone.final_capstone_witness

end JointEquilibriumFlagshipTheorem

#print axioms
  JointEquilibriumFlagshipTheorem.joint_equilibrium_flagship_PARTIAL
#print axioms
  JointEquilibriumFlagshipTheorem.flagship_boundary_NEGATIVE
#print axioms JointEquilibriumFlagshipTheorem.witness_concrete
