/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import FinalCapstone
import JointEndogenousEquilibriumCapstone

/-!
# Joint equilibrium flagship theorem (Stage 1665): restatement of Stage 1290 plus composition with the Stage 1656 capstone

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 45,
Stage 1665: `JointEquilibriumFlagshipTheorem`, integrated into
the formal library and published in v2.33. Classified
BRIDGE by the overlap audit. Honest title: this file is a
restatement of Stage 1290 `FinalCapstone.final_capstone`, plus, in
`joint_equilibrium_flagship_with_capstone_PARTIAL`, an explicit
composition of that restatement with the Stage 1656 capstone
`JointEndogenousEquilibriumCapstone.joint_endogenous_equilibrium_capstone_PARTIAL`,
which is imported and applied in that theorem's proof. It is not a
new equilibrium theorem. Stages 1657--1664 are not imported or
composed here. The Stage 1290 package tuple and the Stage 1656
kernel-selected tuple are separate supplied objects in the composed
theorem: no identification between them is supplied or claimed, and
that identification, with the Stage 1656 PARTIAL residuals in the
table below, remains OPEN.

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

**Composed theorem.** `joint_equilibrium_flagship_with_capstone_PARTIAL`
states the conjunction of the two named conclusions explicitly: the
full Stage 1290 flagship conclusion at the supplied package `A`
(regime facts and every leg), and the full Stage 1656 capstone
conclusion at supplied parameters, validity, menu, bounds and a
kernel-selected initial state (kernel good and maximal, one
deterministic tuple at every finite horizon with all same-date legs,
and the infinite reproducing path). Its proof applies
`joint_equilibrium_flagship_PARTIAL` and the Stage 1656 headline.
Because the two sides are stated at independent type indices and
independent supplied objects, the conjunction is composition, not
identification: it does not show that the Stage 1290 tuple is the
Stage 1656 tuple. That identification is OPEN, as are the Stage 1656
residuals.

**Supplied vs derived, with the boundary atlas.**

| Object | Status in this stage |
| --- | --- |
| Assumption package `A`: ownership, infinite-horizon and stochastic packages, governance game and compatibility, grant/floor constants, Markov governance and entrenchment data | Supplied (Stage 1290 `FinalAssumptions` fields) |
| Grant/floor regime `0 < A.γ`, `0 ≤ A.lam < 1` | Supplied fields of `A`, restated in the headline so the regime cannot be dropped when quoting it; the concentration regime at sale fraction one is excluded, not conjoined |
| Every headline leg listed above | Derived (Stage 1290 `final_capstone` in the headline proof) |
| Stage 1656 common fixed point in the Stage 1024 economy | Imported and composed in `joint_equilibrium_flagship_with_capstone_PARTIAL`, at its own supplied parameters, validity, menu, bounds and kernel-selected initial state; still PARTIAL, conditional on kernel selection, with household fractions identified only up to scale, supergradients discharged only on the interior subclass, price at the unit-cost pin, supplied saving-share and non-labour-income fields, and the stochastic leg unidentified with the deterministic tuple. Identification of the Stage 1656 tuple with the Stage 1290 package tuple is OPEN and not claimed |
| Governance, claim-conversion power, contestability, multi-sector, heterogeneous and post-wage generality (Stages 1657--1662) | Not composed here; integrated stages, each with its own supplied-vs-derived table and label |
| Identification and falsifiers (Stage 1664) | Not composed here; the flagship prediction is falsifiable only through that stage's observed-income contrapositives and separator data |
| Comparative debt-versus-ownership claim (dropped Stage 1663) | DROP-DUPLICATE per the overlap audit: matched comparison already proved at Stages 1293, 1302 and 1410. Folded into this boundary table only; no comparative superiority is claimed by the flagship |
| Release (dropped Stage 1666, Gate E) | DROP-DUPLICATE as a theorem stage per the overlap audit; scalar release gates already exist at Stages 1366 and 1416. Gate E is a process checklist and is not discharged by this file: green full build, zero warnings, axiom audit, manifest and documentation sync, identity verification and DOI all remain to be earned at release time, after Gate D closes with its label earned |
| Unconditional joint endogenous equilibrium with saving share, household fractions, non-labour incomes, returns and supergradients all derived | Not claimed; quoting this flagship without the regime facts and the Stage 1656 residuals overclaims by exactly those items |

**Boundary corollary, not a dropped-hypothesis NEGATIVE.** `flagship_boundary_corollary` is the
negative atlas in miniature at the same package `A` as the
headline, whose ownership-simplex and floor legs are composed
into the NEGATIVE statement itself: at that same package the
grant/floor regime excludes the concentration boundary
`A.lam = 1`, and the amendment cycle does not settle, so no date
exists after which the constitution is constant. A flagship
quoted as convergence to a settled constitution, or at full
pro-rata sale, is false in this regime. Hollow test: the
headline is a repackaging of Stage 1290 `final_capstone` plus
regime fields of `A`; no leg is strengthened here, which is why
the status stays PARTIAL (BRIDGE) and Stage 1656 closure remains
OPEN as tabled.

**Non-vacuity.** `witness_concrete` reuses Stage 1290
`final_capstone_witness` and applies the headline at that
package, exhibiting the grant/floor regime facts there: the
assumption package is inhabited at two holders and two states,
the ownership successor split is `![3 / 8, 5 / 8]` above its
floor, the infinite equilibrium price is `1`, and the governance
constitution actually moves at date zero. The headline
hypothesis is therefore inhabited, not only its legs separately.

**Feasible composition added.** The composed theorem now surfaces the
strengthened Stage 1656 conclusion at the same tuple: kernel greatest
fixed point, positive kernel labour and floors (Stage 1324
`kernel_eq_predecessor` / `kernel_labour_pos` / `kernel_floors`),
every Stage 1321 `same_tuple_legs` leg including household, portfolio,
joint-clearing, operator supply and required-allocation legs, and the
two conditional legs applied inside the Stage 1656 proof: Stage 1636
`household_closure_at_supplied_kappa` under named `hμ`, `hσ : par.σ =
1`, `hκ : par.κ = weightsOf par`, used-rule agreement; Stage 1646
`firm_issuance_ownership_at_supplied_settlement_join` under a named
Stage 1024 join `e`, `Ve`, `e.lam = 1`, equilibrium `E` and settled
identification `hid`. The flagship headline itself applies Stage 1290
`FinalCapstone.final_capstone` in proof; its regime conjuncts are
fields of the supplied package `A` and are labelled supplied, not
derived. Unapplicable, exactly: identifying the Stage 1290 package
tuple with the Stage 1656 tuple (independent indices and supplied
objects, no identification theorem; OPEN, Gate D); composing Stages
1657--1664 (governance, power, contestability, multi-sector,
heterogeneous, post-wage, identification stages state results at
their own supplied objects, none at package `A` or at the Stage 1656
tuple, so importing them would be conjunction beside the headline,
not composition); a same-model NEGATIVE dropping `A.lam < 1` (the
field is part of `FinalAssumptions`, so no package with `A.lam = 1`
exists in this type; that NEGATIVE is OPEN and
`flagship_boundary_corollary` is not renamed as one).
`composed_witness_concrete` applies the composed theorem at the Stage
1290 and Stage 1656 witnesses.

**Status: PARTIAL (BRIDGE), with OPEN residuals.** The Stage 1290
restatement, its negative boundary, and the explicit conjunction
with the Stage 1656 capstone conclusion are proved as stated. This
is not a new equilibrium theorem and not Stage 1656 closure: Gate D
remains conditional on the residuals tabled above, the two tuples
are not identified, Stages 1657--1664 are not composed here, and
dropped Stages 1663 and 1666 add no formal content. Integrated and
published in v2.33 with this PARTIAL label.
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

/-- **Composed flagship (BRIDGE, PARTIAL, OPEN residuals).** The
conjunction, stated explicitly, of the Stage 1290 flagship
conclusion at the supplied package `A` and the Stage 1656 capstone
conclusion at supplied parameters, validity, menu, bounds and a
kernel-selected initial state. The proof applies
`joint_equilibrium_flagship_PARTIAL` and
`JointEndogenousEquilibriumCapstone.joint_endogenous_equilibrium_capstone_PARTIAL`.
The two tuples are not identified with each other; that
identification and the Stage 1656 residuals remain OPEN. -/
theorem joint_equilibrium_flagship_with_capstone_PARTIAL
    {S I κ J P SG G : Type*} [Fintype S] [Nonempty S]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype SG]
    [Nonempty SG] [Fintype G] [DecidableEq G] [Nonempty G]
    {I2 κ2 J2 P2 : Type*}
    [Fintype I2] [DecidableEq I2] [Fintype κ2] [Fintype J2]
    [DecidableEq J2] [Nonempty I2] [Nonempty J2]
    (A : FinalCapstone.FinalAssumptions (S := S) (I := I)
      (κ := κ) (J := J) (P := P) (SG := SG) (G := G))
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I2 κ2 J2)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I2)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I2 P2 J2)
    (hs0 : s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
      (P := P2) par menu b)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    (0 < A.γ ∧ 0 ≤ A.lam ∧ A.lam < 1 ∧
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
            (Finset.univ \ {i}))) ∧
    (EndogenousFiniteHorizonExistence.GoodStates (P := P2) par menu b
        (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P2)
          par menu b) ∧
    (∀ S : Set (ESCBookBudgetDynamics.EndogenousState I2 P2 J2),
      EndogenousFiniteHorizonExistence.GoodStates (P := P2) par menu b S →
      S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P2)
        par menu b) ∧
    WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P2)
        par menu b
      = WholeDomainSuccessorClosure.PredecessorSet (P := P2) par menu b
          (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P2)
            par menu b) ∧
    0 < InvariantDomainAndTruncation.labourOf par s0 ∧
    (b.Kcmin ≤ s0.Kc ∧ b.cashMin ≤ s0.stocks.cash ∧
      b.reserveMin ≤ s0.stocks.reserve ∧
      s0.stocks.reserve ≤ s0.stocks.cash ∧ 0 ≤ s0.stocks.escrow) ∧
    (∀ T : ℕ, ∃ eq :
        DeterministicEndogenousEquilibrium.DeterministicEquilibrium
          (P := P2) par menu b T,
      eq.eq.state 0 = s0 ∧
      ∀ t : ℕ, t < T →
        DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state t) (eq.eq.sel t)
          = DeterministicEndogenousEquilibrium.investmentCash par
            (eq.eq.state t) (eq.eq.sel t) ∧
        FirmComputeInvestmentFunding.Funding
          (EndogenousDateConsistency.savingsAt par (eq.eq.state t)
            (eq.eq.sel t))
          (eq.eq.sel t).retained (eq.eq.sel t).alloc
          (DeterministicEndogenousEquilibrium.settlementCash par
            (eq.eq.state t) (eq.eq.sel t)) ∧
        eq.eq.price t
          = JointComputeFactorChoice.unitCost par.q par.a ∧
        par.θ * EndogenousDateConsistency.expenditureAt par
            (eq.eq.state t) (eq.eq.sel t)
          = par.γ * EndogenousDateConsistency.outputAt par
            (eq.eq.state t) (eq.eq.sel t) ∧
        VotedOwnership.Simplex (eq.eq.state t).x ∧
        (eq.eq.sel t).L = ∑ i, par.μ i * (eq.eq.state t).ℓ i ∧
        (eq.eq.sel t).L
          = EndogenousLabourAndHours.labourMap par
              (eq.eq.state t).toDynamicState
              (EndogenousDateConsistency.computeQty par
                (eq.eq.state t) (eq.eq.sel t).L)
              (eq.eq.sel t).L ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
            (eq.eq.sel t))
          (eq.eq.state t).toDynamicState (eq.eq.price t) ∧
        (eq.eq.state t)
          ∈ InvariantDomainAndTruncation.InvariantStates (P := P2)
            par menu b ∧
        EndogenousDateConsistency.DerivedRegime (P := P2) par b
          (eq.eq.state t) (eq.eq.sel t) ∧
        (eq.eq.state (t + 1)).K
          = (1 - par.δ) * (eq.eq.state t).K + (eq.eq.sel t).alloc ∧
        (eq.eq.state (t + 1)).Kc
          = (1 - DynamicComputeEquilibriumState.outflowRate par)
              * (eq.eq.state t).Kc
            + FundingPortfolioAndGoodsClosure.invCOf par.ph
                (FundingPortfolioAndGoodsClosure.fundsOf
                  (EndogenousDateConsistency.savingsAt par
                    (eq.eq.state t) (eq.eq.sel t))
                  (eq.eq.sel t).retained)
                (eq.eq.sel t).alloc ∧
        (eq.eq.state (t + 1)).x
          = ConstrainedShares.stepK (eq.eq.sel t).γi
              (eq.eq.sel t).lamUsed par.κ (eq.eq.state t).x ∧
        (∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc : ℝ) (w : ℝ)
            (r : ℝ),
          gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR
            par.θ (JointComputeFactorChoice.unitCost par.q par.a)
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).expenditure ∧
          alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).Rg
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).Rc
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).funds ∧
          JointGoodsLabourComputeClearing.JointClearing
            par.A par.α par.γ (eq.eq.state t).K (eq.eq.sel t).L C w r
            (JointComputeFactorChoice.unitCost par.q par.a) gc.1
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).invGoods
            (JointComputeFactorChoice.unitCost par.q par.a * gc.2)
            par.q par.a ∧
          C = EndogenousDateConsistency.computeQty par (eq.eq.state t)
            (eq.eq.sel t).L ∧
          DynamicOperatorMarketClearing.ClearsAt
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).cost
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).cap
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).req
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).inputs
            (JointComputeFactorChoice.unitCost par.q par.a * gc.2)
            (JointComputeFactorChoice.unitCost par.q par.a) gc.2 x ∧
          FirmComputeInvestmentFunding.Funding
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).savings
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).retained
            (EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).invGoods
            ((EndogenousDateConsistency.ctxOf par (eq.eq.state t)
              (eq.eq.sel t)).funds - alloc)) ∧
        0 < EndogenousDateConsistency.outputAt par (eq.eq.state t)
            (eq.eq.sel t) ∧
        (eq.eq.sel t).alloc
          = FundingPortfolioAndGoodsClosure.allocRequired par.θ
              (EndogenousDateConsistency.outputAt par (eq.eq.state t)
                (eq.eq.sel t))
              (EndogenousDateConsistency.expenditureAt par
                (eq.eq.state t) (eq.eq.sel t))
              (GoodsComputeResourceConstraint.resourceCostOf par.q par.a
                (EndogenousDateConsistency.computeQty par
                  (eq.eq.state t) (eq.eq.sel t).L)) ∧
        (∑ j, (eq.eq.sel t).x j)
          = EndogenousDateConsistency.computeQty par (eq.eq.state t)
              (eq.eq.sel t).L ∧
        (eq.eq.sel t).x
          ∈ OperatorBestResponseCorrespondence.supplyBR par.q
              (fun _ => par.a)
              (OperatorSupplyAttainability.capOf
                (eq.eq.state t).toDynamicState)
              (JointComputeFactorChoice.unitCost par.q par.a) ∧
        ((∀ i, 0 < par.μ i) → par.σ = 1 →
          par.κ = OwnershipShareMap.weightsOf par →
          (eq.eq.sel t).lamUsed
            = GovernanceFeedbackAndAmendment.lamUsed
                (eq.eq.state t).constitution (eq.eq.state t).x →
          HouseholdOptimalityBinding.Binding par (eq.eq.state t)
              (eq.eq.sel t) ∧
            (∑ i, par.μ i
                * EndogenousLabourAndHours.dividendIncome par
                    (eq.eq.state t).toDynamicState (eq.eq.sel t).L
                    (EndogenousDateConsistency.computeQty par
                      (eq.eq.state t) (eq.eq.sel t).L) i
              = ComputeAugmentedProduction.rentC par.A par.α par.γ
                  (eq.eq.state t).toDynamicState.K (eq.eq.sel t).L
                  (EndogenousDateConsistency.computeQty par
                    (eq.eq.state t) (eq.eq.sel t).L)
                * (eq.eq.state t).toDynamicState.K) ∧
            EndogenousDateConsistency.savingsAt par (eq.eq.state t)
                (eq.eq.sel t)
              = ∑ i, par.μ i
                  * (EndogenousIncomeExpenditureSaving.marginalSavingRate
                      (par.βi i)
                      (EndogenousDateConsistency.goodsReturn par
                        (eq.eq.state t) (eq.eq.sel t).L)
                    * EndogenousIncomeExpenditureSaving.incomeOf par
                        (eq.eq.state t).toDynamicState (eq.eq.sel t).L
                        (EndogenousDateConsistency.computeQty par
                          (eq.eq.state t) (eq.eq.sel t).L)
                        (eq.eq.sel t).D i) ∧
            OwnershipShareMap.weightsOf par = par.βi ∧ par.κ = par.βi ∧
            (eq.eq.state (t + 1)).x
              = OwnershipShareMap.shareSuccessor par
                  (eq.eq.state t).constitution (eq.eq.sel t).γi
                  (eq.eq.state t).x) ∧
        (∀ (e : ProductiveOwnershipEconomy I2) (Ve : e.Valid),
          e.lam = 1 →
          ∀ {K L w r γpath : ℕ → ℝ} {ell xsh : ℕ → I2 → ℝ},
            e.Equilibrium K L w r γpath ell xsh →
            IssuanceSettlement.settled e K xsh t
              = DeterministicEndogenousEquilibrium.settlementCash par
                  (eq.eq.state t) (eq.eq.sel t) →
            IssuanceSettlement.settled e K xsh t
                = EnterpriseInvest.invest e.δ (K t) (K (t + 1)) ∧
              IssuanceSettlement.settled e K xsh t
                = IntegratedIssuance.price e.δ (K t) * γpath t ∧
              IssuanceSettlement.settled e K xsh t
                = e.s * FactorPrices.output e.A e.α (K t) (L t) ∧
              0 < IssuanceSettlement.settled e K xsh t ∧
              PricedVote.pricedIssue (γpath t) 1
                  (ConstrainedShares.saveStep e.κ (xsh t))
                  (IssuanceSettlement.bid e K xsh t)
                = xsh (t + 1) ∧
              IssuanceSettlement.settled e K xsh t
                = DeterministicEndogenousEquilibrium.investmentCash par
                    (eq.eq.state t) (eq.eq.sel t))) ∧
    ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I2 P2 J2)
      (sel : ℕ → EndogenousDateConsistency.DerivedSelection J2),
      state 0 = s0 ∧
      ∀ t : ℕ,
        state t ∈
          InvariantDomainAndTruncation.InvariantStates (P := P2) par menu b ∧
        EndogenousDateConsistency.DerivedRegime (P := P2) par b
          (state t) (sel t) ∧
        FiniteHorizonComputeEquilibriumExistence.DateConsistency par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (state t) (sel t))
          (state t).toDynamicState ∧
        ComputeMarketClearingMap.ClearingSelection par
          (InvariantDomainAndTruncation.truncationOf par b)
          (EndogenousDateConsistency.ctxOf par (state t) (sel t))
          (state t).toDynamicState
          (JointComputeFactorChoice.unitCost par.q par.a) ∧
        EndogenousFiniteHorizonExistence.Step' (P := P2) par (sel t)
          (state t) (state (t + 1))) :=
  ⟨joint_equilibrium_flagship_PARTIAL A,
    JointEndogenousEquilibriumCapstone.joint_endogenous_equilibrium_capstone_PARTIAL
      par V menu b s0 hs0 hbK hbKc⟩

/-- **NEGATIVE (same model).** At the same package `A` where the
flagship headline gives the ownership successor on the simplex
above its floor, the regime excludes the concentration boundary
and the amendment cycle never settles: no constant constitution
date exists in this regime. -/
theorem flagship_boundary_corollary
    {S I κ J P SG G : Type*} [Fintype S] [Nonempty S]
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype κ]
    [Fintype J] [DecidableEq J] [Nonempty J] [Fintype SG]
    [Nonempty SG] [Fintype G] [DecidableEq G] [Nonempty G]
    (A : FinalCapstone.FinalAssumptions (S := S) (I := I)
      (κ := κ) (J := J) (P := P) (SG := SG) (G := G)) :
    A.lam ≠ 1 ∧
    (¬ ∃ T : ℕ, ∀ t ≥ T,
      InfiniteAmendmentCycles.cyclePath t
        = InfiniteAmendmentCycles.cyclePath T) ∧
    VotedOwnership.Simplex
        (OwnershipShareMap.shareSuccessor A.own.par A.own.con
          A.γ A.own.x0)
      ∧ ∀ i, (1 - GovernanceFeedbackAndAmendment.lamUsed
            A.own.con A.own.x0) * A.γ
          / (Fintype.card I : ℝ) / (1 + A.γ)
          ≤ OwnershipShareMap.shareSuccessor A.own.par
            A.own.con A.γ A.own.x0 i := by
  have h := joint_equilibrium_flagship_PARTIAL A
  obtain ⟨-, -, -, -, -, -, hcycle, -⟩ :=
    FinalCapstone.final_capstone A
  exact ⟨ne_of_lt h.2.2.1, hcycle.2.2.2, h.2.2.2.1⟩

/-- **Non-vacuity witness.** Stage 1290 `final_capstone_witness`
with the flagship headline applied at that package: the package
is inhabited at two holders and two states in the grant/floor
regime, with successor split `![3 / 8, 5 / 8]`, unit infinite
price and a constitution that moves at date zero. -/
theorem witness_concrete :
    ∃ A : FinalCapstone.FinalAssumptions (S := Fin 2) (I := Fin 2)
        (κ := Fin 1) (J := Fin 1) (P := Unit) (SG := Fin 2)
        (G := Fin 3),
      (0 < A.γ ∧ 0 ≤ A.lam ∧ A.lam < 1) ∧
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
      FinalCapstone.gov2C1 ≠ A.s0.constitution := by
  obtain ⟨A, hsucc, hfloor, hprice, hB, hs0, hgov, hne⟩ :=
    FinalCapstone.final_capstone_witness
  have h := joint_equilibrium_flagship_PARTIAL A
  exact ⟨A, ⟨h.1, h.2.1, h.2.2.1⟩, hsucc, hfloor, hprice, hB.1,
    hs0, hgov, hne⟩

/-- **Composed non-vacuity witness.** The composed theorem applied at
the Stage 1290 `final_capstone_witness` package and the Stage 1656
`witness_concrete` economy: regime facts at the package, kernel
goodness at the capstone economy, and a horizon-one deterministic
tuple starting at its witness state. -/
theorem composed_witness_concrete :
    ∃ (A : FinalCapstone.FinalAssumptions (S := Fin 2) (I := Fin 2)
          (κ := Fin 1) (J := Fin 1) (P := Unit) (SG := Fin 2)
          (G := Fin 3))
      (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      (0 < A.γ ∧ 0 ≤ A.lam ∧ A.lam < 1) ∧
      EndogenousFiniteHorizonExistence.GoodStates (P := Unit) par menu b
          (WholeDomainSuccessorClosure.SuccessorViabilityKernel
            (P := Unit) par menu b) ∧
      (∃ eq : DeterministicEndogenousEquilibrium.DeterministicEquilibrium
            (P := Unit) par menu b 1,
          eq.eq.state 0 = s0) := by
  obtain ⟨A, -, -, -, -, -, -, -⟩ :=
    FinalCapstone.final_capstone_witness
  obtain ⟨par, V, menu, b, s0, hbK, hbKc, hs0, -, -, -, -, -, -,
    -, -, -, -⟩ :=
    JointEndogenousEquilibriumCapstone.witness_concrete
  obtain ⟨hflag, hcap⟩ :=
    joint_equilibrium_flagship_with_capstone_PARTIAL A par V menu b s0
      hs0 hbK hbKc
  obtain ⟨eq, hstate0, -⟩ := hcap.2.2.2.2.2.2.1 1
  exact ⟨A, par, menu, b, s0, ⟨hflag.1, hflag.2.1, hflag.2.2.1⟩,
    hcap.1, eq, hstate0⟩

end JointEquilibriumFlagshipTheorem

#print axioms JointEquilibriumFlagshipTheorem.joint_equilibrium_flagship_PARTIAL
#print axioms JointEquilibriumFlagshipTheorem.joint_equilibrium_flagship_with_capstone_PARTIAL
#print axioms JointEquilibriumFlagshipTheorem.flagship_boundary_corollary
#print axioms JointEquilibriumFlagshipTheorem.witness_concrete
#print axioms JointEquilibriumFlagshipTheorem.composed_witness_concrete
