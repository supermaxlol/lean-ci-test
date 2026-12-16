/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteToInfinite
import TransversalityNoBubble
import StationaryIntegratedPath
import IntegratedConvergence
import ViabilityForever
import OwnershipCapstone
import UnequalPatienceLimit
import InfiniteEquilibrium

/-!
# Infinite capstone (Stage 1276)

Milestones 2 and 5 in one assembly: the ownership limit on the
infinite derived-context path, with every remaining assumption
listed in `InfiniteAssumptions` or in a leg hypothesis. Assembly
only; the one new proof step is regime matching —
`basin_shares_eq_sharePath` identifies the basin path's shares
with the Stage 1181/1259 share path under a constant issuance
regime, by induction on the Stage 1256 share step. No new
existence, convergence, transversality or viability analysis is
proved here.

**One named regime.** The ownership leg is stated in the grant
regime: constant issuance rate `γ > 0` and constant rule
`lam < 1` along the path, with the Stage 1249/1257
identification `par.κ = weightsOf par`. In that regime shares
converge to the unique interior stationary split, which then
equals the Stage 1273 stationary shares, with the explicit
floor `(1 - lam) * γ / card I / (1 + γ)` (Stage 1259
`limit_grant_interior`). The incompatible landed limit —
concentration under full pro rata `lam = 1` with unequal
patience — is not conjoined; it is the boundary leg of
`boundaries_m5`, evaluated at the Stage 1259 witness numbers.
The two regime hypotheses (constant `γ`, `lam` along the path;
the `κ` identification) are leg hypotheses, not fields of
`InfiniteAssumptions`, because the landed stationary witness
has zero issuance and does not expose its `κ` values: the
ownership leg is therefore not instantiated at the witness
economy, and is evaluated separately in `acceptance_tests_m5`
at the Stage 1259 numbers. That gap is stated, not papered
over.

**Results.**

* `InfiniteAssumptions`: the supplied primitive set — parameters
  and validity, governance menu, domain bounds with positive
  floors, a Stage 1273 stationary point, and a Stage 1274 basin
  around it. The basin is supplied: reduced-map monotonicity,
  crossing, continuity and the component gap clauses are its
  fields, unproved at general parameters (Stage 1274). The
  good-set closure remnant of Stages 1256/1271 does not enter:
  the basin path is already a derived-step path in the domain.
  Governance scope is the basin's eventual constancy of
  constitution and access at fixed menu; infinite-horizon
  amendment dynamics are Milestone 7, not here.
* `basinEquilibrium`: the basin path as a Stage 1271
  `InfiniteEndogenousEquilibrium`, clearing per date by Stage
  1255 `derived_clearing` at unit cost in the slack regime.
* `infinite_capstone` (headline): simultaneously, for that
  path — per-date literal Stage 1244 `DateConsistency` for the
  defined context and clearing selection (Stage 1271
  `limit_identification`); transversality derived for every
  type and the claim-price TVC (Stage 1272 `tvc_derived`), with
  claim price equal to fundamental value under the named
  pricing hypothesis (Stage 1272 `claim_price_fundamental`);
  componentwise convergence of the projection to the Stage
  1273 stationary aggregates with eventually constant
  constitution and access (Stage 1274 `integrated_converges`);
  the grant-regime ownership limit above, identified with the
  stationary shares; forever-viability iff the cumulative
  criterion with exact reserve (Stage 1275
  `viable_forever_iff_cumulative`, `reserve_criterion`),
  quantified over budgets — joining a budget to the path's
  dated stocks is not a landed identification and is not
  asserted; restriction to every finite horizon (Stage 1271
  `infinite_restricts_finite`).
* `acceptance_tests_m5`: one evaluated witness leg per stage
  1271–1275 and the M2 ownership limit, each cited from that
  stage's non-vacuity witness.
* `boundaries_m5` (NEGATIVE): retained boundaries, each cited —
  pointwise convergence is not uniform (1271
  `zero_filling_not_uniform`); without bounded positions the
  bubble clears and transversality fails (1272
  `bubble_without_tvc` at `β = 1/2`, `p0 = 1`); clearing is not
  convergence, the two-cycle persists (1274
  `clearing_not_convergence_integrated`); a permanent upkeep
  shock kills forever-viability at an explicit finite horizon
  (1275 witness); full pro rata concentrates ownership, the
  other regime (1259 witness, patient share tending to one);
  viability is not welfare (Stage 1204 `viability_not_welfare`
  at `ε = 1`); vote caps do not bound cash-flow concentration
  (Stage 1263 `boundaries_m2` exhibit, top share `3/5`,
  Herfindahl `11/25`, no decisive singleton under the cap). Named opens not formalised as legs: general
  CRRA/stochastic existence (Milestone 6), infinite-horizon
  governance cycles (Milestone 7), issuance-floor interior
  shares under an endogenous rule (Stage 1285),
  heterogeneous technology and input-price formation,
  entry-stable slack, identity and metering truth, invariant
  law and almost-sure survival, uniqueness across selection
  rules (Stage 1271 `selection_dependence`), basin globality,
  and the exact Stage 1021 identification (Stage 1271
  regression gap).
* `capstone_regressions`: finite-horizon restriction recovers
  the Stage 1256 equilibrium object at every `T`; the Stage
  1021 constant-saving-share economy keeps its existence,
  uniqueness and convergence in its own regime, stated as a
  separate-economy leg because no identification map to the
  derived context is proved; constant rent and upkeep recover
  the Stage 1275 witness budget viable forever at zero opening
  cash.
* `infinite_capstone_witness` (non-vacuity): the Stage 1273
  stationary witness economy with the Stage 1274 constant
  basin satisfies every field of `InfiniteAssumptions`, the
  capstone applies, and the convergence, transversality,
  price and finite-restriction legs are evaluated at unit
  stocks, labour `1/4`, compute quantity `1`, output `4`. The
  hypothesis table is in the stage note; the two ownership
  regime hypotheses are the named exception recorded above.

**Built on.** Stages 1271–1275, Milestone 2 capstone 1263 and
1259, Stage 1256 (equilibrium object, witness), Stage 1255
(derived clearing), Stage 1246 boundaries (cited through
1275/1204 legs), Stage 1021 (regression contrast).

**Status: PARTIAL.** Restricted model: slack price at unit
cost, identical operator technology, fixed menu, supplied
stationary point and basin, grant-regime ownership leg.
Draft, not yet compiled; CI is the first compiler. Manifest,
lakefile and axiom-log entries follow CI confirmation.

**Not claimed.** A complete economy; existence at general
parameters without the basin clauses; governed-family
coherence under backward induction; price discovery away from
unit cost; welfare optimality beyond the Stage 1272
sufficiency scope; any number about a real economy.
-/

noncomputable section

namespace InfiniteCapstone

open Finset Filter Topology
open scoped BigOperators
open DynamicComputeEquilibriumState
open EndogenousDateConsistency
open EndogenousFiniteHorizonExistence

variable {I κ J P : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Nonempty I] [Nonempty J]

/-- The supplied primitive set of the capstone: parameters and
validity, governance menu, domain bounds with positive floors,
a Stage 1273 stationary point and a Stage 1274 basin around it.
Each field carries its own type on its own line. The ownership
regime hypotheses are leg hypotheses of `infinite_capstone`,
for the reason recorded in the header. -/
structure InfiniteAssumptions where
  par : ComputeEquilibriumParams I κ J
  menu : GovernanceFeedbackAndAmendment.GovernanceMenu I
  b : InvariantDomainAndTruncation.DomainBounds
  V : ParamsValid par
  hbK : 0 < b.Kmin
  hbKc : 0 ≤ b.Kcmin
  st : StationaryIntegratedPath.StationaryIntegrated (P := P) par menu b
  B : IntegratedConvergence.Basin (P := P) par menu b st

#print axioms InfiniteCapstone.InfiniteAssumptions

/-- The basin path as an infinite endogenous equilibrium:
domain membership, regime and derived steps are basin fields;
clearing per date is Stage 1255 `derived_clearing` at unit
cost. -/
def basinEquilibrium
    (A : InfiniteAssumptions (I := I) (κ := κ) (J := J) (P := P)) :
    FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
      A.par A.menu A.b where
  state := A.B.state
  sel := A.B.sel
  price := fun _ =>
    JointComputeFactorChoice.unitCost A.par.q A.par.a
  inDomain := A.B.inDomain
  regime := A.B.regime
  clears := fun t =>
    EndogenousDateConsistency.derived_clearing A.par A.V A.menu
      A.b (A.B.state t) (A.B.sel t) (A.B.inDomain t) A.hbK
      A.hbKc (A.B.regime t)
  steps := A.B.step
  price_eq := fun _ => rfl

#print axioms InfiniteCapstone.basinEquilibrium

omit [DecidableEq J] [Nonempty I] in
/-- **Regime matching.** Under constant issuance rate and rule
along the basin path and the identification
`par.κ = weightsOf par`, the path's shares are exactly the
Stage 1181/1259 share path from the initial shares. Induction
on the share component of the Stage 1256 derived step. -/
theorem basin_shares_eq_sharePath
    (A : InfiniteAssumptions (I := I) (κ := κ) (J := J) (P := P))
    (γ lam : ℝ)
    (hγ : ∀ t, (A.B.sel t).γi = γ)
    (hlam : ∀ t, (A.B.sel t).lamUsed = lam)
    (hid : A.par.κ = OwnershipShareMap.weightsOf A.par) :
    ∀ t, (A.B.state t).x =
      UnequalPatienceComputeGE.sharePath γ lam
        (OwnershipShareMap.weightsOf A.par) (A.B.state 0).x t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hx := (A.B.step t).1.2.2.2.1
    rw [hγ t, hlam t, hid] at hx
    rw [hx, ih]
    rfl

#print axioms InfiniteCapstone.basin_shares_eq_sharePath

omit [DecidableEq J] in
/-- **Headline.** Milestones 2 and 5 joined in the restricted
model, in the grant regime named in the header: infinite
derived-clearing path with per-date consistency, derived
transversality and fundamental claim value under the pricing
hypothesis, projection convergence to the stationary
aggregates with eventually constant governance, ownership
shares converging to the unique interior stationary split
identified with the stationary shares, forever-viability iff
the cumulative criterion with exact reserve, and finite
restriction at every horizon. -/
theorem infinite_capstone
    (A : InfiniteAssumptions (I := I) (κ := κ) (J := J) (P := P)) :
    ∃ inf : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := P)
        A.par A.menu A.b,
      inf.state = A.B.state ∧ inf.sel = A.B.sel ∧
      (∀ t, inf.price t =
        JointComputeFactorChoice.unitCost A.par.q A.par.a) ∧
      (∀ t,
        FiniteHorizonComputeEquilibriumExistence.DateConsistency
            A.par
            (InvariantDomainAndTruncation.truncationOf A.par A.b)
            (ctxOf A.par (inf.state t) (inf.sel t))
            (inf.state t).toDynamicState ∧
          ComputeMarketClearingMap.ClearingSelection A.par
            (InvariantDomainAndTruncation.truncationOf A.par A.b)
            (ctxOf A.par (inf.state t) (inf.sel t))
            (inf.state t).toDynamicState (inf.price t)) ∧
      (∀ i, TransversalityNoBubble.HouseholdTVC A.par A.menu A.b
        inf i) ∧
      (∀ i, FiatNoBubble.TVC
        (TransversalityNoBubble.sdfOf A.par i)
        (TransversalityNoBubble.claimPrice A.par A.menu A.b
          inf)) ∧
      (∀ i, FiatNoBubble.Prices
          (TransversalityNoBubble.sdfOf A.par i)
          (TransversalityNoBubble.claimPrice A.par A.menu A.b inf)
          (TransversalityNoBubble.dividendOf A.par A.menu A.b
            inf) →
        (∀ t, 0 ≤ TransversalityNoBubble.dividendOf A.par A.menu
          A.b inf t) →
        ∀ t, HasSum (fun k =>
            TransversalityNoBubble.sdfOf A.par i (t + k + 1) *
              TransversalityNoBubble.dividendOf A.par A.menu A.b
                inf (t + k + 1))
          (TransversalityNoBubble.sdfOf A.par i t *
            TransversalityNoBubble.claimPrice A.par A.menu A.b
              inf t)) ∧
      Tendsto (fun t => (A.B.state t).K) atTop
          (𝓝 A.st.sStar.K) ∧
      Tendsto (fun t => (A.B.state t).Kc) atTop
          (𝓝 A.st.sStar.Kc) ∧
      (∀ i, Tendsto (fun t => (A.B.state t).x i) atTop
        (𝓝 (A.st.sStar.x i))) ∧
      (∀ i, Tendsto (fun t => (A.B.state t).ℓ i) atTop
        (𝓝 (A.st.sStar.ℓ i))) ∧
      (∀ j, Tendsto
        (fun t => (A.B.state t).stocks.serviceable j) atTop
        (𝓝 (A.st.sStar.stocks.serviceable j))) ∧
      Tendsto (fun t => (A.B.state t).stocks.cash) atTop
          (𝓝 A.st.sStar.stocks.cash) ∧
      Tendsto (fun t => (A.B.state t).stocks.reserve) atTop
          (𝓝 A.st.sStar.stocks.reserve) ∧
      Tendsto (fun t => (A.B.sel t).L) atTop (𝓝 A.st.sel.L) ∧
      (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        (A.B.state t).constitution = A.st.sStar.constitution) ∧
      (∃ N : ℕ, ∀ t : ℕ, N ≤ t →
        (A.B.state t).access = A.st.sStar.access) ∧
      (∀ γ lam : ℝ, 0 < γ → 0 ≤ lam → lam < 1 →
        (∀ t, (A.B.sel t).γi = γ) →
        (∀ t, (A.B.sel t).lamUsed = lam) →
        A.par.κ = OwnershipShareMap.weightsOf A.par →
        ∃ ss : I → ℝ, VotedOwnership.Simplex ss ∧
          ConstrainedShares.stepK γ lam
              (OwnershipShareMap.weightsOf A.par) ss = ss ∧
          (∀ i, Tendsto (fun t => (A.B.state t).x i) atTop
            (𝓝 (ss i))) ∧
          ss = A.st.sStar.x ∧
          ∀ i, (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ)
              ≤ ss i ∧ 0 < ss i) ∧
      (∀ (bud : ComputeFirmBudgetPath.Budget)
          (Kc I' δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop)
          (Bnd : ℝ),
        (∀ t, Kc (t + 1)
          = (1 - (δw t + δr t + δo t)) * Kc t + I' t) →
        (ViabilityForever.ViableForever bud Kc I' δw δr δo
            Clearing Bnd ↔
          (∀ t, Clearing t) ∧
          (∀ t, ∑ s ∈ Finset.range t,
              ComputeReplacementPolicy.shortfall Kc I' δw δr δo s
            ≤ Kc 0 - Bnd) ∧
          (∀ t, 0 ≤ bud.cash0
            + ∑ s ∈ Finset.range t, bud.net s) ∧
          ∀ t, bud.reserve t ≤ bud.cash t)) ∧
      (∀ (f : ℕ → ℝ) (R : ℝ),
        (∀ t, 0 ≤ R + ∑ s ∈ Finset.range t, f s) ↔
          BddAbove (Set.range fun t =>
            -(∑ s ∈ Finset.range t, f s)) ∧
            ViabilityForever.prefixDeficit f ≤ R) ∧
      ∀ T : ℕ, ∃ eq : EndogenousEquilibrium (P := P) A.par A.menu A.b T,
        eq.state = inf.state ∧ eq.sel = inf.sel ∧
        eq.price = inf.price := by
  refine ⟨basinEquilibrium A, rfl, rfl, fun _ => rfl, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro t
    exact ⟨(FiniteToInfinite.limit_identification A.par A.V
        A.menu A.b (basinEquilibrium A) A.hbK A.hbKc t).2.1,
      (FiniteToInfinite.limit_identification A.par A.V A.menu
        A.b (basinEquilibrium A) A.hbK A.hbKc t).2.2⟩
  · exact (TransversalityNoBubble.tvc_derived A.par A.V A.menu
      A.b (basinEquilibrium A)).1
  · exact (TransversalityNoBubble.tvc_derived A.par A.V A.menu
      A.b (basinEquilibrium A)).2
  · intro i hprice hdiv t
    exact TransversalityNoBubble.claim_price_fundamental A.par
      A.V A.menu A.b (basinEquilibrium A) i hprice hdiv t
  · obtain ⟨hK, hKc, hx, hℓ, hserv, hcash, hres, hL, hconst,
      hacc⟩ :=
      IntegratedConvergence.integrated_converges A.par A.menu
        A.b A.st A.B
    refine ⟨hK, hKc, hx, hℓ, hserv, hcash, hres, hL, hconst,
      hacc, ?_, ?_, ?_, ?_⟩
    · intro γ lam hγ hl0 hl1 hγt hlamt hid
      obtain ⟨ss, hss, hfix, hconv, -, -, hfloor⟩ :=
        UnequalPatienceLimit.limit_grant_interior A.par γ lam
          hγ hl0 hl1 (fun j => A.V.hβi j)
      have hsimplex : VotedOwnership.Simplex (A.B.state 0).x :=
        (A.B.inDomain 0).2.2.2.2.2.1
      have hpath := basin_shares_eq_sharePath A γ lam hγt hlamt
        hid
      have hlim : ∀ i, Tendsto (fun t => (A.B.state t).x i)
          atTop (𝓝 (ss i)) := by
        intro i
        have h := hconv (A.B.state 0).x hsimplex i
        exact h.congr fun t => by rw [hpath t]
      refine ⟨ss, hss, hfix, hlim, ?_, hfloor⟩
      funext i
      exact tendsto_nhds_unique (hlim i) (hx i)
    · intro bud Kc I' δw δr δo Clearing Bnd hKcstep
      exact ViabilityForever.viable_forever_iff_cumulative
        (b := bud) (Kc := Kc) (I := I') (δw := δw) (δr := δr)
        (δo := δo) (Clearing := Clearing) (B := Bnd) hKcstep
    · intro f R
      exact ViabilityForever.reserve_criterion f R
    · intro T
      exact FiniteToInfinite.infinite_restricts_finite A.par
        A.menu A.b (basinEquilibrium A) T

#print axioms InfiniteCapstone.infinite_capstone

/-- **Acceptance tests.** One evaluated witness leg per stage
1271–1275 and the Milestone 2 ownership limit, each cited from
that stage's non-vacuity witness: coherent finite family with
unit stocks (1271), derived transversality (1272), stationary
path at labour `1/4`, unit stocks, output `4` (1273), basin
convergence at rate `1 - δ` (1274), forever-viable witness
budget with exact reserve `2` (1275), interior stationary
shares with floor `1/20` in the grant regime (1259). -/
theorem acceptance_tests_m5 :
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      (∃ eq : ∀ T : ℕ, EndogenousEquilibrium (P := Unit) par menu b T,
        (∀ T : ℕ, (eq T).state 0 = s0) ∧
        ∀ (T T' t : ℕ), t ≤ min T T' →
          FiniteToInfinite.projState ((eq T).state t) =
            FiniteToInfinite.projState ((eq T').state t)) ∧
      s0.K = 1 ∧ s0.Kc = 1) ∧
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (_V : ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (eq : FiniteToInfinite.InfiniteEndogenousEquilibrium (P := Unit)
        par menu b),
      (∀ i, TransversalityNoBubble.HouseholdTVC par menu b eq
        i) ∧
      ∀ i, FiatNoBubble.TVC
        (TransversalityNoBubble.sdfOf par i)
        (TransversalityNoBubble.claimPrice par menu b eq)) ∧
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (st : StationaryIntegratedPath.StationaryIntegrated (P := Unit)
        par menu b),
      st.sel.L = 1 / 4 ∧ st.sStar.K = 1 ∧ st.sStar.Kc = 1) ∧
    (∃ (par : ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu
        (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (st : StationaryIntegratedPath.StationaryIntegrated (P := Unit)
        par menu b)
      (B : IntegratedConvergence.Basin (P := Unit) par menu b st),
      B.q = 1 - par.δ ∧
      Tendsto (fun t => (B.state t).K) atTop
        (𝓝 st.sStar.K) ∧
      Tendsto (fun t => (B.state t).Kc) atTop
        (𝓝 st.sStar.Kc)) ∧
    (ViabilityForever.ViableForever ViabilityForever.witnessBudget
        (fun _ => 4) (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0)
        (fun _ => 0) (fun _ => True) 4 ∧
      ViabilityForever.prefixDeficit
        (fun s => (-(1 / 2 : ℝ) ^ s)) = 2) ∧
    ∃ ss : Fin 2 → ℝ, VotedOwnership.Simplex ss ∧
      ConstrainedShares.stepK (1 / 4) (1 / 2)
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1)) ss = ss ∧
      ss 0 < ss 1 ∧
      ∀ i, (1 / 20 : ℝ) ≤ ss i ∧ 0 < ss i := by
  refine ⟨?_, ?_, ?_, ?_, ⟨ViabilityForever.viability_forever_witness.1,
      ViabilityForever.viability_forever_witness.2.1⟩,
    UnequalPatienceLimit.unequal_patience_witness.2.2.2.2.2⟩
  · obtain ⟨par, -, menu, b, -, s0, -, -, -, -, hcoh, -, hK,
      hKc⟩ := FiniteToInfinite.finite_to_infinite_witness
    exact ⟨par, menu, b, s0, hcoh, hK, hKc⟩
  · exact TransversalityNoBubble.transversality_witness.1
  · obtain ⟨par, -, menu, b, st, -, -, -, hL, -, -, hK, hKc,
      -⟩ := StationaryIntegratedPath.stationary_witness
    exact ⟨par, menu, b, st, hL, hK, hKc⟩
  · obtain ⟨par, -, menu, b, st, B, -, -, -, hq, -, hK, hKc⟩ :=
      IntegratedConvergence.convergence_witness
    exact ⟨par, menu, b, st, B, hq, hK, hKc⟩

#print axioms InfiniteCapstone.acceptance_tests_m5

/-- **NEGATIVE: boundaries of Milestone 5.** Pointwise is not
uniform; the bubble clears without bounded positions; clearing
is not convergence; a permanent upkeep shock kills
forever-viability; full pro rata concentrates ownership — the
regime the headline does not join; viability is not welfare.
Each leg cited to its stage NEGATIVE. -/
theorem boundaries_m5 :
    ((∀ t : ℕ, Tendsto
        (fun T : ℕ => if t ≤ T then (1 : ℝ) else 0)
        atTop (𝓝 1)) ∧
      ∀ T : ℕ, |(if T + 1 ≤ T then (1 : ℝ) else 0) - 1| = 1) ∧
    (FiatNoBubble.Prices (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => 1 * (1 / 2 : ℝ)⁻¹ ^ t) (fun _ => 0) ∧
      ¬ FiatNoBubble.TVC (fun t => (1 / 2 : ℝ) ^ t)
        (fun t => 1 * (1 / 2 : ℝ)⁻¹ ^ t)) ∧
    ¬ Tendsto
        (fun t => ComputeCapacityCycles.cycleK (1 / 2)
          (2 - 1 / 2) 1 2 t) atTop (𝓝 1) ∧
    (∃ T : ℕ, ¬ ComputeProjectViabilityPath.Viable
        ViabilityForever.witnessBudgetShocked (fun _ => 4)
        (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0) (fun _ => 0)
        (fun _ => True) 4 (2 + T)) ∧
    Tendsto (fun t =>
        UnequalPatienceComputeGE.sharePath (1 / 4) 1
          (OwnershipShareMap.weightsOf
            (OwnershipShareMap.witnessParamsOf 1))
          (![1 / 2, 1 / 2] : Fin 2 → ℝ) t 1) atTop (𝓝 1) ∧
    (∃ (bud : Unit → ComputeFirmBudgetPath.Budget)
      (cons : ℕ → ℝ),
      (∀ T, ComputeSystemViability.SystemViable bud
          (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          (fun _ => 0) (fun _ => True) 0 0 T) ∧
      ∀ t, cons t < 1) ∧
    (1 / 2 : ℝ) < ![3 / 5, 1 / 5, 1 / 5] 0 ∧
      CaptureConcentration.herf ![3 / 5, 1 / 5, 1 / 5]
        = 11 / 25 ∧
      ∀ i, ¬ VotingPower.Decisive
        (DynamicOwnershipVoteCaps.cappedWeights (2 / 5)
          ![3 / 5, 1 / 5, 1 / 5]) (1 / 2) {i} := by
  refine ⟨FiniteToInfinite.zero_filling_not_uniform,
    ⟨(TransversalityNoBubble.bubble_without_tvc
        (β := 1 / 2) (p0 := 1) (by norm_num) (by norm_num)
        (by norm_num)).1,
      (TransversalityNoBubble.bubble_without_tvc
        (β := 1 / 2) (p0 := 1) (by norm_num) (by norm_num)
        (by norm_num)).2.1⟩,
    (IntegratedConvergence.clearing_not_convergence_integrated
        (δc := 1 / 2) (Kcstar := 1) (Kc0 := 2) (M := 0)
        (by norm_num)).2,
    ?_,
    UnequalPatienceLimit.unequal_patience_witness.2.2.1,
    ComputeSystemViability.viability_not_welfare 1 one_pos,
    (OwnershipCapstone.boundaries_m2 (I := Fin 3) (κ := Fin 1)
      (J := Fin 1)).2.2.2.1⟩
  obtain ⟨T, hT, -⟩ :=
    ViabilityForever.viability_forever_witness.2.2.2
  exact ⟨T, hT⟩

#print axioms InfiniteCapstone.boundaries_m5

omit [DecidableEq J] in
/-- **Regressions.** Finite restriction recovers the Stage
1256 equilibrium object at every horizon; the Stage 1021
constant-saving-share economy retains existence and uniqueness
in its own regime, as a separate-economy leg with no
identification map asserted; the constant rent/upkeep witness
budget is viable forever. -/
theorem capstone_regressions
    (A : InfiniteAssumptions (I := I) (κ := κ) (J := J) (P := P)) :
    (∀ T : ℕ, ∃ eq : EndogenousEquilibrium (P := P) A.par A.menu A.b T,
      eq.state = A.B.state ∧ eq.sel = A.B.sel) ∧
    (∀ (μ m φ κw : I → ℝ) (A' α s δ lam K0 : ℝ) (i0 : I)
        (x0 : I → ℝ),
      LabourCorners.Hyp μ m φ A' α i0 → 0 < s → 0 < δ →
      δ < 1 → 0 ≤ lam → lam ≤ 1 → (∀ i, 0 < κw i) →
      0 < K0 → VotedOwnership.Simplex x0 →
      ∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
        InfiniteEquilibrium.InfEq μ m φ κw A' α s δ lam K L w
            r γ ℓ x ∧ K 0 = K0 ∧ x 0 = x0) ∧
    ViabilityForever.ViableForever ViabilityForever.witnessBudget
      (fun _ => 4) (fun _ => 1) (fun _ => 1 / 4) (fun _ => 0)
      (fun _ => 0) (fun _ => True) 4 := by
  refine ⟨fun T => ?_, fun μ m φ κw A' α s δ lam K0 i0 x0 H hs
      hδ hδ1 hl0 hl1 hκw h0 hx0 => ?_,
    ViabilityForever.viability_forever_witness.1⟩
  · obtain ⟨eq, hstate, hsel, -⟩ :=
      FiniteToInfinite.infinite_restricts_finite A.par A.menu
        A.b (basinEquilibrium A) T
    exact ⟨eq, hstate, hsel⟩
  · exact (InfiniteEquilibrium.exists_unique (μ := μ) (m := m)
      (φ := φ) (κ := κw) (A := A') (α := α) (s := s) (δ := δ)
      (lam := lam) (K0 := K0) (i0 := i0) H hs hδ hδ1 hl0 hl1
      hκw h0 hx0).1

#print axioms InfiniteCapstone.capstone_regressions

/-- **Non-vacuity witness.** The Stage 1273 stationary witness
economy with the Stage 1274 constant basin satisfies every
field of `InfiniteAssumptions`; the capstone applies and its
convergence, transversality, price and finite-restriction legs
evaluate at unit stocks. The ownership regime hypotheses are
not instantiated here — the witness selection has zero
issuance — and are evaluated in `acceptance_tests_m5` instead;
see the header. -/
theorem infinite_capstone_witness :
    ∃ A : InfiniteAssumptions (I := Fin 1) (κ := Fin 1)
        (J := Fin 1) (P := Unit),
      A.st.sel.L = 1 / 4 ∧ A.st.sStar.K = 1 ∧
      A.st.sStar.Kc = 1 ∧
      Tendsto (fun t => (A.B.state t).K) atTop (𝓝 1) ∧
      Tendsto (fun t => (A.B.state t).Kc) atTop (𝓝 1) ∧
      (∀ i, TransversalityNoBubble.HouseholdTVC A.par A.menu A.b
        (basinEquilibrium A) i) ∧
      (∀ t, (basinEquilibrium A).price t =
        JointComputeFactorChoice.unitCost A.par.q A.par.a) ∧
      ∀ T : ℕ, ∃ eq : EndogenousEquilibrium (P := Unit) A.par A.menu A.b T,
        eq.state = A.B.state ∧ eq.sel = A.B.sel := by
  obtain ⟨par, V, menu, b, st, hbK, hbKc, -, hL, -, -, hK, hKc,
    -⟩ := StationaryIntegratedPath.stationary_witness
  have hδ0 : 0 < par.δ := V.toValid.hδ
  have hδ1 : par.δ < 1 := V.toValid.hδ1
  let B : IntegratedConvergence.Basin (P := Unit) par menu b st :=
    { state := fun _ => st.sStar
      sel := fun _ => st.sel
      alloc := fun _ => par.δ
      q := 1 - par.δ
      inDomain := fun _ => st.inDomain
      regime := fun _ => st.regime
      step := fun _ => st.step_self
      reduced := by
        intro t
        show st.sStar.K = (1 - par.δ) * st.sStar.K + par.δ
        rw [hK]
        ring
      alloc_fix := by rw [hK]; ring
      map_mono := by
        intro a b' _ hab
        show (1 - par.δ) * a + par.δ ≤ (1 - par.δ) * b' + par.δ
        have h1 : (0 : ℝ) ≤ 1 - par.δ := by linarith
        linarith [mul_le_mul_of_nonneg_left hab h1]
      map_up := by
        intro K hKpos hKlt
        rw [hK] at hKlt
        show K < (1 - par.δ) * K + par.δ
        nlinarith [mul_pos hδ0 (sub_pos.mpr hKlt)]
      map_down := by
        intro K hKgt
        rw [hK] at hKgt
        show (1 - par.δ) * K + par.δ < K
        nlinarith [mul_pos hδ0 (sub_pos.mpr hKgt)]
      map_cont := by
        intro K _
        show ContinuousAt (fun K : ℝ => (1 - par.δ) * K + par.δ)
          K
        exact (continuousAt_const.mul continuousAt_id).add
          continuousAt_const
      map_contract := by
        intro K _
        show |(1 - par.δ) * K + par.δ - st.sStar.K|
          ≤ (1 - par.δ) * |K - st.sStar.K|
        rw [hK, show (1 - par.δ) * K + par.δ - 1
            = (1 - par.δ) * (K - 1) by ring, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - par.δ)]
      Kstar_pos := by rw [hK]; norm_num
      K_pos := fun _ => by rw [hK]; norm_num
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
  let A : InfiniteAssumptions (I := Fin 1) (κ := Fin 1)
      (J := Fin 1) (P := Unit) :=
    ⟨par, menu, b, V, hbK, hbKc, st, B⟩
  obtain ⟨-, -, -, -, -, -, -, -, hKlim, hKclim, -⟩ :=
    infinite_capstone A
  refine ⟨A, hL, hK, hKc, ?_, ?_,
    (TransversalityNoBubble.tvc_derived A.par A.V A.menu A.b
      (basinEquilibrium A)).1, fun _ => rfl, ?_⟩
  · rwa [hK] at hKlim
  · rwa [hKc] at hKclim
  · intro T
    obtain ⟨eq, hstate, hsel, -⟩ :=
      FiniteToInfinite.infinite_restricts_finite A.par A.menu
        A.b (basinEquilibrium A) T
    exact ⟨eq, hstate, hsel⟩

#print axioms InfiniteCapstone.infinite_capstone_witness

end InfiniteCapstone
