/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousStationaryConvergence

/-!
# Joint equilibrium stability (Stage 1654)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 44,
Stage 1654: `JointEquilibriumStability`. Separate draft; not
integrated into the formal library and not published. Classified
BRIDGE by the overlap audit: stability machinery exists and is
transported to the joint fixed point, not re-proved. The transport
used here is Stage 1330
`EndogenousStationaryConvergence.endogenous_stationary_converges`
(convergence of every component of a derived-basin path to the
Stage 1273 stationary tuple, at geometric rate, with the limit
identified) joined at the same allocation rule to Stage 1330
`basin_slope_sharp` (both endpoints of the slope region fail).
Stage 1016 `IntegratedStability.step_tendsto` / `varying_converge`
(share-path stability in the Stage 1024 economy) and Stage 1185
`ComputeTransitionStability.convergence` (goods/compute/share legs at
separate tuples) are not identified with the Stage 1273 tuple here;
no common state for the three stability results is supplied in the
base, and claiming one would overclaim the bridge. Draft 1594 is a
name only.

**Headline.** `joint_equilibrium_stability` composes, inside its
proof, Stage 1330 `endogenous_stationary_converges` and
`basin_slope_sharp` at one stationary tuple `st`, one derived basin
`D` and one off-stationary stock `K0`: goods and compute capital,
ownership shares, hours, cash, reserves and derived labour converge
to the stationary tuple, goods capital at geometric rate `D.q`, the
allocation converges to the stationary selection's allocation, the
stationary stock is a fixed point of the reduced map, every positive
limit of a reduced path is the stationary stock -- and, in the same
statement, slope `1 - par.δ + D.m = 1` makes the reduced map the
identity with no convergence from `K0`, while slope `-1` gives an
exact two-cycle with no convergence. Stability and its exact basin
boundary are one theorem, so the basin cannot be quoted wider than
the slope region `0 ≤ 1 - par.δ + D.m ≤ D.q < 1` that `D` carries.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, menu, domain bounds `b`, stationary tuple `st` | Supplied |
| Derived basin `D`: path, selections, affine allocation rule, slope region, exact affine gap steps with coefficients bounded by `D.q < 1`, eventual constitution/access constancy | Supplied structure (Stage 1330 `DerivedBasin` fields); deriving basin membership from primitives is not proved here |
| Off-stationary stock `K0 ≠ st.sStar.K` for the boundary legs | Supplied hypothesis |
| Convergence of all tuple components, geometric goods rate, allocation limit, reduced-map fixed point, limit identification | Derived (Stage 1330 `endogenous_stationary_converges` in the headline proof) |
| Failure at both slope endpoints: identity map, exact two-cycle | Derived (Stage 1330 `basin_slope_sharp` at `D.alloc`, in the headline proof) |
| Global stability from arbitrary initial states; derivation of the affine gap steps; identification with Stage 1016 share stability or Stage 1185 transition convergence; stability of the Stage 1656 capstone tuple beyond this stationary tuple | Not claimed; global basin remains PARTIAL |

**NEGATIVE.** `clearing_not_stability_NEGATIVE` is Stage 1330
`clearing_not_convergence_retained` (Stage 1185
`clearing_not_stability` transported): at boundary gain the compute
path satisfies its dated stock-flow recursion at every date yet is an
exact two-cycle and does not converge. Dated clearing at the joint
tuple does not imply stability; the slope/basin hypotheses are
load-bearing.

**Non-vacuity.** `witness_concrete` reuses Stage 1330
`derived_basin_witness`: at the Stage 1273 stationary instance the
constant path with constant allocation is a derived basin with rate
`1 - par.δ`, and goods, compute and allocation convergence hold at
concrete coordinates. Off-stationary basin membership is not
witnessed there and remains supplied.

**Status: PARTIAL (BRIDGE).** Local-to-basin stability of the joint
stationary tuple is proved as stated, with sharp slope boundary.
Global stability is not proved: the basin and its affine gap steps
are supplied structure, and no identification with the Stage 1016 or
Stage 1185 stability tuples is claimed.
-/

namespace JointEquilibriumStability

open Filter Topology

/-- **Headline (BRIDGE).** Stability of the joint stationary tuple
inside a derived basin, with exact boundary: every component
converges to the stationary tuple, goods capital geometrically, the
allocation to the stationary allocation, the stationary stock is the
unique positive reduced-path limit -- and both slope endpoints fail,
by identity map and by exact two-cycle, at the same allocation
rule. -/
theorem joint_equilibrium_stability {I κ J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (st : StationaryIntegratedPath.StationaryIntegrated (P := P)
      par menu b)
    (D : EndogenousStationaryConvergence.DerivedBasin (P := P) par menu b st)
    (K0 : ℝ) (hd : K0 ≠ st.sStar.K) :
    Tendsto (fun t => (D.state t).K) atTop (𝓝 st.sStar.K) ∧
    Tendsto (fun t => (D.state t).Kc) atTop (𝓝 st.sStar.Kc) ∧
    (∀ i : I, Tendsto (fun t => (D.state t).x i) atTop
      (𝓝 (st.sStar.x i))) ∧
    (∀ i : I, Tendsto (fun t => (D.state t).ℓ i) atTop
      (𝓝 (st.sStar.ℓ i))) ∧
    Tendsto (fun t => (D.state t).stocks.cash) atTop
      (𝓝 st.sStar.stocks.cash) ∧
    Tendsto (fun t => (D.state t).stocks.reserve) atTop
      (𝓝 st.sStar.stocks.reserve) ∧
    Tendsto (fun t => (D.sel t).L) atTop (𝓝 st.sel.L) ∧
    (∀ t : ℕ, |(D.state t).K - st.sStar.K|
      ≤ D.q ^ t * |(D.state 0).K - st.sStar.K|) ∧
    Tendsto (fun t => D.alloc (D.state t).K) atTop
      (𝓝 st.sel.alloc) ∧
    IntegratedConvergence.reducedMap par D.alloc st.sStar.K
      = st.sStar.K ∧
    (∀ (k : ℕ → ℝ) (L : ℝ), 0 < L →
      (∀ t : ℕ, k (t + 1)
        = IntegratedConvergence.reducedMap par D.alloc (k t)) →
      Tendsto k atTop (𝓝 L) → L = st.sStar.K) ∧
    (1 - par.δ + D.m = 1 →
      (∀ K : ℝ,
        IntegratedConvergence.reducedMap par D.alloc K = K) ∧
      ¬ Tendsto (fun _ : ℕ => K0) atTop (𝓝 st.sStar.K)) ∧
    (1 - par.δ + D.m = -1 →
      (∀ t : ℕ,
        st.sStar.K + (-1 : ℝ) ^ (t + 1) * (K0 - st.sStar.K)
          = IntegratedConvergence.reducedMap par D.alloc
            (st.sStar.K + (-1 : ℝ) ^ t * (K0 - st.sStar.K))) ∧
      ¬ Tendsto
          (fun t : ℕ => st.sStar.K + (-1 : ℝ) ^ t * (K0 - st.sStar.K))
          atTop (𝓝 st.sStar.K)) := by
  obtain ⟨hK, hKc, hx, hℓ, -, hcash, hres, hL, -, -, hrate, halloc,
    -, hfix, hlimid⟩ :=
    EndogenousStationaryConvergence.endogenous_stationary_converges (P := P)
      par menu b st D
  have halloc_fix : D.alloc st.sStar.K = par.δ * st.sStar.K :=
    D.alloc_at_star.trans
      (StationaryIntegratedPath.stationary_balances (P := P) par menu b st).1
  obtain ⟨hsharp1, hsharp2⟩ :=
    EndogenousStationaryConvergence.basin_slope_sharp par D.alloc D.m
      st.sStar.K K0 halloc_fix D.alloc_affine hd
  exact ⟨hK, hKc, hx, hℓ, hcash, hres, hL, hrate, halloc, hfix,
    hlimid, hsharp1, hsharp2⟩

/-- **NEGATIVE.** Clearing is not stability: dated stock-flow
recursion at every date with an exact two-cycle and no convergence
(Stage 1330 `clearing_not_convergence_retained`). -/
theorem clearing_not_stability_NEGATIVE {δc Kcstar Kc0 M : ℝ}
    (hd : Kc0 ≠ Kcstar) :
    (∀ t : ℕ, ComputeCapacityCycles.cycleK δc (2 - δc) Kcstar Kc0
          (t + 1)
        = (1 - δc)
            * ComputeCapacityCycles.cycleK δc (2 - δc) Kcstar Kc0 t
          + ComputeCapacityCycles.cycleI δc (2 - δc) Kcstar Kc0 t)
      ∧ ¬ Tendsto
          (fun t => ComputeCapacityCycles.cycleK δc (2 - δc)
            Kcstar Kc0 t)
          atTop (𝓝 Kcstar) :=
  EndogenousStationaryConvergence.clearing_not_convergence_retained
    (δc := δc) (Kcstar := Kcstar) (Kc0 := Kc0) (M := M) hd

/-- **Non-vacuity witness.** Stage 1330 `derived_basin_witness`: a
derived basin at concrete coordinates with convergence of goods,
compute and allocation. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (_V : DynamicComputeEquilibriumState.ParamsValid par)
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (st : StationaryIntegratedPath.StationaryIntegrated (P := Unit)
        par menu b)
      (D : EndogenousStationaryConvergence.DerivedBasin (P := Unit)
        par menu b st),
      st.sel.L = 1 / 4 ∧ st.sStar.K = 1 ∧ st.sStar.Kc = 1 ∧
      D.m = 0 ∧ D.q = 1 - par.δ ∧
      IntegratedConvergence.reducedMap par D.alloc 1 = 1 ∧
      IntegratedConvergence.reducedMap par D.alloc 2 = 2 - par.δ ∧
      Tendsto (fun t => (D.state t).K) atTop (𝓝 st.sStar.K) ∧
      Tendsto (fun t => (D.state t).Kc) atTop (𝓝 st.sStar.Kc) ∧
      Tendsto (fun t => D.alloc (D.state t).K) atTop
        (𝓝 st.sel.alloc) :=
  EndogenousStationaryConvergence.derived_basin_witness

end JointEquilibriumStability

#print axioms JointEquilibriumStability.joint_equilibrium_stability
#print axioms
  JointEquilibriumStability.clearing_not_stability_NEGATIVE
#print axioms JointEquilibriumStability.witness_concrete
