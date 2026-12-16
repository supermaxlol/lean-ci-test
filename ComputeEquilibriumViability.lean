/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonComputeEquilibriumExistence
import ComputeFeasibleStateInvariant
import ComputeEquilibriumMultiplicityBoundaries
import ComputeSystemViability
import PostShockComputeRecovery
import ComputeResilienceWelfareBoundary
import ComputeConstitutionalAmendments
import ComputeGovernanceAppeals
import ComputeTransitionStability
import OperatorBestResponseCorrespondence
import HouseholdBestResponseCorrespondence
import ContractGovernanceCorrespondence
import ComputeMarketClearingMap
import ComputeBudgetWalrasConsistency
import ComputeControllerPrivateBenefits
import ComputeAuditBudgetEquilibrium

/-!
# Compute equilibrium viability (Stage 1246)

The last stage of the programme, and deliberately not a capstone
restatement. Equilibrium (Stage 1244), viability (Stages
1156/1204) and recovery (Stage 1205) exist separately in the
base, with no joins between them: Stage 1244's own NEGATIVE
records that clearing at every date does not imply surviving,
and Stage 1205's recovery path has no link back to `Viable` at
all. This stage proves the three joins. When is a Stage 1244
equilibrium path viable to its horizon, in the cumulative form
Stages 1156/1204 derived? What does a governance decision —
an amendment changing the audit budget, a controller fee, appeal
financing — do to that viability, priced as a dated cost line
against slack? And does post-shock recovery re-enter the
viability kernel, by what date, with ownership drift stated
alongside rather than wished away? Acceptance and boundary
bundles close Wave 10 in the Stage 1216/1226 form, subordinate
to those joins. No complete-economy claim is made; the name is
viability of an equilibrium path, nothing more.

**The viability form.** Stage 1204's `ViabilityKernel` is a set
of system states for a supplied net-flow path: its shock-state
field is unused and the stocks enter as static bounds, so the
kernel does not know the Stage 1237 state type and this stage
does not pretend otherwise. Viability of an equilibrium is
stated through Stage 1156's `Viable` at the equilibrium's own
budget, compute-stock path, investment path and clearing
predicate, and the kernel appears where it honestly applies:
feasible equilibrium states lie in the kernel form of Stage
1238 `kernel_inside_feasible`, and recovery re-enters that form
at an explicit date. The budget and book persist along an
equilibrium path (Stage 1237 steps), so the budget in the
viability statement is the initial state's, and receipts are
the book's settled receipts at feasible states — clearing- and
recognition-pinned, the join Stage 1156 lacked.

**Supplied:** the floor `B`, the shared reserve where the
system form is used, the horizon, the terminal condition form,
the shock and policy paths in recovery, the governance cost
path, and every hypothesis Stage 1244 already names.
**Derived:** the equilibrium∩kernel criterion in cumulative
and financeable form, the preservation iff for a dated
governance cost line against `viabilitySlack`, the kernel
re-entry date, and the constant-case regressions.

**Results.**
* `viabilitySlack`: cash slack at a date — the smaller of
  opening cash plus cumulative net flow and that cash less the
  reserve earmarking, the two cumulative quantities Stage
  1156's criterion binds.
* `ViableEquilibrium`: a Stage 1244 equilibrium together with
  an investment path realising its compute-stock transitions
  and Stage 1156 viability at its own budget, stock path and
  clearing predicate. Data plus proof, no new economy bundle.
* `equilibrium_paths`: the investment path and budget
  persistence are extracted from an equilibrium's steps, not
  supplied — every equilibrium carries the paths viability is
  stated about.
* `viable_equilibrium_exists_iff_cumulative`: an equilibrium
  is viable to horizon `T` exactly when the cumulative
  shortfall, cumulative cash and reserve-integrity conditions
  hold along its path (Stage 1156 `viable_iff_cumulative`),
  with the financeable form (subscriptions cover construction,
  outside option and buffer at equilibrium receipts, Stage
  1156 `viable_financeable`), kernel membership of every
  feasible state on the path above the floor (Stage 1238), and
  the first failure date named when viability fails (Stage
  1156 `failure_date`).
* `governance_decision_preserves_viability`: booking a dated
  governance cost path on the maintenance line preserves
  viability exactly when cumulative cost fits inside
  `viabilitySlack` at every remaining date. The incidence legs
  are cited, none re-derived: amendment cost (Stage 1230),
  controller fee (Stage 1232), appeal financing (Stage 1234),
  the deterrence budget the amendment moves (Stage 1220), and
  the budget telescope the cost line enters (Stage 1243).
  Decision, then budget line, then kernel is the new join.
* `recovery_reenters_kernel`: the Stage 1205 recovery path
  re-enters the viability kernel by the explicit
  `recoveryTime` date against the band edge, under stated
  reserve conditions, with the refill trade-off priced (Stage
  1205 `reserve_refill_tradeoff`), ownership drift during
  recovery stated alongside (Stage 1205
  `ownership_drift_recovery`), and `recovery_not_restoration`
  retained: capital viability is restored, the distribution
  is not.
* `owrv_constant_regression`: constant-case equilibrium
  viability recovers Stage 1139 `sustainable_iff` through
  Stage 1156 `constant_case_1139` and Stage 1204
  `owrv_bridge_system`; the obsolescence shock empties the
  kernel (Stage 1139 `obsolete_unsustainable`); a singleton
  system with no shared reserve is Stage 1156 exactly (Stage
  1204 `singleton_recovers`).
* `acceptance_tests_wave10`: quantified headline legs of
  Stages 1237–1245, acceptance table in the stage note.
* `worked_example_viable_equilibrium`: the Stage 1186 numbers
  continued — stationary stock `Kc = 4` viable at floor `2`
  with slack computed by unfolding, one governance act priced
  against that slack, and one shock with its recovery
  re-entry date computed.
* `boundaries_wave10` (NEGATIVE): the wave's boundaries
  bundled — state is not equilibrium, feasible is not viable,
  invariant is not attracting, supply is not a function, no
  zero-price extension, no fake convexity, governance is not
  continuous, the clearing map is not a function, Walras is
  not clearing, par accounting breaks Walras, existence is
  not uniqueness and not viability, multiplicity is not
  identification failure — with retained opens named.
* `viability_not_stability` (NEGATIVE): a viable two-cycle
  that does not converge (Stage 1185 inside the kernel form)
  and viable systems with consumption below any positive
  bound (Stage 1204 `viability_not_welfare`, Stage 1206
  frontier alongside). Viability is survival, not stability
  and not welfare.

**Built on.** Stage 1244 (`FiniteHorizonEquilibrium`,
`finite_horizon_equilibrium_exists`,
`equilibrium_identification`, `stationary_regression`,
`existence_not_uniqueness`, `existence_not_viability`); Stage
1237 (`DynamicState`, `Step`, `StepWith`,
`state_projection_1024`, `stationary_state_embedding`); Stage
1238 (`FeasibleStates`, `feasible_nonempty_compact_convex`,
`feasible_invariant`, `kernel_inside_feasible`); Stages
1239–1241 (best-response correspondences, fixed-rule
determinacy); Stage 1242 (`ClearingSelection`,
`clearing_identification`); Stage 1243 (`walras_inequality`,
budget telescope); Stage 1245 (identified fibres — viability
of which equilibrium, when several share the observables);
Stage 1156 (`Viable`, `viable_iff_cumulative`,
`viable_financeable`, `failure_date`,
`finite_reserve_negative_upkeep`, `constant_case_1139`); Stage
1204 (`SystemViable`, `ViabilityKernel`,
`system_viable_iff_cumulative`, `kernel_monotone`,
`owrv_bridge_system`, `viability_not_welfare`,
`singleton_recovers`); Stage 1205 (`capital_recovery_path`,
`recoveryTime`, `reserve_refill_tradeoff`,
`ownership_drift_recovery`, `recovery_not_restoration`,
`repeated_shocks_no_recovery`); Stage 1206
(`resilience_frontier`, `no_free_resilience`); Stage 1139
(`sustainable_iff`, `obsolete_unsustainable`, the only OWRV
imported-module site, constant case only); governance cost legs
Stages 1220/1230/1232/1234; Stage 1185
(`clearing_not_stability`) and Stage 1162's cycle path.

**Status: PARTIAL.** Finite horizon, fixed constitution and
access within the horizon, supplied floor, reserve, shock and
cost paths, constant-case OWRV only. Retained opens:
endogenous amendment within the horizon, infinite horizon, an
invariant law for compute capital, ergodicity derivation, LP
duality under binding shared inputs, identity uniqueness in
the world, metering truth, almost-sure ruin, and every
hypothesis Stage 1244 names.

**Not claimed.** A complete economy, general equilibrium
existence, uniqueness, stability, welfare optimality, or any
number about a real economy.
-/

namespace ComputeEquilibriumViability

open Finset Filter Topology
open scoped Topology

variable {I κ J P ι : Type*} [Fintype I] [DecidableEq I] [Fintype κ]
  [Fintype J] [DecidableEq J] [Fintype ι]

/-- Cash slack at a date: the smaller of the two cumulative
quantities Stage 1156's viability criterion binds — opening
cash plus cumulative net flow before the date, and that cash
less the reserve earmarking. A dated cost line booked on
maintenance preserves both exactly when its cumulative cost
never exceeds this slack, which is
`governance_decision_preserves_viability`. -/
def viabilitySlack (b : ComputeFirmBudgetPath.Budget) (t : ℕ) :
    ℝ :=
  min (b.cash0 + ∑ s ∈ Finset.range t, b.net s)
    (b.cash0 + ∑ s ∈ Finset.range t, b.net s - b.reserve t)

#print axioms ComputeEquilibriumViability.viabilitySlack

/-- A viable equilibrium: a Stage 1244 finite-horizon
equilibrium, an investment path realising its compute-stock
transitions at the parameters' total outflow rate, and Stage
1156 viability at the initial state's budget (the budget
persists along the path, `equilibrium_paths`), the equilibrium
compute-stock path, that investment path, the equilibrium
clearing predicate and the supplied floor. The kernel form is
not folded into the definition: Stage 1204's kernel does not
know the Stage 1237 state type, and kernel membership of the
path's feasible states is proved in
`viable_equilibrium_exists_iff_cumulative` instead of
pretended. -/
def ViableEquilibrium
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation) (T : ℕ)
    (Terminal :
      DynamicComputeEquilibriumState.DynamicState I P → Prop)
    (B : ℝ) : Prop :=
  ∃ (eq : FiniteHorizonComputeEquilibriumExistence.FiniteHorizonEquilibrium (ι := ι) par tr T Terminal)
      (inv : ℕ → ℝ),
    (∀ t < T, (eq.state (t + 1)).Kc
      = (1 - DynamicComputeEquilibriumState.outflowRate par)
          * (eq.state t).Kc + inv t) ∧
    ComputeProjectViabilityPath.Viable (eq.state 0).budget
      (fun t => (eq.state t).Kc) inv (fun _ => par.δw)
      (fun _ => par.δr) (fun _ => par.δo)
      (fun t => ComputeMarketClearingMap.ClearingSelection par tr
        (eq.ctx t) (eq.state t) (eq.price t)) B T

#print axioms ComputeEquilibriumViability.ViableEquilibrium

omit [DecidableEq I] [DecidableEq J] in
/-- **The paths viability is stated about are extracted, not
supplied.** From an equilibrium's steps: an investment path
realising every compute-stock transition before the horizon,
and budget and book persistence at every date up to the
horizon. Stage 1237 steps carry both; this is the extraction
the viability criterion consumes. -/
theorem equilibrium_paths
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation) (T : ℕ)
    (Terminal :
      DynamicComputeEquilibriumState.DynamicState I P → Prop)
    (eq : FiniteHorizonComputeEquilibriumExistence.FiniteHorizonEquilibrium (ι := ι) par tr T Terminal) :
    ∃ inv : ℕ → ℝ,
      (∀ t < T, (eq.state (t + 1)).Kc
        = (1 - DynamicComputeEquilibriumState.outflowRate par)
            * (eq.state t).Kc + inv t) ∧
      (∀ t ≤ T, (eq.state t).budget = (eq.state 0).budget) ∧
      ∀ t ≤ T, (eq.state t).book = (eq.state 0).book := by
  have hex : ∀ t : ℕ, ∃ sel : DynamicComputeEquilibriumState.Selection,
      t < T → DynamicComputeEquilibriumState.StepWith par sel
        (eq.state t) (eq.state (t + 1)) := by
    intro t
    by_cases ht : t < T
    · obtain ⟨sel, hsel⟩ := eq.steps t ht
      exact ⟨sel, fun _ => hsel⟩
    · exact ⟨⟨0, 0, 0, 0, 0⟩, fun h => absurd h ht⟩
  choose sel hsel using hex
  refine ⟨fun t => (sel t).invC, fun t ht => ?_, ?_, ?_⟩
  · exact (hsel t ht).2.2.1
  · intro t ht
    induction t with
    | zero => rfl
    | succ n ih =>
      have hn : n < T := by omega
      rw [(hsel n hn).2.2.2.2.2.1, ih (by omega)]
  · intro t ht
    induction t with
    | zero => rfl
    | succ n ih =>
      have hn : n < T := by omega
      rw [(hsel n hn).2.2.2.2.2.2.1, ih (by omega)]

#print axioms ComputeEquilibriumViability.equilibrium_paths

omit [DecidableEq I] [DecidableEq J] in
/-- **Equilibrium viability is a cumulative condition
(headline join).** For a Stage 1244 equilibrium and an
investment path realising its compute-stock transitions —
extracted, not supplied, by `equilibrium_paths` — Stage 1156
viability at the equilibrium's own budget, stock path and
clearing predicate holds exactly when the cumulative
shortfall bound, the cumulative cash inequality and reserve
integrity hold along the path, the clearing leg being the
equilibrium's own selections. Receipts in the budget are the
book's settled receipts at every feasible state on the path,
so the cash leg is clearing- and recognition-pinned. The
financeable form prices the horizon in subscriptions; every
feasible state on the path above the floor lies in Stage
1204's kernel form; and when viability fails, Stage 1156
names the first failure date and the binding constraint. -/
theorem viable_equilibrium_exists_iff_cumulative
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (tr : ComputeFeasibleStateInvariant.Truncation) (T : ℕ)
    (Terminal :
      DynamicComputeEquilibriumState.DynamicState I P → Prop)
    (eq : FiniteHorizonComputeEquilibriumExistence.FiniteHorizonEquilibrium (ι := ι) par tr T Terminal)
    (inv : ℕ → ℝ)
    (hinv : ∀ t < T, (eq.state (t + 1)).Kc
      = (1 - DynamicComputeEquilibriumState.outflowRate par)
          * (eq.state t).Kc + inv t)
    (B : ℝ) :
    (ComputeProjectViabilityPath.Viable (eq.state 0).budget
        (fun t => (eq.state t).Kc) inv (fun _ => par.δw)
        (fun _ => par.δr) (fun _ => par.δo)
        (fun t => ComputeMarketClearingMap.ClearingSelection
          par tr (eq.ctx t) (eq.state t) (eq.price t)) B T ↔
      (∀ t ≤ T,
        ∑ s ∈ Finset.range t,
            ComputeReplacementPolicy.shortfall
              (fun t => (eq.state t).Kc) inv (fun _ => par.δw)
              (fun _ => par.δr) (fun _ => par.δo) s
          ≤ (eq.state 0).Kc - B) ∧
      (∀ t ≤ T, 0 ≤ (eq.state 0).budget.cash0
        + ∑ s ∈ Finset.range t, (eq.state 0).budget.net s) ∧
      ∀ t ≤ T, (eq.state 0).budget.reserve t
        ≤ (eq.state 0).budget.cash t) ∧
    (∀ S K R : ℝ, (eq.state 0).budget.cash0 = S - (K + R) →
      (ComputeProjectViabilityPath.Viable (eq.state 0).budget
          (fun t => (eq.state t).Kc) inv (fun _ => par.δw)
          (fun _ => par.δr) (fun _ => par.δo)
          (fun t => ComputeMarketClearingMap.ClearingSelection
            par tr (eq.ctx t) (eq.state t) (eq.price t)) B T ↔
        (∀ t ≤ T, B ≤ (eq.state t).Kc) ∧
        (∀ t ≤ T, (eq.state 0).budget.reserve t
          ≤ (eq.state 0).budget.cash t) ∧
        K + R + FormationLedgerCore.bufferNeeded
            ((List.range T).map (eq.state 0).budget.net) ≤ S)) ∧
    (∀ t ≤ T, B ≤ (eq.state t).Kc →
      (⟨(eq.state t).Kc, (eq.state t).K,
          (eq.state t).budget.cash0, PUnit.unit⟩ :
        ComputeSystemViability.SystemState PUnit)
        ∈ ComputeSystemViability.ViabilityKernel (S := PUnit)
          (eq.state t).budget.net B T) ∧
    (∀ t ≤ T, (eq.state t).budget.receipts
      = RecognisedReceipts.receipts (eq.state t).book) ∧
    (¬ ComputeProjectViabilityPath.Viable (eq.state 0).budget
        (fun t => (eq.state t).Kc) inv (fun _ => par.δw)
        (fun _ => par.δr) (fun _ => par.δo)
        (fun t => ComputeMarketClearingMap.ClearingSelection
          par tr (eq.ctx t) (eq.state t) (eq.price t)) B T →
      ∃ t ≤ T,
        ((t < T ∧ ¬ ComputeMarketClearingMap.ClearingSelection
            par tr (eq.ctx t) (eq.state t) (eq.price t)) ∨
          (eq.state t).Kc < B ∨
          (eq.state 0).budget.cash t < 0 ∨
          (eq.state 0).budget.cash t
            < (eq.state 0).budget.reserve t) ∧
        ∀ s < t, ¬ ((s < T ∧
            ¬ ComputeMarketClearingMap.ClearingSelection par tr
              (eq.ctx s) (eq.state s) (eq.price s)) ∨
          (eq.state s).Kc < B ∨
          (eq.state 0).budget.cash s < 0 ∨
          (eq.state 0).budget.cash s
            < (eq.state 0).budget.reserve s)) := by
  -- Extend the investment path beyond the horizon by the
  -- exact transition residual. `Viable` does not use its
  -- investment argument, and the cumulative shortfall sums
  -- range below `T`, where the extension agrees with `inv`;
  -- Stage 1156's criterion then applies verbatim.
  set inv' : ℕ → ℝ := fun t => (eq.state (t + 1)).Kc
    - (1 - DynamicComputeEquilibriumState.outflowRate par)
      * (eq.state t).Kc with hinv'
  have hagree : ∀ t < T, inv' t = inv t := by
    intro t ht
    have h := hinv t ht
    simp only [hinv']
    linarith
  have hKc : ∀ t, (fun t => (eq.state t).Kc) (t + 1)
      = (1 - ((fun _ => par.δw) t + (fun _ => par.δr) t
          + (fun _ => par.δo) t))
        * (fun t => (eq.state t).Kc) t + inv' t := by
    intro t
    simp only [hinv',
      DynamicComputeEquilibriumState.outflowRate]
    ring
  have hiff := ComputeProjectViabilityPath.viable_iff_cumulative
    (b := (eq.state 0).budget)
    (Kc := fun t => (eq.state t).Kc) (I := inv')
    (δw := fun _ => par.δw) (δr := fun _ => par.δr)
    (δo := fun _ => par.δo)
    (Clearing := fun t =>
      ComputeMarketClearingMap.ClearingSelection par tr
        (eq.ctx t) (eq.state t) (eq.price t))
    (B := B) hKc T
  have hshort : ∀ t ≤ T,
      (∑ s ∈ Finset.range t,
          ComputeReplacementPolicy.shortfall
            (fun t => (eq.state t).Kc) inv' (fun _ => par.δw)
            (fun _ => par.δr) (fun _ => par.δo) s)
        = ∑ s ∈ Finset.range t,
            ComputeReplacementPolicy.shortfall
              (fun t => (eq.state t).Kc) inv (fun _ => par.δw)
              (fun _ => par.δr) (fun _ => par.δo) s := by
    intro t ht
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_range] at hs
    unfold ComputeReplacementPolicy.shortfall
      ComputeReplacementPolicy.required
    rw [hagree s (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hc := hiff.mp h
      exact ⟨fun t ht => by rw [← hshort t ht]; exact hc.2.1 t ht,
        hc.2.2.1, hc.2.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      exact hiff.mpr ⟨fun t ht => eq.clears t ht,
        fun t ht => by rw [hshort t ht]; exact h1 t ht, h2, h3⟩
  · intro S K R hcash
    have hfin := ComputeProjectViabilityPath.viable_financeable
      (b := (eq.state 0).budget)
      (Kc := fun t => (eq.state t).Kc) (I := inv)
      (δw := fun _ => par.δw) (δr := fun _ => par.δr)
      (δo := fun _ => par.δo)
      (Clearing := fun t =>
        ComputeMarketClearingMap.ClearingSelection par tr
          (eq.ctx t) (eq.state t) (eq.price t))
      (B := B) S K R T hcash
    constructor
    · intro h
      have hc := hfin.mp h
      exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩
    · rintro ⟨h1, h2, h3⟩
      exact hfin.mpr ⟨fun t ht => eq.clears t ht, h1, h2, h3⟩
  · intro t ht hB
    exact ⟨hB, (eq.feasible t ht).2.1,
      fun s _ => (eq.feasible t ht).2.2.2.2.2.2.1 s⟩
  · intro t ht
    exact (eq.feasible t ht).2.2.2.2.2.1
  · intro h
    exact ComputeProjectViabilityPath.failure_date
      (b := (eq.state 0).budget)
      (Kc := fun t => (eq.state t).Kc) (I := inv)
      (δw := fun _ => par.δw) (δr := fun _ => par.δr)
      (δo := fun _ => par.δo)
      (Clearing := fun t =>
        ComputeMarketClearingMap.ClearingSelection par tr
          (eq.ctx t) (eq.state t) (eq.price t))
      (B := B) h

#print axioms ComputeEquilibriumViability.viable_equilibrium_exists_iff_cumulative

/-- A budget with a dated governance cost path booked on the
maintenance line: an amendment's audit spend, a controller
fee, appeal financing — every governance act in the base
reaches viability through a dated cost line of this form
(Stages 1230/1232/1234), and no other line moves. -/
def governanceBudget (b : ComputeFirmBudgetPath.Budget)
    (c : ℕ → ℝ) : ComputeFirmBudgetPath.Budget :=
  { b with maintenance := fun t => b.maintenance t + c t }

#print axioms ComputeEquilibriumViability.governanceBudget

omit [DecidableEq I] [Fintype κ] [DecidableEq J] [Fintype ι] in
/-- **A governance decision preserves viability exactly when
its cost fits the slack (headline join).** Booking a
non-negative dated cost path on the maintenance line of an
equilibrium's budget preserves Stage 1156 viability — same
clearing predicate, same stock path, same floor — exactly
when cumulative cost never exceeds `viabilitySlack` at any
date to the horizon. The decision itself is priced by the
cited incidence legs, none re-derived here: amendment cost
incidence (Stage 1230), controller fee incidence (Stage
1232), appeal financing (Stage 1234), the deterrence budget
an amendment moves (Stage 1220), and the budget telescope
the cost line enters (Stage 1243). Decision, then budget
line, then kernel: the join is the iff. -/
theorem governance_decision_preserves_viability
    (b : ComputeFirmBudgetPath.Budget)
    (Kc inv δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop)
    (B : ℝ) (T : ℕ) (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) :
    (ComputeProjectViabilityPath.Viable (governanceBudget b c)
        Kc inv δw δr δo Clearing B T ↔
      ComputeProjectViabilityPath.Viable b Kc inv δw δr δo
          Clearing B T ∧
        ∀ t ≤ T, ∑ s ∈ Finset.range t, c s
          ≤ viabilitySlack b t) ∧
    (∀ (ι' : Type*) [Fintype ι'] [DecidableEq ι']
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι')
        (c' : ComputeConstitutionalAmendments.Constitution),
      0 < m.penalty → 0 < m.unitCost →
      c'.auditBudget
        < m.unitCost * (∑ i, m.gain i) / m.penalty →
      ∀ alloc : ι' → ℝ,
        ComputeAuditBudgetEquilibrium.auditSpend m alloc
          ≤ c'.auditBudget →
        ∃ i, alloc i
            < ComputeAuditBudgetEquilibrium.requiredAudit m i ∧
          0 < m.gain i - alloc i * m.penalty ∧
          ∀ bound : ℝ, ∃ n : ℕ,
            bound < n * (m.gain i - alloc i * m.penalty)) ∧
    (∀ (b : ComputeFirmBudgetPath.Budget) (spend : ℝ) (t : ℕ),
      ({ b with maintenance :=
          fun s => b.maintenance s + spend } :
        ComputeFirmBudgetPath.Budget).net t = b.net t - spend ∧
      ({ b with maintenance :=
          fun s => b.maintenance s + spend } :
        ComputeFirmBudgetPath.Budget).cash (t + 1)
        = b.cash (t + 1) - (t + 1 : ℝ) * spend ∧
      ({ b with maintenance :=
          fun s => b.maintenance s + spend } :
        ComputeFirmBudgetPath.Budget).distributions
        = b.distributions ∧
      b.cash (t + 1) = b.cash t + b.receipts t
        + b.resaleProceeds t + b.financeIn t - b.inputCost t
        - b.wages t - b.maintenance t - b.capex t
        - b.distributions t) ∧
    (∀ {I' P' K' : Type*} [DecidableEq K']
        (c : ComputeControllerPrivateBenefits.Controller I')
        (L : ComputeEventRevenueLedger.RevenueLedger P' K')
        (lines : ComputeFirmBudgetPath.Budget) (t : ℕ)
        (_dV : ℝ),
      (lines.cash (t + 1)
          - ComputeControllerPrivateBenefits.feeAt c
              (ComputeEventRevenueLedger.ledgerReceipts L t)
        = lines.cash t + lines.receipts t
          + lines.resaleProceeds t + lines.financeIn t
          - lines.inputCost t - lines.wages t
          - (lines.maintenance t
            + ComputeControllerPrivateBenefits.feeAt c
                (ComputeEventRevenueLedger.ledgerReceipts
                  L t))
          - lines.capex t - lines.distributions t) ∧
      ∀ V : ℝ,
        (1 - c.stake)
            * (V - ComputeControllerPrivateBenefits.feeAt c
                (ComputeEventRevenueLedger.ledgerReceipts
                  L t))
          - (1 - c.stake) * V
        = -((1 - c.stake)
            * ComputeControllerPrivateBenefits.feeAt c
                (ComputeEventRevenueLedger.ledgerReceipts
                  L t))) ∧
    (∀ {ι' : Type*} [Fintype ι']
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι')
        (lines : ComputeFirmBudgetPath.Budget) (t : ℕ)
        (fee delay : ℝ),
      0 ≤ fee → 0 ≤ delay → 0 < m.penalty →
      (∀ i, 0 ≤ m.gain i) → 0 < m.unitCost →
      (∃ i, 0 < m.gain i) →
      (lines.cash (t + 1)
          - (fee
            + ComputeAuditBudgetEquilibrium.auditSpend m
                (ComputeAuditBudgetEquilibrium.requiredAudit m)
            + delay)
        = lines.cash t + lines.receipts t
          + lines.resaleProceeds t + lines.financeIn t
          - lines.inputCost t - lines.wages t
          - (lines.maintenance t
            + (fee
              + ComputeAuditBudgetEquilibrium.auditSpend m
                  (ComputeAuditBudgetEquilibrium.requiredAudit m)
              + delay))
          - lines.capex t - lines.distributions t) ∧
      0 < ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m) ∧
      ComputeAuditBudgetEquilibrium.auditSpend m
            (ComputeAuditBudgetEquilibrium.requiredAudit m)
          = m.unitCost * (∑ i, m.gain i) / m.penalty) ∧
    (∀ {ι' : Type*} [Fintype ι']
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι'),
      0 < m.penalty → (∀ i, 0 ≤ m.gain i) →
      0 ≤ m.unitCost →
      (ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m)
        ≤ m.budget ↔
        m.unitCost * (∑ i, m.gain i) / m.penalty
          ≤ m.budget) ∧
      ∀ i, m.gain i
          ≤ ComputeAuditBudgetEquilibrium.requiredAudit m i
            * m.penalty ∧
        ∀ a, m.gain i ≤ a * m.penalty →
          ComputeAuditBudgetEquilibrium.requiredAudit m i
            ≤ a) ∧
    ∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (σ : ℕ → DynamicComputeEquilibriumState.DynamicState
          I P),
      (∀ t, DynamicComputeEquilibriumState.Step par (σ t)
        (σ (t + 1))) →
      (∀ t, ∃ (ctx : ComputeMarketClearingMap.ClearingContext J ι) (p C : ℝ) (x : J → ℝ)
            (alloc : ℝ),
        ComputeBudgetWalrasConsistency.BudgetConsistent par
          ctx (σ t) t p C x alloc) →
      ∀ T : ℕ,
        (∀ t, (σ t).budget = (σ 0).budget
          ∧ (σ t).book = (σ 0).book) ∧
        (σ 0).budget.cash T + ∑ t ∈ Finset.range T,
            ((σ 0).budget.inputCost t + (σ 0).budget.wages t
              + (σ 0).budget.maintenance t
              + (σ 0).budget.capex t
              + (σ 0).budget.distributions t)
          = (σ 0).budget.cash0 + ∑ t ∈ Finset.range T,
              ((σ 0).budget.receipts t
                + (σ 0).budget.resaleProceeds t
                + (σ 0).budget.financeIn t) ∧
        ((σ 0).budget.Solvent T ↔
          ∀ t ≤ T, 0 ≤ (σ 0).budget.cash0
            + ∑ s ∈ Finset.range t, (σ 0).budget.net s) := by
  have hnet : ∀ t, (governanceBudget b c).net t = b.net t - c t := by
    intro t
    unfold governanceBudget ComputeFirmBudgetPath.Budget.net
    ring
  have hcash : ∀ t, (governanceBudget b c).cash t
      = b.cash t - ∑ s ∈ Finset.range t, c s := by
    intro t
    unfold ComputeFirmBudgetPath.Budget.cash
    rw [Finset.sum_congr rfl (fun s _ => hnet s),
      Finset.sum_sub_distrib]
    show b.cash0 + (∑ s ∈ Finset.range t, b.net s
        - ∑ s ∈ Finset.range t, c s)
      = b.cash0 + ∑ s ∈ Finset.range t, b.net s
        - ∑ s ∈ Finset.range t, c s
    ring
  have hreserve : ∀ t, (governanceBudget b c).reserve t
      = b.reserve t := by
    intro t
    rfl
  have hcumnn : ∀ t, 0 ≤ ∑ s ∈ Finset.range t, c s :=
    fun t => Finset.sum_nonneg fun s _ => hc s
  have hslack : ∀ t, viabilitySlack b t
      = min (b.cash t) (b.cash t - b.reserve t) := by
    intro t
    rfl
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨h.1, h.2.1, fun t ht => ?_, fun t ht => ?_⟩,
      fun t ht => ?_⟩
    · have h1 := h.2.2.1 t ht
      rw [hcash t] at h1
      linarith [hcumnn t]
    · have h1 := h.2.2.2 t ht
      rw [hreserve t, hcash t] at h1
      linarith [hcumnn t]
    · have h1 := h.2.2.1 t ht
      have h2 := h.2.2.2 t ht
      rw [hcash t] at h1
      rw [hreserve t, hcash t] at h2
      rw [hslack t]
      exact le_min (by linarith) (by linarith)
  · obtain ⟨h, hfit⟩ := h
    refine ⟨h.1, h.2.1, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hcash t]
      have h1 := hfit t ht
      rw [hslack t] at h1
      linarith [le_trans h1 (min_le_left _ _)]
    · rw [hreserve t, hcash t]
      have h1 := hfit t ht
      rw [hslack t] at h1
      linarith [le_trans h1 (min_le_right _ _)]
  · intro ι' _ _ m c' hpen hcost hbud alloc halloc
    exact (ComputeConstitutionalAmendments.amendment_cost_incidence.{_, 0} (ι := ι')).1 m c' hpen hcost
      hbud alloc halloc
  · intro b spend t
    exact (ComputeConstitutionalAmendments.amendment_cost_incidence.{_, 0} (ι := Fin 1)).2.2.2 b spend t
  · intro I' P' K' _ c L lines t dV
    exact ⟨(ComputeControllerPrivateBenefits.fee_incidence_dated.{_, _, _, 0} c L lines t dV).1,
      (ComputeControllerPrivateBenefits.fee_incidence_dated.{_, _, _, 0} c L lines t dV).2.1⟩
  · intro ι' _ m lines t fee delay hfee hdelay hF hg hc hex
    exact ⟨(ComputeGovernanceAppeals.appeal_financing.{0, _, 0}
        (I := PUnit.{1}) (ι := ι') m lines t fee delay hfee hdelay hF hg hc hex).1,
      (ComputeGovernanceAppeals.appeal_financing.{0, _, 0}
        (I := PUnit.{1}) (ι := ι') m lines t fee delay hfee hdelay hF hg hc hex).2.1,
      (ComputeGovernanceAppeals.appeal_financing.{0, _, 0}
        (I := PUnit.{1}) (ι := ι') m lines t fee delay hfee hdelay hF hg hc hex).2.2.1⟩
  · intro ι' _ m hF hg hc
    have h := ComputeAuditBudgetEquilibrium.deterrence_budget_exact m hF hg hc
    exact ⟨h.1, h.2.1⟩
  · intro par σ hstep hcons T
    exact ⟨(ComputeBudgetWalrasConsistency.budget_consistency_telescope.{_, _, _, _, _, 0, 0, 0, 0, 0} par σ hstep hcons T).1,
      (ComputeBudgetWalrasConsistency.budget_consistency_telescope.{_, _, _, _, _, 0, 0, 0, 0, 0} par σ hstep hcons T).2.1,
      (ComputeBudgetWalrasConsistency.budget_consistency_telescope.{_, _, _, _, _, 0, 0, 0, 0, 0} par σ hstep hcons T).2.2.2.1⟩

#print axioms ComputeEquilibriumViability.governance_decision_preserves_viability

/-- **Recovery re-enters the kernel (headline join).** Stage
1205's capital recovery path, from a post-shock stock below
the invariant band's lower edge, reaches any floor below that
edge by an explicit first date, and at that date the system
state lies in Stage 1204's viability kernel under the stated
reserve condition — the link back to `Viable` Stage 1205
lacked. The refill that pays for recovery is priced inside
the budget identity (Stage 1205 `reserve_refill_tradeoff`);
ownership drift during recovery and the failure of
restoration are stated alongside, not wished away: capital
viability is restored, the distribution is not. Repeated
bad states are the other side (Stage 1205
`repeated_shocks_no_recovery`). -/
theorem recovery_reenters_kernel {S I : Type*} [Fintype S]
    [Fintype I]
    (tech : ComputeTechnologyMarkovShocks.TechShock S)
    (π : StochasticComputeCapitalPolicy.Policy S) (h : ℕ → S)
    (Kc0 Ilo Ihi δlo δhi B K R : ℝ) (f : ℕ → ℝ) (T : ℕ)
    (hδlo : 0 < δlo) (hδle : δlo ≤ δhi) (hδhi : δhi < 1)
    (hδ : ∀ s, δlo ≤ ComputeTechnologyMarkovShocks.δcS tech s ∧
      ComputeTechnologyMarkovShocks.δcS tech s ≤ δhi)
    (hIlo : 0 ≤ Ilo) (hIhi : Ilo ≤ Ihi)
    (hI : ∀ s Kc, Ilo ≤ π s Kc ∧ π s Kc ≤ Ihi)
    (hK0 : 0 ≤ Kc0) (hbelow : Kc0 ≤ Ilo / δhi)
    (hB : B < Ilo / δhi) (hK : 0 ≤ K)
    (hres : ∀ u ≤ T, 0 ≤ R + ∑ s ∈ Finset.range u, f s) :
    (∃ t : ℕ, B ≤ StochasticComputeCapitalPolicy.pathKc
          tech π h Kc0 t ∧
        StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t
          ≤ Ihi / δlo ∧
        (⟨StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t,
            K, R, PUnit.unit⟩ :
          ComputeSystemViability.SystemState PUnit)
          ∈ ComputeSystemViability.ViabilityKernel
            (S := PUnit) f B T ∧
        ∀ s < t, StochasticComputeCapitalPolicy.pathKc
          tech π h Kc0 s < B) ∧
    (∀ (Kc : ℕ → ℝ) (Kstar ε : ℝ),
      (∃ t, |Kc t - Kstar| ≤ ε) →
      |Kc (PostShockComputeRecovery.recoveryTime Kc Kstar ε)
          - Kstar| ≤ ε ∧
        ∀ t, |Kc t - Kstar| ≤ ε →
          PostShockComputeRecovery.recoveryTime Kc Kstar ε
            ≤ t) ∧
    (∀ {S' : Type*} [Fintype S'] (μ L : S' → ℝ),
      MarkovStationary.Law μ → ∀ {kap Bnd : ℝ},
      0 ≤ kap → kap ≤ 1 → (∀ s, 0 ≤ L s) →
      (∀ s, L s ≤ Bnd) → 0 ≤ Bnd →
      ∀ (b : ComputeFirmBudgetPath.Budget) (t : ℕ) (r : ℝ),
      r ≤ b.reserve (t + 1) - b.reserve t →
      b.cash t ≤ b.cash (t + 1) →
      (∃ Rstar, 0 ≤ Rstar ∧ Rstar ≤ Bnd ∧
          ∀ R, ComputeReserveOptimization.reserveCost μ L kap
              Rstar
            ≤ ComputeReserveOptimization.reserveCost μ L kap
              R) ∧
        b.distributions t + b.capex t
            + (b.reserve (t + 1) - b.reserve t)
          = b.receipts t + b.resaleProceeds t + b.financeIn t
            - b.inputCost t - b.wages t - b.maintenance t
            - (b.cash (t + 1) - b.cash t) + b.reserveIn t
            - b.reserveDraw t ∧
        b.distributions t + b.capex t
          ≤ b.receipts t + b.resaleProceeds t + b.financeIn t
            - b.inputCost t - b.wages t - b.maintenance t
            - r + b.reserveIn t - b.reserveDraw t) ∧
    (∀ {I' : Type*} [Fintype I'] [Nonempty I'] {γ : ℝ}
        {β x0 : I' → ℝ} {i : I'},
      0 ≤ γ → (∀ j, 0 < β j) → VotedOwnership.Simplex x0 →
      0 < x0 i → (∀ j, j ≠ i → β j < β i) →
      ∀ (Kc : ℕ → ℝ) (Kstar : ℝ),
      Filter.Tendsto Kc Filter.atTop (nhds Kstar) →
      Filter.Tendsto Kc Filter.atTop (nhds Kstar) ∧
        Monotone (fun t =>
          UnequalPatienceComputeGE.sharePath γ 1 β x0 t i) ∧
        Filter.Tendsto (fun t =>
            UnequalPatienceComputeGE.sharePath γ 1 β x0 t i)
          Filter.atTop (nhds 1) ∧
        ∀ j, j ≠ i →
          Filter.Tendsto (fun t =>
              UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
            Filter.atTop (nhds 0) ∧
            (0 < x0 j → ∃ t,
              UnequalPatienceComputeGE.sharePath γ 1 β x0 t j
                < x0 j)) ∧
    (∀ {S' I' : Type*} [Fintype S'] [Fintype I']
        [Nonempty I'] {γ : ℝ} {β x0 : I' → ℝ} {i j : I'},
      0 ≤ γ → (∀ k, 0 < β k) → VotedOwnership.Simplex x0 →
      0 < x0 i → (∀ k, k ≠ i → β k < β i) → j ≠ i →
      0 < x0 j →
      ∀ (_tech : ComputeTechnologyMarkovShocks.TechShock S')
        (c : S' → ℝ) (_q u δh ρ : ℝ),
      0 < δh + ρ → ∀ (μ : S' → ℝ), MarkovStationary.Law μ →
      ∀ (s : S'), c s < u → 0 < μ s →
      ¬ Filter.Tendsto (fun t =>
          UnequalPatienceComputeGE.sharePath γ 1 β x0 t j)
          Filter.atTop (nhds (x0 j)) ∧
        0 < ComputeTechnologyMarkovShocks.scrapMass μ c u ∧
        max (HardwareObsolescenceShocks.V u δh ρ (c s)) 0
          = 0) ∧
    ∀ {S' : Type*} [Fintype S']
        (tech : ComputeTechnologyMarkovShocks.TechShock S')
        (π : StochasticComputeCapitalPolicy.Policy S')
        (h : ℕ → S') (Kc0 Iu δbad Kstar : ℝ),
      0 < δbad → δbad ≤ 1 →
      (∀ t, δbad
          ≤ ComputeTechnologyMarkovShocks.δcS tech (h t) ∧
        ComputeTechnologyMarkovShocks.δcS tech (h t) ≤ 1) →
      (∀ s Kc, 0 ≤ π s Kc ∧ π s Kc ≤ Iu) →
      0 ≤ Kc0 → Iu / δbad < Kstar →
      (∀ t, 0 ≤ StochasticComputeCapitalPolicy.pathKc tech π
            h Kc0 t ∧
          StochasticComputeCapitalPolicy.pathKc tech π h Kc0 t
            ≤ Iu / δbad
              + (1 - δbad) ^ t * (Kc0 - Iu / δbad)) ∧
        ∃ t, StochasticComputeCapitalPolicy.pathKc tech π h
            Kc0 t < Kstar := by
  obtain ⟨hband, hreach⟩ :=
    PostShockComputeRecovery.capital_recovery_path tech π h
      Kc0 Ilo Ihi δlo δhi hδlo hδle hδhi hδ hIlo hIhi hI hK0
      hbelow
  obtain ⟨t₀, ht₀, -⟩ := hreach (Ilo / δhi - B) (by linarith)
  have hex : ∃ t, B ≤ StochasticComputeCapitalPolicy.pathKc
      tech π h Kc0 t := ⟨t₀, by linarith⟩
  refine ⟨⟨Nat.find hex, Nat.find_spec hex,
    (hband (Nat.find hex)).2.1, ⟨Nat.find_spec hex, hK, hres⟩,
    fun s hs => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    exact Nat.find_min hex hs hcon
  · intro Kc Kstar ε hex'
    exact PostShockComputeRecovery.recoveryTime_spec Kc
      Kstar ε hex'
  · intro S' _ μ L hμ kap Bnd hκ0 hκ1 hL0 hLB hB b t r
      hrefill hcash
    exact PostShockComputeRecovery.reserve_refill_tradeoff
      hμ hκ0 hκ1 hL0 hLB hB b t r hrefill hcash
  · intro I' _ _ γ β x0 i hγ hβ hx0 hi0 hmax Kc Kstar hKc
    exact PostShockComputeRecovery.ownership_drift_recovery
      hγ hβ hx0 hi0 hmax Kc Kstar hKc
  · intro S' I' _ _ _ γ β x0 i j hγ hβ hx0 hi0 hmax hj hxj
      tech c q u δh ρ hr μ hμ s hs hμs
    exact PostShockComputeRecovery.recovery_not_restoration
      hγ hβ hx0 hi0 hmax hj hxj tech c q u δh ρ hr μ hμ s
      hs hμs
  · intro S' _ tech π h Kc0 Iu δbad Kstar hδbad hδbad1 hδ
      hI hK0 hU
    exact PostShockComputeRecovery.repeated_shocks_no_recovery tech π h Kc0 Iu δbad
      Kstar hδbad hδbad1 hδ hI hK0 hU

#print axioms ComputeEquilibriumViability.recovery_reenters_kernel

/-- **Constant-case regression to Stage 1139.** At constant
outflow rate, constant net receipts, no finance-in or
distributions, opening cash zero and floor at the initial
stock, equilibrium viability over every horizon forces the
Stage 1139 inequalities, the constant replacement path is
viable when rent covers upkeep, and the kernel form is
exactly Stage 1139 `sustainable_iff` — through Stage 1156
`constant_case_1139` at one project and Stage 1204
`owrv_bridge_system` at a system with shared reserve. The
obsolescence shock empties the kernel (Stage 1139
`obsolete_unsustainable`): an equilibrium-viability failure
exhibit, not a metaphor. A singleton system with no shared
reserve recovers Stage 1156 exactly. Constant case only;
no stochastic OWRV claim is made. -/
theorem owrv_constant_regression :
    (∀ {b : ComputeFirmBudgetPath.Budget} {Kc I δw δr δo : ℕ → ℝ}
        {Clearing : ℕ → Prop} {q B δ g r X : ℝ},
      (∀ t, Kc (t + 1)
        = (1 - (δw t + δr t + δo t)) * Kc t + I t) →
      (∀ t, δw t + δr t + δo t = δ) →
      (∀ t, b.capex t = q * I t) → 0 ≤ q →
      (∀ t, b.financeIn t = 0 ∧ b.distributions t = 0) →
      (∀ t, b.receipts t + b.resaleProceeds t - b.inputCost t
        - b.wages t - b.maintenance t = g) →
      (∀ t, Clearing t) → Kc 0 = B → b.cash0 = 0 →
      (∀ t, I t ≤ r) →
      ((∀ T, ComputeProjectViabilityPath.Viable b Kc I δw δr
          δo Clearing B T) → δ * B ≤ r ∧ q * δ * B ≤ g) ∧
      (q * δ * B ≤ g → (∀ t, Kc t = B) → (∀ t, I t = δ * B) →
        (∀ t, b.reserve t ≤ b.cash t) →
        ∀ T, ComputeProjectViabilityPath.Viable b Kc I δw δr
          δo Clearing B T) ∧
      (0 < q → 0 ≤ δ * B → 0 ≤ X → 0 ≤ r →
        ((OWRV.RecursiveViability.Kern
            (OWRVUpkeepBridge.projectSys q (δ * B) r X
              g)).Nonempty ↔ δ * B ≤ r ∧ q * (δ * B) ≤ g))) ∧
    (∀ {J : Type*} [Fintype J]
        (b : J → ComputeFirmBudgetPath.Budget)
        {Kc I δw δr δo : ℕ → ℝ} {Clearing : ℕ → Prop}
        {B R q δ g r X c' u : ℝ},
      (∀ t, Kc (t + 1)
        = (1 - (δw t + δr t + δo t)) * Kc t + I t) →
      (∀ t, δw t + δr t + δo t = δ) →
      (∀ t, (ComputeSystemViability.sysBudget b R).capex t
        = q * I t) → 0 ≤ q →
      (∀ t, (ComputeSystemViability.sysBudget b R).financeIn t
          = 0 ∧ (ComputeSystemViability.sysBudget b R).distributions t = 0) →
      (∀ t, (ComputeSystemViability.sysBudget b R).receipts t
          + (ComputeSystemViability.sysBudget b R).resaleProceeds t
          - (ComputeSystemViability.sysBudget b R).inputCost t
          - (ComputeSystemViability.sysBudget b R).wages t
          - (ComputeSystemViability.sysBudget b R).maintenance t = g) →
      (∀ t, Clearing t) → Kc 0 = B →
      (ComputeSystemViability.sysBudget b R).cash0 = 0 →
      (∀ t, I t ≤ r) → 0 < q → 0 ≤ δ → 0 < B → 0 ≤ X →
      0 ≤ r → c' - u < q * δ →
      ((∀ T, ComputeSystemViability.SystemViable b Kc I δw δr
          δo Clearing B R T) → δ * B ≤ r ∧ q * δ * B ≤ g) ∧
      (q * δ * B ≤ g → (∀ t, Kc t = B) → (∀ t, I t = δ * B)
        → (∀ t, (ComputeSystemViability.sysBudget b R).reserve t
          ≤ (ComputeSystemViability.sysBudget b R).cash t)
        → ∀ T, ComputeSystemViability.SystemViable b Kc I δw
            δr δo Clearing B R T) ∧
      ((OWRV.RecursiveViability.Kern
          (OWRVUpkeepBridge.projectSys q (δ * B) r X
            g)).Nonempty ↔ δ * B ≤ r ∧ q * (δ * B) ≤ g) ∧
      (∀ ρ : ℝ, 0 ≤ ρ → δ * B ≤ r → g = q * (δ + ρ) * B →
        (OWRV.RecursiveViability.Kern
          (OWRVUpkeepBridge.projectSys q (δ * B) r X
            g)).Nonempty) ∧
      OWRV.RecursiveViability.Kern
          (OWRVUpkeepBridge.projectSys q (δ * B) r X
            ((c' - u) * B)) = ∅) ∧
    (∀ {q δB r X g : ℝ}, 0 < q → 0 ≤ δB → 0 ≤ X → 0 ≤ r →
      ((OWRV.RecursiveViability.Kern
          (OWRVUpkeepBridge.projectSys q δB r X g)).Nonempty
        ↔ δB ≤ r ∧ q * δB ≤ g)) ∧
    (∀ {q δh B r X c' u : ℝ}, 0 < q → 0 ≤ δh → 0 < B →
      0 ≤ X → 0 ≤ r → c' - u < q * δh →
      OWRV.RecursiveViability.Kern
          (OWRVUpkeepBridge.projectSys q (δh * B) r X
            ((c' - u) * B)) = ∅) ∧
    ∀ (b : ComputeFirmBudgetPath.Budget)
      {Kc I δw δr δo : ℕ → ℝ} {Clearing : ℕ → Prop} {B : ℝ}
      (T : ℕ),
      ComputeSystemViability.SystemViable (fun _ : Unit => b)
          Kc I δw δr δo Clearing B 0 T
        ↔ ComputeProjectViabilityPath.Viable b Kc I δw δr δo
            Clearing B T := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b Kc I δw δr δo Clearing q B δ g r X hKc hrate
      hcapex hq hfin hnetg hclear hKc0 hcash0 hcap
    exact ComputeProjectViabilityPath.constant_case_1139
      (b := b) (Kc := Kc) (I := I) (δw := δw) (δr := δr)
      (δo := δo) (Clearing := Clearing) (q := q) (B := B)
      hKc hrate hcapex hq hfin hnetg hclear hKc0 hcash0 hcap
  · intro J _ b Kc I δw δr δo Clearing B R q δ g r X c' u hKc
      hrate hcapex hq hfin hnetg hclear hKc0 hcash0 hcap hq'
      hδ hB hX hr hshock
    exact ComputeSystemViability.owrv_bridge_system b hKc hrate
      hcapex hq hfin hnetg hclear hKc0 hcash0 hcap hq' hδ hB
      hX hr hshock
  · intro q δB r X g hq hd hX hr
    exact OWRVUpkeepBridge.sustainable_iff hq hd hX hr
  · intro q δh B r X c' u hq hδ hB hX hr hshock
    exact OWRVUpkeepBridge.obsolete_unsustainable hq hδ hB hX
      hr hshock
  · intro b Kc I δw δr δo Clearing B T
    exact ComputeSystemViability.singleton_recovers b T

#print axioms ComputeEquilibriumViability.owrv_constant_regression

/-- **Worked example.** The Stage 1186 numbers continued:
goods capital `8`, compute capital `4`, consumption `8`,
saving plus retained `6`. At the stationary compute stock
`4`, outflow rate `1 / 2` and replacement investment `2`, a
budget with unit net receipts and opening cash `3` is viable
at floor `2` over every horizon, with slack `3 + t` at date
`t` computed by unfolding. A governance act costing `1 / 2`
per date fits inside that slack at every date and preserves
viability by the headline iff. After a shock halving the
stock to `2`, the recovery path `4 - 2 * (1 / 2) ^ t`
re-enters the kernel at floor `7 / 2` first at date `2`. -/
theorem worked_example_viable_equilibrium :
    (∃ econ : EndogenousReproducingEconomy.ReproducingEconomy
        4 (1 / 2) (1 / 4) 1 (2 / 3) (1 / 2) (1 / 2) (1 / 2) 1 1
        2 (1 / 4) (fun _ => 1) (fun _ => 1)
        (fun b : Bool => if b then 5 / 6 else 1 / 2)
        (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 0)
        (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1),
      econ.eq.K = 8 ∧ econ.eq.Kc = 4 ∧ econ.eq.cons = 8 ∧
        econ.eq.savings + econ.eq.retained = 6) ∧
    (∀ T : ℕ, ComputeProjectViabilityPath.Viable
        (StochasticComputeSolvency.budgetOf (fun _ => 1) 3)
        (fun _ => 4) (fun _ => 2) (fun _ => 1 / 2)
        (fun _ => 0) (fun _ => 0) (fun _ => True) 2 T) ∧
    (∀ t : ℕ, viabilitySlack
        (StochasticComputeSolvency.budgetOf (fun _ => 1) 3) t
      = 3 + t) ∧
    viabilitySlack
        (StochasticComputeSolvency.budgetOf (fun _ => 1) 3) 0
      = 3 ∧
    viabilitySlack
        (StochasticComputeSolvency.budgetOf (fun _ => 1) 3) 2
      = 5 ∧
    (∀ T : ℕ, ComputeProjectViabilityPath.Viable
        (governanceBudget
          (StochasticComputeSolvency.budgetOf (fun _ => 1) 3)
          (fun _ => 1 / 2))
        (fun _ => 4) (fun _ => 2) (fun _ => 1 / 2)
        (fun _ => 0) (fun _ => 0) (fun _ => True) 2 T) ∧
    (∀ t : ℕ, (fun t => 4 - 2 * (1 / 2 : ℝ) ^ t) t ≤ 4) ∧
    (fun t => 4 - 2 * (1 / 2 : ℝ) ^ t) 0 = 2 ∧
    (fun t => 4 - 2 * (1 / 2 : ℝ) ^ t) 1 = 3 ∧
    (fun t => 4 - 2 * (1 / 2 : ℝ) ^ t) 2 = 7 / 2 ∧
    (∀ T : ℕ,
      (⟨(fun t => 4 - 2 * (1 / 2 : ℝ) ^ t) 2, 8, 3,
          PUnit.unit⟩ :
        ComputeSystemViability.SystemState PUnit)
        ∈ ComputeSystemViability.ViabilityKernel (S := PUnit)
          (fun _ => 1) (7 / 2) T) := by
  have hnet : ∀ t, (StochasticComputeSolvency.budgetOf
      (fun _ => 1) 3).net t = 1 := by
    intro t
    unfold StochasticComputeSolvency.budgetOf
      ComputeFirmBudgetPath.Budget.net
    norm_num
  have hcash : ∀ t, (StochasticComputeSolvency.budgetOf
      (fun _ => 1) 3).cash t = 3 + t := by
    intro t
    unfold ComputeFirmBudgetPath.Budget.cash
    rw [Finset.sum_congr rfl (fun s _ => hnet s)]
    simp [StochasticComputeSolvency.budgetOf]
  have hreserve : ∀ t, (StochasticComputeSolvency.budgetOf
      (fun _ => 1) 3).reserve t = 0 := by
    intro t
    exact ComputeSystemViability.budgetOf_reserve' _ _ _
  have hviable : ∀ T : ℕ, ComputeProjectViabilityPath.Viable
      (StochasticComputeSolvency.budgetOf (fun _ => 1) 3)
      (fun _ => 4) (fun _ => 2) (fun _ => 1 / 2)
      (fun _ => 0) (fun _ => 0) (fun _ => True) 2 T := by
    intro T
    refine ⟨fun _ _ => trivial, fun _ _ => by norm_num,
      fun t _ => by rw [hcash t]; positivity,
      fun t _ => by rw [hreserve t, hcash t]; positivity⟩
  have hslack : ∀ t : ℕ, viabilitySlack
      (StochasticComputeSolvency.budgetOf (fun _ => 1) 3) t
      = 3 + t := by
    intro t
    unfold viabilitySlack
    rw [Finset.sum_congr rfl (fun s _ => hnet s), hreserve t]
    simp [StochasticComputeSolvency.budgetOf]
  refine ⟨?_, hviable, hslack, by rw [hslack 0]; norm_num,
    by rw [hslack 2]; norm_num, ?_, ?_, by norm_num, by norm_num,
    by norm_num, ?_⟩
  · obtain ⟨econ, hK, -, hKc, hcons, hsave, -⟩ :=
      EndogenousReproducingEconomy.worked_example_wave4.2.2.2.2.2.2
    exact ⟨econ, hK, hKc, hcons, hsave⟩
  · intro T
    have h := (governance_decision_preserves_viability.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Fin 1)
      (ι := Fin 1)
      (StochasticComputeSolvency.budgetOf (fun _ => 1) 3)
      (fun _ => 4) (fun _ => 2) (fun _ => 1 / 2)
      (fun _ => 0) (fun _ => 0) (fun _ => True) 2 T
      (fun _ => 1 / 2) (fun _ => by norm_num)).1
    refine h.mpr ⟨hviable T, fun t _ => ?_⟩
    rw [hslack t]
    simp only [Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    linarith
  · intro t
    have hpow : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
    simp only []
    linarith
  · intro T
    refine ⟨by norm_num, by norm_num, fun u _ => ?_⟩
    simp only [Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    linarith

#print axioms ComputeEquilibriumViability.worked_example_viable_equilibrium

/-- **NEGATIVE: viability is not stability, and not
welfare.** The Stage 1185 two-cycle at outflow rate `1 / 2`
around stock `4` from `2` is viable at floor `2` over every
horizon — clearing by construction, stock in `{2, 6}`, unit
net receipts — and does not converge to `4`. And for every
positive bound a system viable over every horizon exists
with consumption below it (Stage 1204
`viability_not_welfare`), the Stage 1206 frontier pricing
the reserve that viability alone does not choose. Survival
is the whole content of the predicate. -/
theorem viability_not_stability :
    (∀ T : ℕ, ComputeProjectViabilityPath.Viable
        (StochasticComputeSolvency.budgetOf (fun _ => 1) 3)
        (ComputeCapacityCycles.cycleK (1 / 2) (2 - 1 / 2) 4 2)
        (ComputeCapacityCycles.cycleI (1 / 2) (2 - 1 / 2) 4 2)
        (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0)
        (fun _ => True) 2 T) ∧
    ¬ Filter.Tendsto
      (fun t => ComputeCapacityCycles.cycleK (1 / 2)
        (2 - 1 / 2) 4 2 t) Filter.atTop (nhds 4) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (b : Unit → ComputeFirmBudgetPath.Budget)
          (cons : ℕ → ℝ),
        (∀ T, ComputeSystemViability.SystemViable b
            (fun _ => 0) (fun _ => 0) (fun _ => 0)
            (fun _ => 0) (fun _ => 0) (fun _ => True) 0 0 T)
          ∧ ∀ t, cons t < ε) ∧
    (∀ {S' : Type*} [Fintype S'] [Nonempty S']
        [DecidableEq S'] (μ Y L : S' → ℝ),
      (∀ s, 0 ≤ μ s) → ∑ s, μ s = 1 →
      ∀ (kap : ℝ), 0 ≤ kap →
      ∀ (pol pol' :
          ComputeResilienceWelfareBoundary.ResiliencePolicy),
      pol'.poolPrem = pol.poolPrem →
      pol.reserve ≤ pol'.reserve →
      (ComputeResilienceWelfareBoundary.frontier μ Y L kap
          pol').2.1
        ≤ (ComputeResilienceWelfareBoundary.frontier μ Y L
            kap pol).2.1 ∧
      (ComputeResilienceWelfareBoundary.frontier μ Y L kap
          pol').2.2
        ≤ (ComputeResilienceWelfareBoundary.frontier μ Y L
            kap pol).2.2 ∧
      kap * pol.reserve ≤ kap * pol'.reserve ∧
      (ComputeResilienceWelfareBoundary.frontier μ Y L kap
          pol).1
        = (∑ s, μ s * Y s) - kap * pol.reserve - pol.poolPrem
          - ∑ s, μ s * max (L s - pol.reserve) 0 ∧
      (0 < kap → pol.reserve < pol'.reserve →
        (∀ s, L s ≤ pol.reserve) →
        (ComputeResilienceWelfareBoundary.frontier μ Y L kap
            pol').1
          < (ComputeResilienceWelfareBoundary.frontier μ Y L
              kap pol).1 ∧
        (ComputeResilienceWelfareBoundary.frontier μ Y L kap
            pol).2.1 = 0 ∧
        (ComputeResilienceWelfareBoundary.frontier μ Y L kap
            pol').2.1 = 0)) ∧
    ∀ {S' ι' : Type*} [Fintype S'] [Nonempty S']
        [DecidableEq S'] [Fintype ι'] (Y L : S' → ℝ)
        (kap : ℝ)
        (pol pol' :
          ComputeResilienceWelfareBoundary.ResiliencePolicy),
      (∀ s, ComputeResilienceWelfareBoundary.consAt Y L kap
          pol s
        ≤ ComputeResilienceWelfareBoundary.consAt Y L kap
            pol' s) →
      (∀ s, kap * (pol'.reserve - pol.reserve)
          + (pol'.poolPrem - pol.poolPrem)
        ≤ max (L s - pol.reserve) 0
          - max (L s - pol'.reserve) 0) ∧
      (pol'.reserve = pol.reserve →
        pol'.poolPrem = pol.poolPrem →
        ∀ s, ComputeResilienceWelfareBoundary.consAt Y L kap
            pol' s
          = ComputeResilienceWelfareBoundary.consAt Y L kap
              pol s) ∧
      (0 < kap → pol.reserve < pol'.reserve →
        pol.poolPrem ≤ pol'.poolPrem →
        (∀ s, L s ≤ pol.reserve) →
        ∀ s, ComputeResilienceWelfareBoundary.consAt Y L kap
            pol' s
          < ComputeResilienceWelfareBoundary.consAt Y L kap
              pol s) ∧
      ∀ (inc : ComputeLossIncidence.Incidence S' ι'),
        ComputeLossIncidence.Exhausts L inc →
        ∀ (_y : ComputeIncomeRiskSharing.Income S' ι')
          (τ : ComputeIncomeRiskSharing.Transfer S' ι'),
        ComputeIncomeRiskSharing.Balanced τ →
        ∀ s, ¬ ∑ k, inc k s < L s := by
  have hnet : ∀ t, (StochasticComputeSolvency.budgetOf
      (fun _ => 1) 3).net t = 1 := by
    intro t
    unfold StochasticComputeSolvency.budgetOf
      ComputeFirmBudgetPath.Budget.net
    norm_num
  have hcash : ∀ t, (StochasticComputeSolvency.budgetOf
      (fun _ => 1) 3).cash t = 3 + t := by
    intro t
    unfold ComputeFirmBudgetPath.Budget.cash
    rw [Finset.sum_congr rfl (fun s _ => hnet s)]
    simp [StochasticComputeSolvency.budgetOf]
  refine ⟨fun T => ?_,
    (ComputeTransitionStability.clearing_not_stability
      (δc := 1 / 2) (Kcstar := 4) (Kc0 := 2) (M := 1)
      (by norm_num)).2,
    ComputeSystemViability.viability_not_welfare, ?_, ?_⟩
  · refine ⟨fun _ _ => trivial, fun t _ => ?_,
      fun t _ => by rw [hcash t]; positivity,
      fun t _ => by
        rw [ComputeSystemViability.budgetOf_reserve', hcash t]
        positivity⟩
    have hform := (ComputeCapacityCycles.persistent_cycle
      (δ := 1 / 2) (Kstar := 4) (K0 := 2) (M := 1)
      (by norm_num) t).1
    rw [hform]
    have habs : |(-1 : ℝ) ^ t| = 1 := by simp
    have hx : (-1 : ℝ) ^ t ≤ 1 :=
      (abs_le.mp (le_of_eq habs)).2
    linarith
  · intro S' _ _ _ μ Y L hμnn hμ1 kap hκ pol pol' hprem hR
    exact ComputeResilienceWelfareBoundary.resilience_frontier μ Y L hμnn hμ1 hκ pol pol' hprem
      hR
  · intro S' ι' _ _ _ _ Y L kap pol pol' himprove
    exact ComputeResilienceWelfareBoundary.no_free_resilience Y L kap pol pol' himprove

#print axioms ComputeEquilibriumViability.viability_not_stability

omit [DecidableEq I] in
/-- **Acceptance tests for Wave 10.** Quantified headline
legs of Stages 1237–1245, cited not re-derived, in the
Stage 1216/1226 bundle form and subordinate to the three
joins above: the Stage 1024 projection of a dynamic path
(1237), truncated feasibility topology and invariance
(1238), operator and household best-response properties
(1239/1240), fixed-rule determinacy and finite governance
best responses (1241), the clearing correspondence (1242),
Walras consistency (1243), finite-horizon existence and
the stationary regression (1244), and identified fibres
with unique aggregates (1245). The acceptance table, with
supplied versus derived per leg, is in the stage note. -/
theorem acceptance_tests_wave10 :
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (_V : DynamicComputeEquilibriumState.ParamsValid par)
        (σ : ℕ → DynamicComputeEquilibriumState.DynamicState
          I P) (T : ℕ) (L w r γi : ℕ → ℝ),
      (∀ t, ∃ sel : DynamicComputeEquilibriumState.Selection,
        DynamicComputeEquilibriumState.StepWith par sel
          (σ t) (σ (t + 1)) ∧
        sel.L = L t ∧ sel.γi = γi t ∧ sel.lamUsed = par.lam ∧
        sel.invG = par.s * FactorPrices.output par.A par.α
          (σ t).K (L t)) →
      (∀ t ≤ T, 0 < (σ t).K) → (∀ t ≤ T, 0 < L t) →
      (∀ t ≤ T, ∀ i, 0 ≤ (σ t).ℓ i) →
      (∀ t ≤ T, ∀ i, HouseholdPlan.Intra (w t) (par.φ i)
        (par.m i + w t * (σ t).ℓ i) ((σ t).ℓ i)) →
      (∀ t ≤ T, w t = FactorPrices.wage par.A par.α
        ((σ t).K) (L t)) →
      (∀ t ≤ T, r t = FactorPrices.rent par.A par.α
        ((σ t).K) (L t)) →
      (∀ t < T, γi t = EnterpriseInvest.issueRate par.δ
        ((σ t).K)
        (EnterpriseInvest.invest par.δ ((σ t).K)
          ((σ (t + 1)).K))) →
      (∀ t ≤ T, VotedOwnership.Simplex (σ t).x) →
      par.toProductiveOwnershipEconomy.Finite T
        (fun t => (σ t).K) L w r γi (fun t => (σ t).ℓ)
        (fun t => (σ t).x)) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        {β p : ℝ} {x ℓ : I → ℝ}
        (_budget : ComputeFirmBudgetPath.Budget)
        (_constitution :
          ComputeConstitutionalAmendments.Constitution)
        (_access :
          ComputeParticipationAccessGovernance.AccessRegime
            I)
        (_book : RecognisedReceipts.DatedBook P),
      ConstrainedShares.saveStep par.κ x = x →
      (∀ eq : StationaryPartialDepreciationComputeGE.Wave4Eq
            par.A par.α par.γ par.uc β par.δ
            (DynamicComputeEquilibriumState.outflowRate par)
            par.lam par.ph p par.σ par.θ par.μ par.φ par.βi
            x ℓ par.m par.q par.a,
        ∃ s : DynamicComputeEquilibriumState.DynamicState
              I P,
          DynamicComputeEquilibriumState.Step par s s ∧
          s.K = eq.K ∧ s.Kc = eq.Kc ∧ s.x = x ∧ s.ℓ = ℓ ∧
          VotedOwnership.Simplex s.x ∧
          ∑ i, par.μ i * s.ℓ i = 1) ∧
      ∀ econ : EndogenousReproducingEconomy.ReproducingEconomy par.A par.α par.γ par.uc β
            par.δ
            (DynamicComputeEquilibriumState.outflowRate par)
            par.lam par.ph p par.σ par.θ par.μ par.φ par.βi
            x ℓ par.m par.q par.a,
        ∃ s : DynamicComputeEquilibriumState.DynamicState
              I P,
          DynamicComputeEquilibriumState.Step par s s ∧
          s.K = econ.eq.K ∧ s.Kc = econ.eq.Kc) ∧
    (∀ [Nonempty I]
        (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (_V : DynamicComputeEquilibriumState.ParamsValid par)
        (tr : ComputeFeasibleStateInvariant.Truncation),
      0 ≤ tr.Kmax → 0 ≤ tr.Kcmax → 0 < tr.pmin →
      tr.pmin ≤ tr.pmax →
      (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
          ×ˢ ComputeFeasibleStateInvariant.shareSet I
          ×ˢ ComputeFeasibleStateInvariant.PriceBox
            tr).Nonempty ∧
      IsCompact (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
        ×ˢ ComputeFeasibleStateInvariant.shareSet I
        ×ˢ ComputeFeasibleStateInvariant.PriceBox tr) ∧
      Convex ℝ (Set.Icc 0 tr.Kmax ×ˢ Set.Icc 0 tr.Kcmax
        ×ˢ ComputeFeasibleStateInvariant.shareSet I
        ×ˢ ComputeFeasibleStateInvariant.PriceBox tr) ∧
      (∀ s ∈ ComputeFeasibleStateInvariant.FeasibleStates (P := P)
            par tr,
        ∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
          (s.K, s.Kc, s.x, p) ∈ Set.Icc 0 tr.Kmax
            ×ˢ Set.Icc 0 tr.Kcmax
            ×ˢ ComputeFeasibleStateInvariant.shareSet I
            ×ˢ ComputeFeasibleStateInvariant.PriceBox tr) ∧
      0 < DynamicComputeEquilibriumState.outflowRate par ∧
      DynamicComputeEquilibriumState.outflowRate par < 1) ∧
    (∀ [Nonempty I]
        (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (_V : DynamicComputeEquilibriumState.ParamsValid par)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (s s' : DynamicComputeEquilibriumState.DynamicState
          I P),
      s ∈ ComputeFeasibleStateInvariant.FeasibleStates par
          tr →
      ∀ sel : DynamicComputeEquilibriumState.Selection,
      DynamicComputeEquilibriumState.StepWith par sel s s' →
      0 ≤ sel.γi → 0 ≤ sel.invG →
      sel.invG ≤ par.δ * tr.Kmax →
      0 ≤ sel.invC →
      sel.invC ≤ DynamicComputeEquilibriumState.outflowRate
          par * tr.Kcmax →
      ComputeFeasibleStateInvariant.GovRanges s'.constitution
          s'.access →
      s' ∈ ComputeFeasibleStateInvariant.FeasibleStates par
        tr) ∧
    (∀ (c cap : J → ℝ) (a : J → ι → ℝ) (X : ι → ℝ)
        (D : ℝ),
      (∀ j, 0 ≤ cap j) →
      (∃ x, CostBasedComputeDispatch.FeasibleDispatch cap a
        X D x) →
      (OperatorBestResponseCorrespondence.dispatchBR c cap a
          X D).Nonempty ∧
      Convex ℝ (OperatorBestResponseCorrespondence.dispatchBR
        c cap a X D) ∧
      IsClosed {pr : (J → ℝ) × (J → ℝ) | pr.2 ∈
        OperatorBestResponseCorrespondence.dispatchBR pr.1
          cap a X D} ∧
      IsCompact {x | CostBasedComputeDispatch.FeasibleDispatch cap a X D x}) ∧
    (∀ (q : ι → ℝ) (a : J → ι → ℝ) (cap : J → ℝ),
      (∀ j, 0 ≤ cap j) →
      (∀ p, (OperatorBestResponseCorrespondence.supplyBR q a
          cap p).Nonempty) ∧
      (∀ p, Convex ℝ
        (OperatorBestResponseCorrespondence.supplyBR q a cap
          p)) ∧
      IsClosed {pr : ℝ × (J → ℝ) | pr.2 ∈
        OperatorBestResponseCorrespondence.supplyBR q a cap
          pr.1} ∧
      ∀ (j₀ : J) (t : ℝ), 0 ≤ t → t ≤ cap j₀ →
        ∃ x ∈ OperatorBestResponseCorrespondence.supplyBR q
            a cap
            (HeterogeneousComputeOperators.unitCostOp q a
              j₀),
          x j₀ = t) ∧
    (∀ (A α γ K L _rent _wage pmin pmax : ℝ),
      0 < A → 0 < K → 0 < L → 0 < γ → γ < 1 →
      0 < pmin →
      (∀ p ∈ Set.Icc pmin pmax,
        OperatorBestResponseCorrespondence.firmDemandBR A α γ
            K L p
          = {FirmOptimalComputeDemand.Cstar A α γ K L p}) ∧
      ContinuousOn
        (fun p => FirmOptimalComputeDemand.Cstar A α γ K L p)
        (Set.Icc pmin pmax) ∧
      ∀ p, 0 < p →
        p * FirmOptimalComputeDemand.Cstar A α γ K L p
          = γ * ComputeAugmentedProduction.Y A α γ K L
              (FirmOptimalComputeDemand.Cstar A α γ K L
                p)) ∧
    (∀ {θ pmin pmax : ℝ}, 0 < θ → θ < 1 → 0 < pmin →
      (∀ p e, p ∈ Set.Icc pmin pmax → 0 < e →
        HouseholdBestResponseCorrespondence.householdDemandBR θ p e
          = {(HouseholdComputeDemand.goodsDemand θ e,
              HouseholdComputeDemand.computeDemand θ p e)} ∧
        HouseholdComputeDemand.goodsDemand θ e
            + p * HouseholdComputeDemand.computeDemand θ p e
          = e ∧
        p * HouseholdComputeDemand.computeDemand θ p e
          = θ * e) ∧
      ContinuousOn
        (fun pe : ℝ × ℝ =>
          (HouseholdComputeDemand.goodsDemand θ pe.2,
            HouseholdComputeDemand.computeDemand θ pe.1
              pe.2))
        (Set.Icc pmin pmax ×ˢ Set.Ioi 0)) ∧
    (∀ {Rg Rc F : ℝ}, 0 ≤ F →
      (Rc < Rg →
        HouseholdBestResponseCorrespondence.portfolioBR Rg Rc
            F = {F}) ∧
      (Rg < Rc →
        HouseholdBestResponseCorrespondence.portfolioBR Rg Rc
            F = {0}) ∧
      (Rg = Rc →
        HouseholdBestResponseCorrespondence.portfolioBR Rg Rc
            F = Set.Icc 0 F) ∧
      (HouseholdBestResponseCorrespondence.portfolioBR Rg Rc
          F).Nonempty ∧
      Convex ℝ (HouseholdBestResponseCorrespondence.portfolioBR Rg Rc F)) ∧
    (∀ {ι' K' : Type*} [Fintype ι'] [DecidableEq ι']
        [DecidableEq K']
        (m : ComputeAuditBudgetEquilibrium.AuditMarket ι')
        (reg : ComputeCommonModeAttestationEquilibrium.AttestationRegime ι') (kap : ℝ)
        (r : ContractGovernanceCorrespondence.RuleSpace ι'),
      ContractGovernanceCorrespondence.ruleAgreement r.1 m
          reg kap →
      0 < m.penalty → (∀ i, 0 ≤ m.gain i) →
      0 ≤ m.unitCost → reg.commonMode ≤ 1 →
      0 ≤ reg.indepErr → reg.indepErr < 1 →
      (ComputeAuditBudgetEquilibrium.auditSpend m
          (ComputeAuditBudgetEquilibrium.requiredAudit m)
        ≤ r.1.auditBudget ↔
        m.unitCost * (∑ i, m.gain i) / m.penalty
          ≤ r.1.auditBudget) ∧
      (reg.commonMode
          ≤ ComputeCommonModeAttestationEquilibrium.jointError reg r.1.attestK ∧
        ComputeCommonModeAttestationEquilibrium.jointError
            reg r.1.attestK
          = ComputeCommonModeAttestationEquilibrium.jointError reg reg.k) ∧
      ∀ w : ι' → ℝ,
        DynamicOwnershipVoteCaps.CapHolds r.1.voteCap
            r.1.quota w ↔
        DynamicOwnershipVoteCaps.CapHolds kap r.1.quota
          w) ∧
    (∀ {ι' : Type*} [Fintype ι'] [DecidableEq ι']
        (menu : Finset
          ComputeConstitutionalAmendments.Amendment)
        (accessMenu : Finset (Finset ι' × Finset ι'))
        (w : ι' → ℝ)
        (r : ContractGovernanceCorrespondence.RuleSpace ι'),
      (∀ i, 0 ≤ w i) →
      (ContractGovernanceCorrespondence.governanceBR menu
          accessMenu w r).Finite ∧
      ((ContractGovernanceCorrespondence.governanceBR menu
            accessMenu w r).Nonempty ↔
        (∃ a ∈ menu, ∃ S : Finset ι',
          ComputeConstitutionalAmendments.Amends w r.1 a
            S) ∨
        (∃ p ∈ accessMenu, ∃ S : Finset ι',
          ComputeParticipationAccessGovernance.AdmitsVote w
            r.2 S)) ∧
      IsClosed[⊥] (ContractGovernanceCorrespondence.governanceBR menu accessMenu w r)) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (ctx : ComputeMarketClearingMap.ClearingContext J ι)
        (s : DynamicComputeEquilibriumState.DynamicState
          I P),
      0 < par.A → 0 < par.α → 0 < par.γ → par.γ < 1 →
      0 < s.K → 0 < ctx.labour → 0 < par.θ → par.θ < 1 →
      0 < tr.pmin → 0 < ctx.expenditure →
      (∀ j, 0 ≤ ctx.cap j) → 0 ≤ ctx.funds →
      (∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
        (ComputeMarketClearingMap.excessDemand par ctx s
          p).Nonempty) ∧
      (∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
        Convex ℝ (ComputeMarketClearingMap.excessDemand par
          ctx s p)) ∧
      ∀ (u : ℕ → ℝ) (p : ℝ)
          (z : ℕ → ℝ × ℝ × ℝ × ℝ)
          (z0 : ℝ × ℝ × ℝ × ℝ),
        (∀ n, u n
          ∈ ComputeFeasibleStateInvariant.PriceBox tr) →
        p ∈ ComputeFeasibleStateInvariant.PriceBox tr →
        (∀ n, z n ∈ ComputeMarketClearingMap.excessDemand
          par ctx s (u n)) →
        Filter.Tendsto u Filter.atTop (nhds p) →
        Filter.Tendsto z Filter.atTop (nhds z0) →
        z0 ∈ ComputeMarketClearingMap.excessDemand par ctx s
          p) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (ctx : ComputeMarketClearingMap.ClearingContext J ι)
        (s : DynamicComputeEquilibriumState.DynamicState
          I P) (p : ℝ),
      0 < p →
      p = JointComputeFactorChoice.unitCost par.q par.a →
      0 ≤ ctx.invGoods → 0 ≤ ctx.savings →
      0 ≤ ctx.retained →
      (∀ j, ctx.cost j
        = HeterogeneousComputeOperators.unitCostOp
            ctx.inputPrice ctx.req j) →
      (∀ x ∈ OperatorBestResponseCorrespondence.supplyBR
            ctx.inputPrice ctx.req ctx.cap p,
        (∀ k, ∑ j, ctx.req j k * x j ≤ ctx.inputs k) ∧
        ∃ lam, CostBasedComputeDispatch.MeritOrder ctx.cost
            ctx.cap x lam ∧
          lam ≤ p ∧ ((∃ j, x j < ctx.cap j) → p = lam)) →
      (ComputeMarketClearingMap.ClearingSelection par tr ctx
          s p ↔
        p ∈ ComputeFeasibleStateInvariant.PriceBox tr ∧
        ∃ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ)
            (alloc w r : ℝ),
          gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR par.θ p ctx.expenditure ∧
          alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR ctx.Rg ctx.Rc ctx.funds ∧
          JointGoodsLabourComputeClearing.JointClearing
            par.A par.α par.γ s.K ctx.labour C w r p gc.1
            ctx.invGoods (p * gc.2) par.q par.a ∧
          DynamicOperatorMarketClearing.ClearsAt ctx.cost
            ctx.cap ctx.req ctx.inputs (p * gc.2) p gc.2
            x ∧
          FirmComputeInvestmentFunding.Funding ctx.savings
            ctx.retained ctx.invGoods
            (ctx.funds - alloc))) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (ctx : ComputeMarketClearingMap.ClearingContext J ι)
        (s : DynamicComputeEquilibriumState.DynamicState
          I P) (t : ℕ),
      0 < par.A → 0 < s.K → 0 < ctx.labour → 0 < par.γ →
      par.γ < 1 → 0 < tr.pmin →
      ∀ p ∈ ComputeFeasibleStateInvariant.PriceBox tr,
        JointComputeFactorChoice.unitCost par.q par.a ≤ p →
        ∀ z ∈ ComputeMarketClearingMap.excessDemand par ctx
            s p,
          (∀ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ)
              (alloc : ℝ),
            gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR par.θ p ctx.expenditure →
            C ∈ OperatorBestResponseCorrespondence.firmDemandBR par.A par.α par.γ s.K
                  ctx.labour p →
            x ∈ OperatorBestResponseCorrespondence.supplyBR
                ctx.inputPrice ctx.req ctx.cap p →
            alloc ∈ HouseholdBestResponseCorrespondence.portfolioBR ctx.Rg ctx.Rc ctx.funds →
            ComputeBudgetWalrasConsistency.BudgetConsistent
              par ctx s t p C x alloc) →
          ComputeBudgetWalrasConsistency.walrasValue p z
            ≤ 0) ∧
    (∀ [Nonempty I]
        (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (_V : DynamicComputeEquilibriumState.ParamsValid par)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (T : ℕ)
        (Terminal : DynamicComputeEquilibriumState.DynamicState I P → Prop)
        (ctx : ℕ → ComputeMarketClearingMap.ClearingContext J ι)
        (s0 : DynamicComputeEquilibriumState.DynamicState
          I P),
      s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates par
          tr →
      0 < par.θ → par.θ < 1 → 0 < tr.pmin →
      tr.pmin ≤ tr.pmax →
      (∀ (t : ℕ)
          (s : DynamicComputeEquilibriumState.DynamicState
            I P),
        s ∈ ComputeFeasibleStateInvariant.FeasibleStates par
            tr →
        s.constitution = s0.constitution →
        s.access = s0.access →
        0 < s.K ∧ FiniteHorizonComputeEquilibriumExistence.DateConsistency par tr (ctx t) s) →
      (∀ s : DynamicComputeEquilibriumState.DynamicState
            I P,
        s ∈ ComputeFeasibleStateInvariant.FeasibleStates par
            tr →
        Terminal s) →
      ∃ eq : FiniteHorizonComputeEquilibriumExistence.FiniteHorizonEquilibrium (ι := ι) par tr T Terminal,
        eq.state 0 = s0 ∧ eq.ctx = ctx) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (Terminal : DynamicComputeEquilibriumState.DynamicState I P → Prop)
        (s : DynamicComputeEquilibriumState.DynamicState
          I P) (p : ℝ)
        (ctx : ComputeMarketClearingMap.ClearingContext
          J ι),
      s ∈ ComputeFeasibleStateInvariant.FeasibleStates par
          tr →
      DynamicComputeEquilibriumState.Step par s s →
      p ∈ ComputeFeasibleStateInvariant.PriceBox tr →
      ComputeMarketClearingMap.ClearingSelection par tr ctx
          s p →
      Terminal s →
      (∀ T : ℕ,
        ∃ eq : FiniteHorizonComputeEquilibriumExistence.FiniteHorizonEquilibrium (ι := ι) par tr T Terminal,
          eq.state = (fun _ => s) ∧ eq.price = (fun _ => p) ∧
          eq.ctx = (fun _ => ctx)) ∧
      ∀ (A α β γ uc K C : ℝ), 0 < A → 0 < α → 0 < β →
        0 < γ → γ < 1 → α + γ < 1 → 0 < uc → 0 < K →
        0 < C →
        uc * C
            = γ * ComputeAugmentedProduction.Y A α γ K 1 C →
        K = α * β * (1 - γ)
            * ComputeAugmentedProduction.Y A α γ K 1 C →
        K = StationaryProductiveComputePath.KsC A α β γ uc ∧
        C = StationaryProductiveComputePath.Cs A α β γ
          uc) ∧
    (∀ {α β P' O : Type*} (obs : α → β) (f : P' → O)
        (a : α) (p₀ : P'),
      a ∈ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet obs (obs a) ∧
      (∀ b, b ∈ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet obs (obs a) ↔ obs b = obs a) ∧
      (ComputeEquilibriumMultiplicityBoundaries.ParameterIdentified f p₀ ↔
        ∀ p ∈ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet f (f p₀), p = p₀)) ∧
    (∀ (A α β γ uc K C K' C' : ℝ), 0 < A → 0 < α →
      0 < β → 0 < γ → γ < 1 → α + γ < 1 → 0 < uc →
      0 < K → 0 < C → 0 < K' → 0 < C' →
      uc * C = γ * ComputeAugmentedProduction.Y A α γ K 1
          C →
      K = α * β * (1 - γ)
          * ComputeAugmentedProduction.Y A α γ K 1 C →
      uc * C' = γ * ComputeAugmentedProduction.Y A α γ K' 1
          C' →
      K' = α * β * (1 - γ)
          * ComputeAugmentedProduction.Y A α γ K' 1 C' →
      K = K' ∧ C = C') ∧
    ∀ {S' J' : Type*} [Fintype S'] [Fintype J']
        (d : J' → StateContingentComputeClaims.Claim S')
        (ψ : S' → ℝ),
      ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet
          (fun φ : S' → ℝ => fun j =>
            StateContingentComputeClaims.priceOf φ (d j))
          (fun j => StateContingentComputeClaims.priceOf ψ
            (d j))
        = {φ | ∃ η : S' → ℝ,
            (∀ j, StateContingentComputeClaims.priceOf η
                (d j) = 0) ∧
            φ = fun s => ψ s + η s} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro par V σ T L w r γi hsel hK hL hℓ hhours hwage
      hrent hissue hsimplex
    exact (DynamicComputeEquilibriumState.state_projection_1024 par V σ T L w r γi hsel hK hL hℓ
      hhours hwage hrent hissue hsimplex).1
  · intro par β p x ℓ budget constitution access book hshare
    exact ⟨(DynamicComputeEquilibriumState.stationary_state_embedding
        (β := β) (p := p) (x := x) (ℓ := ℓ) par budget constitution
        access book hshare).1,
      (DynamicComputeEquilibriumState.stationary_state_embedding
        (β := β) (p := p) (x := x) (ℓ := ℓ) par budget constitution
        access book hshare).2.1⟩
  · intro _ par V tr hKmax hKcmax hpmin hp
    have h := ComputeFeasibleStateInvariant.feasible_nonempty_compact_convex (P := P) par V tr hKmax hKcmax
      hpmin hp
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩
  · intro _ par V tr s s' hs sel hstep hγi hinvG0 hinvG
      hinvC0 hinvC hgov
    exact (ComputeFeasibleStateInvariant.feasible_invariant.{_, _, _, _, 0}
      par V tr s s' hs sel hstep hγi hinvG0 hinvG hinvC0
      hinvC hgov).1
  · intro c cap a X D hcap hne
    exact OperatorBestResponseCorrespondence.dispatchBR_properties c cap a X D hcap hne
  · intro q a cap hcap
    exact OperatorBestResponseCorrespondence.supplyBR_properties q a cap hcap
  · intro A α γ K L rent wage pmin pmax hA hK hL hγ hγ1
      hpmin
    have h := OperatorBestResponseCorrespondence.firmDemandBR_singleton_continuous A α γ K L rent wage
      pmin pmax hA hK hL hγ hγ1 hpmin
    exact ⟨h.1, h.2.1, h.2.2.2.2⟩
  · intro θ pmin pmax hθ0 hθ1 hpmin
    have h := HouseholdBestResponseCorrespondence.householdDemandBR_singleton_continuous.{0} (θ := θ) (pmin := pmin) (pmax := pmax) hθ0 hθ1 hpmin
    exact ⟨h.1, h.2.1⟩
  · intro Rg Rc F hF
    have h := HouseholdBestResponseCorrespondence.portfolioBR_interval (Rg := Rg) (Rc := Rc) (F := F) hF
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  · intro ι' K' _ _ _ m reg kap r hagree hF hg hc hc1 he0
      he1
    have h := ContractGovernanceCorrespondence.fixed_rule_esc_determinate.{_, _, 0} (ι := ι') (K := K') m reg kap r hagree
      hF hg hc hc1 he0 he1
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro ι' _ _ menu accessMenu w r hw
    have h := ContractGovernanceCorrespondence.governanceBR_finite_closed menu accessMenu w r hw
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro par tr ctx s hA hα hγ hγ1 hK hL hθ0 hθ1 hpmin he
      hcap hF
    exact ComputeMarketClearingMap.excessDemand_nonempty_convex_closed par tr ctx s hA hα
      hγ hγ1 hK hL hθ0 hθ1 hpmin he hcap hF
  · exact fun par tr ctx s p hp hprice hinv hsav hret hcost
      hdispatch =>
    ComputeMarketClearingMap.clearing_identification
      par tr ctx s p hp hprice hinv hsav hret hcost
      hdispatch
  · intro par tr ctx s t hA hK hL hγ hγ1 hpmin p hp hunit z
      hz hcons
    exact (ComputeBudgetWalrasConsistency.walras_inequality
      par tr ctx s t hA hK hL hγ hγ1 hpmin p hp hunit z hz
      hcons).1
  · intro _ par V tr T Terminal ctx s0 hs0 hθ0 hθ1 hpmin hp
      hcons hterm
    exact FiniteHorizonComputeEquilibriumExistence.finite_horizon_equilibrium_exists par V tr T Terminal
      ctx s0 hs0 hθ0 hθ1 hpmin hp hcons hterm
  · intro par tr Terminal s p ctx hs hstep hpbox hclear
      hterm
    exact FiniteHorizonComputeEquilibriumExistence.stationary_regression par tr Terminal s p ctx hs hstep
      hpbox hclear hterm
  · intro α β P' O obs f a p₀
    exact ComputeEquilibriumMultiplicityBoundaries.fibre_characterisation obs f a p₀
  · intro A α β γ uc K C K' C' hA hα hβ hγ hγ1 hαγ huc hK
      hC hK' hC' h1 h2 h3 h4
    exact (ComputeEquilibriumMultiplicityBoundaries.aggregates_unique_splits_free (ι := Fin 1) (J := Fin 1) (I := Fin 1)).1
      A α β γ uc K C K' C' hA hα
      hβ hγ hγ1 hαγ huc hK hC hK' hC' h1 h2 h3 h4
  · intro S' J' _ _ d ψ
    exact (ComputeEquilibriumMultiplicityBoundaries.state_price_identified_set (J := J')
      (S := S')).1 d ψ

#print axioms ComputeEquilibriumViability.acceptance_tests_wave10

omit [DecidableEq I] in
/-- **NEGATIVE: the Wave 10 boundaries, bundled.** State is
not equilibrium and a supplied issuance rate is not a voted
one (1237); feasible is not viable and invariant is not
attracting (1238); supply is not a function and firm demand
has no zero-price extension (1239); household demand is
empty at full taste and unbounded near zero price (1240);
there is no fake convexity in rule space and governance is
not continuous in weights (1241); the clearing map is not a
function and boundary prices do not clear (1242); Walras
is not clearing and par accounting breaks it by exactly
the gap (1243); existence is not uniqueness and not
viability (1244); multiplicity is not identification
failure and identification is not existence (1245).
Retained opens, named not hidden: endogenous amendment
within the horizon, infinite horizon, an invariant law
for compute capital, ergodicity derivation, LP duality
under binding shared inputs, identity uniqueness in the
world, metering truth, almost-sure ruin. -/
theorem boundaries_wave10 :
    (∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1))
        (s : DynamicComputeEquilibriumState.DynamicState
          (Fin 1) Unit)
        (r : ComputeAssetRegister.Register (Fin 1))
        (p : ℝ),
      DynamicComputeEquilibriumState.Coherent par s r 0 ∧
      DynamicComputeEquilibriumState.Step par s s ∧
      p ≠ JointComputeFactorChoice.unitCost par.q par.a ∧
      ∀ C w rr cons invG Mh : ℝ,
        ¬ JointGoodsLabourComputeClearing.JointClearing par.A
            par.α par.γ s.K 1 C w rr p cons invG Mh par.q
            par.a) ∧
    (∃ v : RepeatedComputeIssuanceVoting.RepeatedVote
          (Fin 3),
      RepeatedComputeIssuanceVoting.lamAt v 0 = 0 ∧
      RepeatedComputeIssuanceVoting.lamAt v 1 = 1 ∧
      (∀ lam : ℝ, ¬ (lam
          = RepeatedComputeIssuanceVoting.lamAt v 0 ∧
        lam = RepeatedComputeIssuanceVoting.lamAt v 1)) ∧
      ∀ t, 1 ≤ t →
        RepeatedComputeIssuanceVoting.lamAt v t = 1) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (_V : DynamicComputeEquilibriumState.ParamsValid par)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (s0 : DynamicComputeEquilibriumState.DynamicState
          I P),
      s0 ∈ ComputeFeasibleStateInvariant.FeasibleStates par
          tr →
      ConstrainedShares.saveStep par.κ s0.x = s0.x →
      0 < s0.Kc →
      ∃ σ : ℕ → DynamicComputeEquilibriumState.DynamicState
            I P,
        σ 0 = s0 ∧
        (∀ t, σ t
          ∈ ComputeFeasibleStateInvariant.FeasibleStates par
              tr) ∧
        (∀ t, DynamicComputeEquilibriumState.Step par (σ t)
          (σ (t + 1))) ∧
        ∀ B : ℝ, 0 < B → ∃ T, (σ T).Kc < B) ∧
    ((∀ t, ComputeCapacityCycles.cycleK (1 / 2)
          (2 - 1 / 2) 4 2 t ∈ Set.Icc 0 6) ∧
      ¬ Filter.Tendsto
        (fun t => ComputeCapacityCycles.cycleK (1 / 2)
          (2 - 1 / 2) 4 2 t) Filter.atTop (nhds 4)) ∧
    (∀ (q : ι → ℝ) (a : J → ι → ℝ) (cap : J → ℝ),
      (∀ j, 0 ≤ cap j) →
      (∀ j₀, 0 < cap j₀ →
        ∃ x y, x ∈ OperatorBestResponseCorrespondence.supplyBR q a cap
              (HeterogeneousComputeOperators.unitCostOp q a
                j₀) ∧
          y ∈ OperatorBestResponseCorrespondence.supplyBR q
              a cap
              (HeterogeneousComputeOperators.unitCostOp q a
                j₀) ∧ x ≠ y) ∧
      ∀ j₀, 0 < cap j₀ → ∀ s : ℝ → (J → ℝ),
        (∀ p, s p ∈ OperatorBestResponseCorrespondence.supplyBR q a cap p) → ¬ Continuous s) ∧
    (∀ (A α γ K L : ℝ), 0 < A → 0 < K → 0 < L → 0 < γ →
      γ < 1 →
      Filter.Tendsto
          (fun p => FirmOptimalComputeDemand.Cstar A α γ K L
            p) (𝓝[>] 0) Filter.atTop ∧
      (∀ M : ℝ, ∃ p, 0 < p ∧
        M < FirmOptimalComputeDemand.Cstar A α γ K L p) ∧
      ¬ ∃ Llim : ℝ,
        Filter.Tendsto
          (fun p => FirmOptimalComputeDemand.Cstar A α γ K L
            p) (𝓝[>] 0) (nhds Llim)) ∧
    (∀ {p e : ℝ}, 0 < p →
      HouseholdBestResponseCorrespondence.householdDemandBR
          1 p e = ∅) ∧
    (∀ {θ e : ℝ}, 0 < θ → 0 < e →
      (∀ B, ∃ p, 0 < p ∧
        B < HouseholdComputeDemand.computeDemand θ p e) ∧
      ∀ pmin pmax p, 0 < pmin → p ∈ Set.Icc pmin pmax →
        HouseholdComputeDemand.computeDemand θ p e
          ≤ θ * e / pmin) ∧
    (∃ (c₁ c₂ : ComputeConstitutionalAmendments.Constitution)
        (w : Fin 3 → ℝ) (S T : Finset (Fin 3)),
      VotingPower.Decisive w c₁.quota S ∧
      ¬ VotingPower.Decisive w
          (ContractGovernanceCorrespondence.midpointConstitution c₁ c₂).quota S ∧
      VotingPower.Decisive w
          (ContractGovernanceCorrespondence.midpointConstitution c₁ c₂).quota T ∧
      ¬ VotingPower.Decisive w c₂.quota T) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (w w' : Fin 2 → ℝ)
        (c : ComputeConstitutionalAmendments.Constitution)
        (a : ComputeConstitutionalAmendments.Amendment),
      (∀ i, |w i - w' i| < ε) ∧
      ComputeConstitutionalAmendments.Amends w c a {0} ∧
      ¬ ComputeConstitutionalAmendments.Amends w' c a
        {0}) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (ctx : ComputeMarketClearingMap.ClearingContext J ι)
        (s : DynamicComputeEquilibriumState.DynamicState
          I P) (p : ℝ),
      0 < par.θ → par.θ < 1 → 0 < p →
      0 < ctx.expenditure → (∀ j, 0 ≤ ctx.cap j) →
      0 < ctx.funds →
      (ctx.Rg = ctx.Rc →
        ∃ z1 z2, z1 ∈ ComputeMarketClearingMap.excessDemand
              par ctx s p ∧
          z2 ∈ ComputeMarketClearingMap.excessDemand par ctx
              s p ∧ z1 ≠ z2) ∧
      ∀ j₀ : J, 0 < ctx.cap j₀ →
        p = HeterogeneousComputeOperators.unitCostOp
            ctx.inputPrice ctx.req j₀ →
        ∃ z1 z2, z1 ∈ ComputeMarketClearingMap.excessDemand
              par ctx s p ∧
          z2 ∈ ComputeMarketClearingMap.excessDemand par ctx
              s p ∧ z1 ≠ z2) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (ctx : ComputeMarketClearingMap.ClearingContext J ι)
        (s : DynamicComputeEquilibriumState.DynamicState
          I P) (p : ℝ),
      0 < par.A → 0 < s.K → 0 < ctx.labour → 0 < par.γ →
      0 < p →
      ((p = tr.pmin ∨ p = tr.pmax) →
        p ≠ JointComputeFactorChoice.unitCost par.q par.a →
        ComputeMarketClearingMap.ClearingSelection par tr
            ctx s p →
        ¬ ∃ (gc : ℝ × ℝ) (C : ℝ) (w r : ℝ),
          JointGoodsLabourComputeClearing.JointClearing
            par.A par.α par.γ s.K ctx.labour C w r p gc.1
            ctx.invGoods (p * gc.2) par.q par.a) ∧
      ((∀ j, p < HeterogeneousComputeOperators.unitCostOp
            ctx.inputPrice ctx.req j) →
        ¬ ComputeMarketClearingMap.ClearingSelection par tr
            ctx s p) ∧
      ((∀ j, HeterogeneousComputeOperators.unitCostOp
            ctx.inputPrice ctx.req j < p) →
        ComputeMarketClearingMap.ClearingSelection par tr
            ctx s p →
        FirmOptimalComputeDemand.Cstar par.A par.α par.γ s.K
            ctx.labour p = ∑ j, ctx.cap j)) ∧
    ((∀ p : ℝ, ∃ z : ℝ × ℝ × ℝ × ℝ,
        z ≠ 0 ∧ ComputeBudgetWalrasConsistency.walrasValue
            p z = 0) ∧
      ∀ p : ℝ, ∃ z : ℝ × ℝ × ℝ × ℝ,
        z ≠ 0 ∧ ComputeBudgetWalrasConsistency.walrasValue
            p z < 0) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (ctx : ComputeMarketClearingMap.ClearingContext J ι)
        (s : DynamicComputeEquilibriumState.DynamicState
          I P) (t : ℕ) (p : ℝ),
      0 < par.A → 0 < s.K → 0 < ctx.labour → 0 < par.γ →
      par.γ < 1 → 0 < p →
      ∀ (gc : ℝ × ℝ) (C : ℝ) (x : J → ℝ) (alloc g : ℝ),
        gc ∈ HouseholdBestResponseCorrespondence.householdDemandBR par.θ p ctx.expenditure →
        C ∈ OperatorBestResponseCorrespondence.firmDemandBR
            par.A par.α par.γ s.K ctx.labour p →
        s.budget.receipts t = p * ∑ j, x j →
        ctx.retained
          = FirmComputeInvestmentFunding.retainedOf s.budget
              t →
        s.budget.capex t = ctx.funds - alloc →
        ctx.expenditure + ctx.savings
          = ComputeAugmentedProduction.wageC par.A par.α
                par.γ s.K ctx.labour C * ctx.labour
            + ComputeAugmentedProduction.rentC par.A par.α
                par.γ s.K ctx.labour C * s.K
            + s.budget.distributions t + g →
        s.budget.resaleProceeds t
          = (s.budget.inputCost t + s.budget.wages t
              + s.budget.maintenance t) + s.budget.capex t →
        p = JointComputeFactorChoice.unitCost par.q par.a →
        ComputeBudgetWalrasConsistency.walrasValue p
            (gc.1 + ctx.invGoods
                + GoodsComputeResourceConstraint.resourceCostOf par.q par.a C
                - ComputeAugmentedProduction.Y par.A par.α
                    par.γ s.K ctx.labour C,
              gc.2 - C,
              C - ∑ j, x j,
              ctx.invGoods + (ctx.funds - alloc)
                - (ctx.savings + ctx.retained)) = g) ∧
    (∀ (_par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        {ι' : Type*} [Fintype ι'] [DecidableEq ι']
        (X : ι' → ℝ) {M Q₀ : ℝ} {k₁ k₂ : ι'},
      0 < M → 0 < Q₀ → (∀ k, Q₀ ≤ X k) → X k₁ = Q₀ →
      X k₂ = Q₀ → k₁ ≠ k₂ →
      let w₁ : ι' → ℝ := Function.update 0 k₁ (M / Q₀)
      let w₂ : ι' → ℝ := Function.update 0 k₂ (M / Q₀)
      GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀ w₁ ∧
      GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀ w₂ ∧
      w₁ ≠ w₂ ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀
          (fun k => t * w₁ k + (1 - t) * w₂ k)) ∧
    (∀ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J)
        (tr : ComputeFeasibleStateInvariant.Truncation)
        (T : ℕ)
        (Terminal : DynamicComputeEquilibriumState.DynamicState I P → Prop)
        (eq : FiniteHorizonComputeEquilibriumExistence.FiniteHorizonEquilibrium (ι := ι) par tr T Terminal),
      (∀ t < T, ComputeMarketClearingMap.ClearingSelection
          par tr (eq.ctx t) (eq.state t) (eq.price t)) ∧
      ∀ (b : ComputeFirmBudgetPath.Budget)
          (Kc Iu δw δr δo : ℕ → ℝ) (Clearing : ℕ → Prop)
          (q B : ℝ),
        (∀ t, Kc (t + 1)
          = (1 - (δw t + δr t + δo t)) * Kc t + Iu t) →
        (∀ t, b.capex t = q * Iu t) → 0 ≤ q →
        (∀ t, b.financeIn t = 0 ∧ b.distributions t = 0) →
        ∀ {s : ℝ}, 0 < s →
          (∀ t, s ≤ ComputeProjectViabilityPath.netUpkeep b
              Kc δw δr δo q t) →
          ∃ T' : ℕ,
            ¬ ComputeProjectViabilityPath.Viable b Kc Iu δw
                δr δo Clearing B T' ∧
            b.cash0 + q * (Kc 0 - B) < T' * s) ∧
    (∀ [DecidableEq ι] {X : ι → ℝ} {M Q₀ : ℝ}
        {k₁ k₂ : ι},
      0 < M → 0 < Q₀ → (∀ k, Q₀ ≤ X k) → X k₁ = Q₀ →
      X k₂ = Q₀ → k₁ ≠ k₂ →
      ∃ w₁ w₂ : ι → ℝ, w₁ ≠ w₂ ∧
        GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀
            w₁ ∧
        GridCapacityInvestment.ShortRun X M (M / Q₀) Q₀
            w₂ ∧
        (∑ k, w₁ k) = ∑ k, w₂ k ∧
        ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet (fun w : ι → ℝ => w) w₁ = {w₁} ∧
        w₂ ∉ ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet (fun w : ι → ℝ => w) w₁ ∧
        ComputeEquilibriumMultiplicityBoundaries.IdentifiedSet (fun w : ι → ℝ => (∑ k, w k, w))
              (∑ k, w₁ k, w₁) = {w₁}) ∧
    (∃ (f : ℝ → ℝ) (p₀ : ℝ) (Eq : ℝ → Prop),
      ComputeEquilibriumMultiplicityBoundaries.ParameterIdentified f p₀ ∧ ¬ ∃ p, Eq p) ∧
    ∃ (f : ℝ → ℝ) (p₀ : ℝ) (Eq : ℝ → Prop),
      (∀ p, Eq p) ∧
      ¬ ComputeEquilibriumMultiplicityBoundaries.ParameterIdentified f p₀ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact DynamicComputeEquilibriumState.state_not_equilibrium
  · exact DynamicComputeEquilibriumState.supplied_lam_not_voted_lam
  · intro par V tr s0 hs0 hx hKc0
    obtain ⟨σ, h0, hfeas, hstep, hfloor, -⟩ :=
      ComputeFeasibleStateInvariant.feasible_not_viable par V
        tr s0 hs0 hx hKc0
    exact ⟨σ, h0, hfeas, hstep, hfloor⟩
  · have h := ComputeFeasibleStateInvariant.invariant_not_attracting (I := I)
    exact ⟨h.1, h.2.2.2⟩
  · intro q a cap hcap
    have h := OperatorBestResponseCorrespondence.supply_not_function q a cap hcap
    exact ⟨h.1, h.2.1⟩
  · intro A α γ K L hA hK hL hγ hγ1
    exact OperatorBestResponseCorrespondence.demand_no_zero_price_extension A α γ K L hA hK hL hγ
      hγ1
  · intro p e hp
    exact HouseholdBestResponseCorrespondence.demandBR_empty_full_taste hp
  · intro θ e hθ he
    exact HouseholdBestResponseCorrespondence.household_demand_no_zero_price_extension hθ he
  · obtain ⟨c₁, c₂, w, S, T, h1, h2, h3, h4, -⟩ :=
      ContractGovernanceCorrespondence.no_fake_convexity
    exact ⟨c₁, c₂, w, S, T, h1, h2, h3, h4⟩
  · exact ContractGovernanceCorrespondence.governance_not_continuous
  · intro par ctx s p hθ0 hθ1 hp he hcap hF
    exact ComputeMarketClearingMap.clearing_map_not_function
      par ctx s p hθ0 hθ1 hp he hcap hF
  · intro par tr ctx s p hA hK hL hγ hp
    exact ComputeMarketClearingMap.boundary_price_not_clearing par tr ctx s p hA hK hL hγ
      hp
  · have h := ComputeBudgetWalrasConsistency.walras_not_clearing
      (I := Fin 1) (κ := Fin 1) (J := Fin 1) (P := Fin 1)
      (ι := Fin 1)
    exact ⟨h.1, h.2.1⟩
  · intro par ctx s t p hA hK hL hγ hγ1 hp
    exact (ComputeBudgetWalrasConsistency.par_accounting_breaks_walras.{_, _, _, _, _, 0, 0} par ctx s t p hA hK hL hγ
      hγ1 hp).1
  · intro par ι' _ _ X M Q₀ k₁ k₂ hM hQ hX hk1 hk2 hkne
    exact (FiniteHorizonComputeEquilibriumExistence.existence_not_uniqueness (P := Fin 1) par).2 X hM hQ hX hk1 hk2
      hkne
  · intro par tr T Terminal eq
    exact FiniteHorizonComputeEquilibriumExistence.existence_not_viability par tr T Terminal eq
  · intro _ X M Q₀ k₁ k₂ hM hQ hX hk1 hk2 hkne
    exact ComputeEquilibriumMultiplicityBoundaries.multiplicity_not_identification_failure
      hM hQ hX hk1 hk2 hkne
  · exact ComputeEquilibriumMultiplicityBoundaries.identification_not_existence

#print axioms ComputeEquilibriumViability.boundaries_wave10

end ComputeEquilibriumViability
