/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Equilibrium selection by the viability kernel (Stage 1653)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 44,
Stage 1653: `EquilibriumSelectionViabilityKernel`. Separate draft; not
integrated into the formal library and not published. Classified
COMPOSE by the overlap audit: which joint equilibria lie inside the
reproductive viability kernel is the new selection statement. The
kernel itself is imported, never redefined: it is Stage 1324
`WholeDomainSuccessorClosure.SuccessorViabilityKernel`, the union of
all Stage 1256 good sets. Drafts 1587--1591 are names only (themselves
duplicates of Stages 1324/1326) and are not composed. Stage 1246
`ComputeEquilibriumViability.viable_equilibrium_exists_iff_cumulative`
is a cumulative cash/shortfall criterion at a Stage 1244 tuple, a
different tuple from the Stage 1256 endogenous state used here; no
identification of the two viability notions is supplied or claimed.

**Headline.** `joint_equilibrium_selected_iff_kernel` composes, inside
its proof, Stage 1324 `mem_kernel_iff_path`, `equilibrium_from_kernel`,
`kernel_labour_pos` and `kernel_floors` at one initial state `s0`:
kernel membership is equivalent to the conjunction of an infinite
derived path from `s0` (domain, regime and derived step at every
date), finite-horizon endogenous equilibria from `s0` at every
horizon, positive aggregate labour, and the Stage 1254 viability
floors. Selection is therefore not an extra predicate imposed on
equilibria: an initial state supports joint equilibria at every
horizon with an infinite reproducing path exactly when it is selected
by the kernel. `selected_kernel_maximal` adds the order content,
composing `kernel_good` and `kernel_maximal`: the kernel is itself
good, and every good set is contained in it, so no successor-closed
selection of equilibria is larger than the kernel selection.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par` (including fields `par.s`, `par.κ`, `par.m`), validity `V`, menu, domain bounds `b` with `0 < b.Kmin`, `0 ≤ b.Kcmin`, initial state `s0` | Supplied |
| Kernel membership `s0 ∈ SuccessorViabilityKernel par menu b` in the forward direction | Hypothesis of the equivalence, characterised, not assumed away |
| Infinite derived path, equilibria at every horizon, positive labour, viability floors | Derived from kernel membership (Stage 1324 theorems in the headline proof) |
| Kernel membership from an infinite derived path | Derived (Stage 1324 `mem_kernel_iff_path`, coinduction at the path range) |
| Maximality of the kernel among good sets; kernel itself good | Derived (Stage 1324 `kernel_maximal`, `kernel_good`) |
| Derivation of `par.s`, `par.κ`, `par.m` in the Stage 1024 economy; identification with Stage 1246 cumulative viability; price formation beyond the unit-cost pin inside the equilibria | Not claimed; Stages 1630, 1636, 1643, 1656 |

**NEGATIVE.** `feasible_domain_not_selected_NEGATIVE` is Stage 1324
`feasible_not_viable_kernel`: the zero-hours state is in the invariant
domain and Stage 1238 feasible, yet outside the kernel, the kernel is
a proper subset of the domain, and whole-domain successor closure
fails. Feasibility and domain membership do not select an equilibrium;
selection by the kernel is a proper restriction.

**Non-vacuity.** `witness_concrete` reuses Stage 1324
`kernel_nonempty_witness`: at explicit parameters a state with unit
goods and compute stocks lies in the kernel and in the domain, so the
selected set is inhabited and, with the NEGATIVE, neither empty nor
the whole domain.

**Status: PARTIAL (COMPOSE).** The selection equivalence and
maximality are proved as stated from the named Stage 1324 theorems.
This is selection among compute-regime endogenous equilibria at the
Stage 1256 tuple; it does not derive the Stage 1024 supplied objects
`s`, `κ_i`, `m_i`, and the capstone label at Stage 1656 remains
conditional on those residuals exactly as tabled above.
-/

namespace EquilibriumSelectionViabilityKernel

/-- **Headline (COMPOSE).** Kernel selection of a joint equilibrium
initial state, characterised in one equivalence: `s0` lies in the
Stage 1324 successor viability kernel if and only if an infinite
derived path starts at `s0`, endogenous equilibria start at `s0` at
every finite horizon, aggregate labour at `s0` is positive, and `s0`
sits above the Stage 1254 viability floors. -/
theorem joint_equilibrium_selected_iff_kernel {I κ J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (s0 : ESCBookBudgetDynamics.EndogenousState I P J)
    (hbK : 0 < b.Kmin) (hbKc : 0 ≤ b.Kcmin) :
    s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
        par menu b ↔
      (∃ (state : ℕ →
            ESCBookBudgetDynamics.EndogenousState I P J)
          (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
        state 0 = s0 ∧
        ∀ t : ℕ,
          state t ∈
            InvariantDomainAndTruncation.InvariantStates (P := P) par menu b ∧
          EndogenousDateConsistency.DerivedRegime (P := P) par b
            (state t) (sel t) ∧
          EndogenousFiniteHorizonExistence.Step' (P := P) par (sel t)
            (state t) (state (t + 1))) ∧
      (∀ T : ℕ, ∃ eq :
          EndogenousFiniteHorizonExistence.EndogenousEquilibrium (P := P)
            par menu b T,
        eq.state 0 = s0) ∧
      0 < InvariantDomainAndTruncation.labourOf (P := P) par s0 ∧
      b.Kcmin ≤ s0.Kc ∧
      b.cashMin ≤ s0.stocks.cash ∧
      b.reserveMin ≤ s0.stocks.reserve ∧
      s0.stocks.reserve ≤ s0.stocks.cash ∧
      0 ≤ s0.stocks.escrow := by
  constructor
  · intro hs0
    obtain ⟨hfin, -⟩ :=
      WholeDomainSuccessorClosure.equilibrium_from_kernel (P := P) par V menu b
        s0 hs0 hbK hbKc
    obtain ⟨hKc, hcash, hres, hresle, hesc⟩ :=
      WholeDomainSuccessorClosure.kernel_floors (P := P) par menu b s0 hs0
    exact ⟨(WholeDomainSuccessorClosure.mem_kernel_iff_path (P := P)
        par menu b s0).mp hs0, hfin,
      WholeDomainSuccessorClosure.kernel_labour_pos (P := P) par menu b s0 hs0,
      hKc, hcash, hres, hresle, hesc⟩
  · intro h
    exact (WholeDomainSuccessorClosure.mem_kernel_iff_path (P := P)
      par menu b s0).mpr h.1

/-- **Selection maximality (COMPOSE).** The kernel is good and
contains every good set: no successor-closed selection of joint
equilibria strictly extends the kernel selection. -/
theorem selected_kernel_maximal {I κ J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [DecidableEq J]
    [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds) :
    EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b
        (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
          par menu b) ∧
      ∀ S : Set (ESCBookBudgetDynamics.EndogenousState I P J),
        EndogenousFiniteHorizonExistence.GoodStates (P := P) par menu b S →
        S ⊆ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := P)
          par menu b :=
  ⟨WholeDomainSuccessorClosure.kernel_good (P := P) par menu b,
    fun S hS =>
      WholeDomainSuccessorClosure.kernel_maximal (P := P) par menu b S hS⟩

/-- **NEGATIVE.** A domain-feasible state need not be selected: the
zero-hours state is in the invariant domain and feasible, outside the
kernel, and the kernel is a proper subset of the domain (Stage 1324
`feasible_not_viable_kernel`). -/
theorem feasible_domain_not_selected_NEGATIVE :
    WholeDomainSuccessorClosure.zeroHoursState ∈
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      WholeDomainSuccessorClosure.zeroHoursState.toDynamicState ∈
        ComputeFeasibleStateInvariant.FeasibleStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          (InvariantDomainAndTruncation.truncationOf
            EndogenousFiniteHorizonExistence.stationaryParams
            EndogenousDateConsistency.witnessBounds) ∧
      WholeDomainSuccessorClosure.zeroHoursState ∉
        WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      ¬ EndogenousFiniteHorizonExistence.GoodStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds
          (InvariantDomainAndTruncation.InvariantStates (P := Unit)
            EndogenousFiniteHorizonExistence.stationaryParams
            EndogenousDateConsistency.witnessMenu
            EndogenousDateConsistency.witnessBounds) ∧
      WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ⊂
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      ¬ WholeDomainSuccessorClosure.WholeDomainClosureClauses
          (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds :=
  WholeDomainSuccessorClosure.feasible_not_viable_kernel

/-- **Non-vacuity witness.** Stage 1324 `kernel_nonempty_witness`:
the kernel selection is inhabited at explicit parameters, at a state
with unit goods and compute stocks. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1))
      (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
      (b : InvariantDomainAndTruncation.DomainBounds)
      (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
        (Fin 1)),
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          par menu b ∧
      s0 ∈ InvariantDomainAndTruncation.InvariantStates (P := Unit)
          par menu b ∧
      s0.K = 1 ∧ s0.Kc = 1 :=
  WholeDomainSuccessorClosure.kernel_nonempty_witness

end EquilibriumSelectionViabilityKernel

#print axioms
  EquilibriumSelectionViabilityKernel.joint_equilibrium_selected_iff_kernel
#print axioms
  EquilibriumSelectionViabilityKernel.selected_kernel_maximal
#print axioms
  EquilibriumSelectionViabilityKernel.feasible_domain_not_selected_NEGATIVE
#print axioms EquilibriumSelectionViabilityKernel.witness_concrete
