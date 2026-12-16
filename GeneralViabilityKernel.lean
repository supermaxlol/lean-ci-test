/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# General viability kernel (Stage 1746)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no separate draft.

**Headline.** The viability kernel in the base is general in the
coinductive sense: for arbitrary parameters, governance menu and
domain bounds, the kernel is itself a good (successor-closed) set
(`kernel_good`), contains every good set (`kernel_maximal`), every
post-fixed point of the predecessor operator is contained in it
(`subset_kernel_of_postfixed`), and membership is exactly the
existence of an infinite derived path staying in the domain
(`mem_kernel_iff_path`). `general_viability_kernel_PARTIAL` composes
maximality with the path characterisation: no supplied good set is
needed, which is the generality the earlier stages lacked.

**Kill criterion applied.** Parameters, menu and bounds are
supplied, and the kernel is relative to them: deriving the bounds
from primitives, or identifying kernel paths with the Stage 1656
tuple path, would need new supplied fields. Per the kill criterion
this stage stops at PARTIAL. The kernel also does not cover the
whole domain (NEGATIVE below), so "general" does not mean "total".

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters `par`, menu, bounds `b` | Supplied |
| Kernel good, maximal, contains post-fixed points; membership iff infinite derived path | Derived (Stage 1324 legs) |
| Bounds derived; kernel = whole domain; kernel path = 1656 tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `feasible_not_viable_NEGATIVE` (base
`feasible_not_viable_kernel`): the zero-hours state is in the
invariant domain but outside the kernel, and the kernel is a
strict subset of the domain — feasible is not viable, in general.

**Non-vacuity.** `witness_concrete`: base kernel-nonempty witness,
a kernel state with `K = Kc = 1`.

**Status: PARTIAL (BRIDGE). Coinductively general kernel at
supplied parameters/menu/bounds; totality and tuple identification
remain open (totality is false, by the NEGATIVE).**
-/

namespace GeneralViabilityKernel

open WholeDomainSuccessorClosure

/-- **Headline (BRIDGE, PARTIAL).** Kernel maximality (every good
set, hence every post-fixed point, is contained in the kernel)
with path characterisation of membership (Stage 1324 legs). -/
theorem general_viability_kernel_PARTIAL {I κ J P : Type*}
    [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    [DecidableEq J] [Nonempty I] [Nonempty J]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I)
    (b : InvariantDomainAndTruncation.DomainBounds)
    (S : Set (ESCBookBudgetDynamics.EndogenousState I P J))
    (hS : S ⊆ PredecessorSet par menu b S)
    (s : ESCBookBudgetDynamics.EndogenousState I P J) :
    S ⊆ SuccessorViabilityKernel par menu b ∧
      (s ∈ SuccessorViabilityKernel par menu b ↔
        ∃ (state : ℕ → ESCBookBudgetDynamics.EndogenousState I P J)
            (sel : ℕ → EndogenousDateConsistency.DerivedSelection J),
          state 0 = s ∧
          ∀ t : ℕ,
            state t ∈ InvariantDomainAndTruncation.InvariantStates
                par menu b ∧
              EndogenousDateConsistency.DerivedRegime par b (state t) (sel t) ∧
              EndogenousFiniteHorizonExistence.Step' par (sel t)
                (state t) (state (t + 1))) :=
  ⟨subset_kernel_of_postfixed par menu b S hS,
    mem_kernel_iff_path par menu b s⟩

/-- **NEGATIVE.** Feasible/domain membership is not viability: the
zero-hours state is in the domain, outside the kernel, and the
kernel is a strict subset of the domain (base
`feasible_not_viable_kernel`). -/
theorem feasible_not_viable_NEGATIVE :
    WholeDomainSuccessorClosure.zeroHoursState ∉
        SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ⊂
        InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds :=
  ⟨feasible_not_viable_kernel.2.2.1,
    feasible_not_viable_kernel.2.2.2.2.1⟩

/-- **Non-vacuity witness.** Kernel is nonempty: a kernel state with
`K = Kc = 1` (base `kernel_nonempty_witness`). -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      s0 ∈ SuccessorViabilityKernel par menu b ∧ s0.K = 1 ∧
        s0.Kc = 1 := by
  obtain ⟨par, menu, b, s0, h1, -, h3, h4⟩ := kernel_nonempty_witness
  exact ⟨par, menu, b, s0, h1, h3, h4⟩

end GeneralViabilityKernel

#print axioms GeneralViabilityKernel.general_viability_kernel_PARTIAL
#print axioms GeneralViabilityKernel.feasible_not_viable_NEGATIVE
#print axioms GeneralViabilityKernel.witness_concrete
