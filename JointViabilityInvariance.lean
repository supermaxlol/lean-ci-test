/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# JointViabilityInvariance (Stage 1589)

TEER roadmap 1517--1616, Stage 1589: `JointViabilityInvariance`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `WholeDomainSuccessorClosure.kernel_good` (imported from `WholeDomainSuccessorClosure`): it states that the successor viability kernel is itself a good set. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: imported kernel state with unit goods stock inside a good kernel.

**NEGATIVE.** `kernel_equals_domain_NEGATIVE` is a same-model hypothesis-drop counterexample: the headline has no hypothesis; the strengthened kernel-equals-domain claim fails at the zero-hours state.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `kernel_equals_domain_NEGATIVE` above. Composition: the `headline` proof applies `WholeDomainSuccessorClosure.kernel_good`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `kernel_equals_domain_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `InvariancePosition`, `preservedMargin`; replaced `shock_exceeds_successor_NEGATIVE` with `kernel_equals_domain_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `WholeDomainSuccessorClosure.kernel_good` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `WholeDomainSuccessorClosure`: `WholeDomainSuccessorClosure.kernel_good`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** kernel non-emptiness at general parameters; this remains a duplicate bridge.

**Not claimed.** No new proof of `WholeDomainSuccessorClosure.kernel_good`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace JointViabilityInvariance

/-- Headline bridge/interface corollary: applies
`WholeDomainSuccessorClosure.kernel_good` to the same objects. -/
theorem headline {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (par : @DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J inst) (menu : @GovernanceFeedbackAndAmendment.GovernanceMenu I inst inst_1) (b : InvariantDomainAndTruncation.DomainBounds) :
    @EndogenousFiniteHorizonExistence.GoodStates I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b (@WholeDomainSuccessorClosure.SuccessorViabilityKernel I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b) :=
  @WholeDomainSuccessorClosure.kernel_good I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b
/-- NEGATIVE (strengthened claim; the headline has no hypothesis
to drop): the kernel is a proper subset of the invariant domain
at the stationary witness parameters. The zero-hours state lies
in the domain but outside the kernel, so kernel-equals-domain
fails. -/
theorem kernel_equals_domain_NEGATIVE :
    WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds
        ⊂ InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      WholeDomainSuccessorClosure.zeroHoursState
        ∈ InvariantDomainAndTruncation.InvariantStates (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      WholeDomainSuccessorClosure.zeroHoursState
        ∉ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds := by
  have h := WholeDomainSuccessorClosure.feasible_not_viable_kernel
  exact ⟨h.2.2.2.2.1, h.1, h.2.2.1⟩

/-- Non-vacuity witness: the imported kernel-nonempty witness
supplies parameters, menu, bounds and a kernel state with unit
goods stock; `headline` states that the kernel there is a good
set, and the state lies in it. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1)),
      EndogenousFiniteHorizonExistence.GoodStates (P := Unit) par menu b
          (WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
            par menu b) ∧
        s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel (P := Unit)
          par menu b ∧
        s0.K = 1 := by
  obtain ⟨par, menu, b, s0, hkernel, -, hK, -⟩ :=
    WholeDomainSuccessorClosure.kernel_nonempty_witness
  exact ⟨par, menu, b, s0, headline (P := Unit) par menu b, hkernel, hK⟩

end JointViabilityInvariance

#print axioms JointViabilityInvariance.headline
#print axioms JointViabilityInvariance.kernel_equals_domain_NEGATIVE
#print axioms JointViabilityInvariance.witness_concrete
