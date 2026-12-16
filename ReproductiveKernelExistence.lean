/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonEndogenousExistence

/-!
# ReproductiveKernelExistence (Stage 1591)

TEER roadmap 1517--1616, Stage 1591: `ReproductiveKernelExistence`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `FiniteHorizonEndogenousExistence.finite_existence_from_kernel` (imported from `FiniteHorizonEndogenousExistence`): it gives a finite-horizon equilibrium from kernel membership, parameter validity and positive floors. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: imported kernel witness at horizon `1` with an equilibrium starting at the witness state.

**NEGATIVE.** `kernel_membership_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: idle-hours state is in the domain, outside `KernelAt 1`, and starts no horizon-one equilibrium.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `kernel_membership_dropped_NEGATIVE` above. Composition: the `headline` proof applies `FiniteHorizonEndogenousExistence.finite_existence_from_kernel`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `kernel_membership_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `ExistenceMargins`, `weakestExistenceMargin`; replaced `boundary_not_interior_NEGATIVE` with `kernel_membership_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `FiniteHorizonEndogenousExistence.finite_existence_from_kernel` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `FiniteHorizonEndogenousExistence`: `FiniteHorizonEndogenousExistence.finite_existence_from_kernel`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** kernel existence from primitives at general parameters; this remains a duplicate bridge.

**Not claimed.** No new proof of `FiniteHorizonEndogenousExistence.finite_existence_from_kernel`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace ReproductiveKernelExistence

/-- Headline bridge/interface corollary: applies
`FiniteHorizonEndogenousExistence.finite_existence_from_kernel` to the same objects. -/
theorem headline {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (par : @DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J inst) (menu : @GovernanceFeedbackAndAmendment.GovernanceMenu I inst inst_1) (b : InvariantDomainAndTruncation.DomainBounds) (s0 : ESCBookBudgetDynamics.EndogenousState I P J) (h1 : DynamicComputeEquilibriumState.ParamsValid par) (h2 : 0 < b.Kmin) (h3 : 0 ≤ b.Kcmin) :
    ∀ (T : ℕ), s0 ∈ @FiniteHorizonEndogenousExistence.KernelAt I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b T → ∃ eq : @EndogenousFiniteHorizonExistence.EndogenousEquilibrium I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b T, eq.state 0 = s0 :=
  (@FiniteHorizonEndogenousExistence.finite_existence_from_kernel I κ J P inst inst_1 inst_2 inst_3 inst_4 par h1 menu b h2 h3 s0).1
/-- NEGATIVE (hypothesis drop): the idle-hours state at the
stationary witness parameters lies in the invariant domain but
outside `KernelAt 1`, and no horizon-one equilibrium starts
there. Domain membership cannot replace kernel membership in the
headline, even with parameter validity and positive floors. -/
theorem kernel_membership_dropped_NEGATIVE :
    FiniteHorizonEndogenousExistence.idleState
        ∈ InvariantDomainAndTruncation.InvariantStates
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds ∧
      FiniteHorizonEndogenousExistence.idleState
        ∉ FiniteHorizonEndogenousExistence.KernelAt
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds 1 ∧
      ¬ ∃ eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
            EndogenousFiniteHorizonExistence.stationaryParams
            EndogenousDateConsistency.witnessMenu
            EndogenousDateConsistency.witnessBounds 1,
          eq.state 0 = FiniteHorizonEndogenousExistence.idleState := by
  have hV : DynamicComputeEquilibriumState.ParamsValid
      EndogenousFiniteHorizonExistence.stationaryParams :=
    ⟨⟨fun _ => by
        norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      fun _ => by
        norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      fun _ => by
        norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      fun _ => by
        norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
      ⟨fun _ => by
          norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
        by simp [EndogenousFiniteHorizonExistence.stationaryParams]⟩⟩,
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by unfold DynamicComputeEquilibriumState.outflowRate
       norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by unfold DynamicComputeEquilibriumState.outflowRate
       norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    fun _ => by
      norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    fun _ => by
      norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    fun _ => by
      norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    fun _ => by
      norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams],
    by norm_num [EndogenousFiniteHorizonExistence.stationaryParams]⟩
  have h := FiniteHorizonEndogenousExistence.domain_not_viable
  refine ⟨h.1, h.2.1, ?_⟩
  intro heq
  exact h.2.1
    ((FiniteHorizonEndogenousExistence.kernelAt_iff_exists_equilibrium
      (par := EndogenousFiniteHorizonExistence.stationaryParams)
      (V := hV) (menu := EndogenousDateConsistency.witnessMenu)
      (b := EndogenousDateConsistency.witnessBounds)
      (by norm_num [EndogenousDateConsistency.witnessBounds])
      (by norm_num [EndogenousDateConsistency.witnessBounds])
      1 FiniteHorizonEndogenousExistence.idleState).mpr heq)

/-- Non-vacuity witness: the imported kernel witness supplies
valid parameters, menu, bounds with positive floors and a state
in the kernel at horizon `1`; `headline` gives a horizon-one
equilibrium starting at that state. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1)),
      DynamicComputeEquilibriumState.ParamsValid par ∧
        0 < b.Kmin ∧ 0 ≤ b.Kcmin ∧
        s0 ∈ FiniteHorizonEndogenousExistence.KernelAt par menu b 1 ∧
        ∃ eq : EndogenousFiniteHorizonExistence.EndogenousEquilibrium
              par menu b 1,
            eq.state 0 = s0 := by
  obtain ⟨par, hV, menu, b, s0, -, hbK, hbKc, hkernel, -⟩ :=
    FiniteHorizonEndogenousExistence.kernel_witness
  exact ⟨par, menu, b, s0, hV, hbK, hbKc, hkernel 1,
    headline par menu b s0 hV hbK hbKc 1 (hkernel 1)⟩

end ReproductiveKernelExistence

#print axioms ReproductiveKernelExistence.headline
#print axioms ReproductiveKernelExistence.kernel_membership_dropped_NEGATIVE
#print axioms ReproductiveKernelExistence.witness_concrete
