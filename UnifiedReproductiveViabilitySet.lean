/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonEndogenousExistence

/-!
# UnifiedReproductiveViabilitySet (Stage 1587)

TEER roadmap 1517--1616, Stage 1587: `UnifiedReproductiveViabilitySet`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `FiniteHorizonEndogenousExistence.kernelAt_mono` (imported from `FiniteHorizonEndogenousExistence`): it is horizon monotonicity of the finite-horizon kernel. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: imported kernel witness state in `KernelAt 1`, with `KernelAt 1 ⊆ KernelAt 0`.

**NEGATIVE.** `horizon_order_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: idle-hours state in `KernelAt 0` but not `KernelAt 1` reverses the inclusion.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `horizon_order_dropped_NEGATIVE` above. Composition: the `headline` proof applies `FiniteHorizonEndogenousExistence.kernelAt_mono`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `horizon_order_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `JointMargins`, `weakestJointMargin`; replaced `physical_without_financial_NEGATIVE` with `horizon_order_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `FiniteHorizonEndogenousExistence.kernelAt_mono` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `FiniteHorizonEndogenousExistence`: `FiniteHorizonEndogenousExistence.kernelAt_mono`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** kernel non-emptiness at general parameters; this remains a duplicate bridge.

**Not claimed.** No new proof of `FiniteHorizonEndogenousExistence.kernelAt_mono`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace UnifiedReproductiveViabilitySet

/-- Headline bridge/interface corollary: applies
`FiniteHorizonEndogenousExistence.kernelAt_mono` to the same objects. -/
theorem headline {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (par : @DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J inst) (menu : @GovernanceFeedbackAndAmendment.GovernanceMenu I inst inst_1) (b : InvariantDomainAndTruncation.DomainBounds) {m n : ℕ} (h1 : m ≤ n) :
    @FiniteHorizonEndogenousExistence.KernelAt I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b n ⊆ @FiniteHorizonEndogenousExistence.KernelAt I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b m :=
  @FiniteHorizonEndogenousExistence.kernelAt_mono I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b m n h1
/-- NEGATIVE (hypothesis drop): reversing the horizon order, the
idle-hours state at the stationary witness parameters lies in the
invariant domain, hence in `KernelAt 0`, but not in `KernelAt 1`;
so `KernelAt 0 ⊆ KernelAt 1` fails. -/
theorem horizon_order_dropped_NEGATIVE :
    ¬ FiniteHorizonEndogenousExistence.KernelAt (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds 0
        ⊆ FiniteHorizonEndogenousExistence.KernelAt (P := Unit)
          EndogenousFiniteHorizonExistence.stationaryParams
          EndogenousDateConsistency.witnessMenu
          EndogenousDateConsistency.witnessBounds 1 := by
  intro hsub
  exact FiniteHorizonEndogenousExistence.domain_not_viable.2.1
    (hsub FiniteHorizonEndogenousExistence.domain_not_viable.1)

/-- Non-vacuity witness: the imported kernel witness supplies
parameters, menu, bounds and a state in the kernel at every
horizon; `headline` gives `KernelAt 1 ⊆ KernelAt 0` at that
instance and the state lies in `KernelAt 1`. -/
theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1)),
      s0 ∈ FiniteHorizonEndogenousExistence.KernelAt par menu b 1 ∧
        FiniteHorizonEndogenousExistence.KernelAt (P := Unit) par menu b 1
          ⊆ FiniteHorizonEndogenousExistence.KernelAt (P := Unit) par menu b 0 := by
  obtain ⟨par, -, menu, b, s0, -, -, -, hkernel, -⟩ :=
    FiniteHorizonEndogenousExistence.kernel_witness
  exact ⟨par, menu, b, s0, hkernel 1,
    headline (P := Unit) par menu b (m := 0) (n := 1) (by norm_num)⟩

end UnifiedReproductiveViabilitySet

#print axioms UnifiedReproductiveViabilitySet.headline
#print axioms UnifiedReproductiveViabilitySet.horizon_order_dropped_NEGATIVE
#print axioms UnifiedReproductiveViabilitySet.witness_concrete
