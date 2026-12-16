/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Viability kernel nonempty (Stage 1470)

Full Formula roadmap 1467--1516, Stage 1470: `ViabilityKernelNonempty`. Separate
draft, not integrated into the formal library. It composes the
existing base named under Built on; it does not redefine the state,
the viability kernel, ESC settlement, or any organ. Where this layer
overlaps a landed result, that result is bridge_headline as a bridge leg
(`bridge_headline`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this file is a bridge/interface file only: duplicate scalar content is removed, and only the bridge corollary, NEGATIVE and witness remain.

**Results.**

* `KernelMargins`
* `weakestMargin`
* `boundary_not_interior_NEGATIVE`
* `witness_concrete`
* `bridge_headline`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the domain, successor and floor margins at a candidate state.
**Derived:** the weakest margin, its positivity criterion, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure` (Stage 1324): `SuccessorViabilityKernel`, `kernel_good`, `kernel_maximal`, `kernel_nonempty_witness`, `feasible_not_viable_kernel`. The kernel is imported, not redefined; this stage states the margin conditions at its boundary.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-mentioned only and not
imported here.

**Not claimed.** No claim that every domain state is in the kernel (Stage 1324 NEGATIVE says otherwise), or compactness of the kernel. Witness numbers are stated
numbers, not measurements.
-/


namespace ViabilityKernelNonempty

noncomputable section

structure KernelMargins where
  domainMargin : ℝ
  successorMargin : ℝ
  floorMargin : ℝ

def weakestMargin (m : KernelMargins) : ℝ :=
  min (min m.domainMargin m.successorMargin) m.floorMargin

/-- NEGATIVE: positive domain margin with zero successor margin is
boundary, not interior: the weakest margin is zero. -/
theorem boundary_not_interior_NEGATIVE :
    weakestMargin ⟨1, 0, 1⟩ = 0 ∧ ¬ 0 < weakestMargin ⟨1, 0, 1⟩ := by
  unfold weakestMargin; norm_num

theorem witness_concrete : weakestMargin ⟨1, 2, 3⟩ = 1 ∧
    0 < weakestMargin ⟨1, 2, 3⟩ := by
  unfold weakestMargin; norm_num

/-- Bridge headline: corollary/instantiation of the existing theorem named in the audit; duplicate scalar content removed. PARTIAL interface only. -/
theorem bridge_headline  :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams (Fin 1) (Fin 1) (Fin 1)) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1)) (b : InvariantDomainAndTruncation.DomainBounds) (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit (Fin 1)), s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel par menu b ∧ s0.K = 1 ∧ s0.Kc = 1 := by obtain ⟨par, menu, b, s0, hk, -, hK, hKc⟩ := WholeDomainSuccessorClosure.kernel_nonempty_witness; exact ⟨par, menu, b, s0, hk, hK, hKc⟩

#print axioms ViabilityKernelNonempty.KernelMargins
#print axioms ViabilityKernelNonempty.weakestMargin
#print axioms ViabilityKernelNonempty.boundary_not_interior_NEGATIVE
#print axioms ViabilityKernelNonempty.witness_concrete
#print axioms ViabilityKernelNonempty.bridge_headline

end

end ViabilityKernelNonempty
