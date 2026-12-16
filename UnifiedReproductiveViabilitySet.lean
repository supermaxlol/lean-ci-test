/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonEndogenousExistence

/-!
# UnifiedReproductiveViabilitySet (Stage 1587)

TEER roadmap 1517--1616, Stage 1587: `UnifiedReproductiveViabilitySet`. Separate draft, not
integrated into the formal library. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `FiniteHorizonEndogenousExistence.kernelAt_mono` (imported from `FiniteHorizonEndogenousExistence`): it applies that theorem to
the same objects and derives the kernel monotonicity statement, instantiated whole. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Duplicate scalar content reduced to the bridge/interface headline above plus the NEGATIVE and the concrete witness below; the remaining definition is kept only to state those two.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `JointMargins`, `weakestJointMargin`, `physical_without_financial_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `FiniteHorizonEndogenousExistence.kernelAt_mono` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `FiniteHorizonEndogenousExistence`: `FiniteHorizonEndogenousExistence.kernelAt_mono`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `FiniteHorizonEndogenousExistence.kernelAt_mono`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace UnifiedReproductiveViabilitySet

structure JointMargins where
  physicalMargin : ℝ
  financialMargin : ℝ
  institutionalMargin : ℝ
  coordinationMargin : ℝ

def weakestJointMargin (s : JointMargins) : ℝ :=
  min (min s.physicalMargin s.financialMargin) (min s.institutionalMargin s.coordinationMargin)

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem physical_without_financial_NEGATIVE :
    weakestJointMargin ⟨5, -1, 3, 3⟩ = -1 ∧ ¬ 0 < weakestJointMargin ⟨5, -1, 3, 3⟩ :=
  by unfold weakestJointMargin; norm_num

/-- Headline bridge/interface corollary: applies `FiniteHorizonEndogenousExistence.kernelAt_mono` to the
same objects and derives the statement instantiated whole. -/
theorem headline {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (par : @DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J inst) (menu : @GovernanceFeedbackAndAmendment.GovernanceMenu I inst inst_1) (b : InvariantDomainAndTruncation.DomainBounds) {m n : ℕ} (h1 : m ≤ n) :
    @FiniteHorizonEndogenousExistence.KernelAt I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b n ⊆ @FiniteHorizonEndogenousExistence.KernelAt I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b m :=
  @FiniteHorizonEndogenousExistence.kernelAt_mono I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b m n h1
theorem witness_concrete : weakestJointMargin ⟨5, 4, 3, 6⟩ = 3 ∧ 0 < weakestJointMargin ⟨5, 4, 3, 6⟩ :=
  by unfold weakestJointMargin; norm_num

end UnifiedReproductiveViabilitySet

#print axioms UnifiedReproductiveViabilitySet.JointMargins
#print axioms UnifiedReproductiveViabilitySet.weakestJointMargin
#print axioms UnifiedReproductiveViabilitySet.physical_without_financial_NEGATIVE
#print axioms UnifiedReproductiveViabilitySet.headline
#print axioms UnifiedReproductiveViabilitySet.witness_concrete
