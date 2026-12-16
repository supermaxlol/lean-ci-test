/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FiniteHorizonEndogenousExistence

/-!
# ReproductiveKernelExistence (Stage 1591)

TEER roadmap 1517--1616, Stage 1591: `ReproductiveKernelExistence`. Separate draft, not
integrated into the formal library. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `FiniteHorizonEndogenousExistence.finite_existence_from_kernel` (imported from `FiniteHorizonEndogenousExistence`): it applies that theorem to
the same objects and derives the first conjunct. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Duplicate scalar content reduced to the bridge/interface headline above plus the NEGATIVE and the concrete witness below; the remaining definition is kept only to state those two.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `ExistenceMargins`, `weakestExistenceMargin`, `boundary_not_interior_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `FiniteHorizonEndogenousExistence.finite_existence_from_kernel` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `FiniteHorizonEndogenousExistence`: `FiniteHorizonEndogenousExistence.finite_existence_from_kernel`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `FiniteHorizonEndogenousExistence.finite_existence_from_kernel`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace ReproductiveKernelExistence

structure ExistenceMargins where
  physicalMargin : ℝ
  financialMargin : ℝ
  institutionalMargin : ℝ

def weakestExistenceMargin (s : ExistenceMargins) : ℝ :=
  min (min s.physicalMargin s.financialMargin) s.institutionalMargin

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem boundary_not_interior_NEGATIVE :
    weakestExistenceMargin ⟨3, 0, 3⟩ = 0 ∧ ¬ 0 < weakestExistenceMargin ⟨3, 0, 3⟩ :=
  by unfold weakestExistenceMargin; norm_num

/-- Headline bridge/interface corollary: applies `FiniteHorizonEndogenousExistence.finite_existence_from_kernel` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem headline {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (par : @DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J inst) (menu : @GovernanceFeedbackAndAmendment.GovernanceMenu I inst inst_1) (b : InvariantDomainAndTruncation.DomainBounds) (s0 : ESCBookBudgetDynamics.EndogenousState I P J) (h1 : DynamicComputeEquilibriumState.ParamsValid par) (h2 : 0 < b.Kmin) (h3 : 0 ≤ b.Kcmin) :
    ∀ (T : ℕ), s0 ∈ @FiniteHorizonEndogenousExistence.KernelAt I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b T → ∃ eq : @EndogenousFiniteHorizonExistence.EndogenousEquilibrium I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b T, eq.state 0 = s0 :=
  (@FiniteHorizonEndogenousExistence.finite_existence_from_kernel I κ J P inst inst_1 inst_2 inst_3 inst_4 par h1 menu b h2 h3 s0).1
theorem witness_concrete : weakestExistenceMargin ⟨4, 3, 5⟩ = 3 ∧ 0 < weakestExistenceMargin ⟨4, 3, 5⟩ :=
  by unfold weakestExistenceMargin; norm_num

end ReproductiveKernelExistence

#print axioms ReproductiveKernelExistence.ExistenceMargins
#print axioms ReproductiveKernelExistence.weakestExistenceMargin
#print axioms ReproductiveKernelExistence.boundary_not_interior_NEGATIVE
#print axioms ReproductiveKernelExistence.headline
#print axioms ReproductiveKernelExistence.witness_concrete
