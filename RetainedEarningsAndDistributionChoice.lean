/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EscReplacementAndDistribution

/-!
# RetainedEarningsAndDistributionChoice (Stage 1573)

TEER roadmap 1517--1616, Stage 1573: `RetainedEarningsAndDistributionChoice`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `EscReplacementAndDistribution.distributions_only_free` (imported from `EscReplacementAndDistribution`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `SurplusAllocation`, `allocationResidual`, `allocationResidual_eq_zero`, `allocationResidual_nonneg`, `allocations_le_of_residual_nonneg`, `over_distribution_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `EscReplacementAndDistribution.distributions_only_free` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `EscReplacementAndDistribution`: `EscReplacementAndDistribution.distributions_only_free`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `EscReplacementAndDistribution.distributions_only_free`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace RetainedEarningsAndDistributionChoice

structure SurplusAllocation where
  surplus : ℝ
  retained : ℝ
  distributed : ℝ
  reserveAlloc : ℝ

def allocationResidual (s : SurplusAllocation) : ℝ :=
  s.surplus - s.retained - s.distributed - s.reserveAlloc

theorem allocationResidual_eq_zero (s : SurplusAllocation) :
    s.retained + s.distributed + s.reserveAlloc = s.surplus → allocationResidual s = 0 :=
  by intro h; unfold allocationResidual; linarith

theorem allocationResidual_nonneg (s : SurplusAllocation) :
    s.retained + s.distributed + s.reserveAlloc ≤ s.surplus → 0 ≤ allocationResidual s :=
  by intro h; unfold allocationResidual; linarith

theorem allocations_le_of_residual_nonneg (s : SurplusAllocation) :
    0 ≤ allocationResidual s → s.retained + s.distributed + s.reserveAlloc ≤ s.surplus :=
  by intro h; unfold allocationResidual at h; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem over_distribution_NEGATIVE :
    allocationResidual ⟨10, 4, 5, 3⟩ = -2 ∧ ¬ 0 ≤ allocationResidual ⟨10, 4, 5, 3⟩ :=
  by unfold allocationResidual; norm_num

/-- Headline bridge/interface corollary: applies `EscReplacementAndDistribution.distributions_only_free` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem headline {P : Type*} {b : RecognisedReceipts.DatedBook P} {lines : ComputeFirmBudgetPath.Budget} {H : Type*} [inst : Fintype H] (α : H → ℝ) (h1 : (∀ (i : H), 0 ≤ α i)) (h2 : ∑ i, α i = 1) :
    ∀ (t : ℕ) (xs : List ℝ), 0 ≤ lines.distributions t → lines.distributions t ≤ (EscFinancedProject.escBudget b lines).freeCash t - FormationLedgerCore.bufferNeeded xs → lines.distributions t ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧ FormationLedgerCore.CashSafe ((EscFinancedProject.escBudget b lines).freeCash t - lines.distributions t) xs ∧ ∑ i, α i * lines.distributions t = lines.distributions t ∧ ∀ (i : H), 0 ≤ α i * lines.distributions t :=
  (@EscReplacementAndDistribution.distributions_only_free P b lines H inst α h1 h2)

theorem witness_concrete : allocationResidual ⟨10, 4, 4, 2⟩ = 0 ∧ 0 ≤ allocationResidual ⟨10, 4, 4, 2⟩ :=
  by unfold allocationResidual; norm_num

end RetainedEarningsAndDistributionChoice

#print axioms RetainedEarningsAndDistributionChoice.SurplusAllocation
#print axioms RetainedEarningsAndDistributionChoice.allocationResidual
#print axioms RetainedEarningsAndDistributionChoice.allocationResidual_eq_zero
#print axioms RetainedEarningsAndDistributionChoice.allocationResidual_nonneg
#print axioms RetainedEarningsAndDistributionChoice.allocations_le_of_residual_nonneg
#print axioms RetainedEarningsAndDistributionChoice.over_distribution_NEGATIVE
#print axioms RetainedEarningsAndDistributionChoice.headline
#print axioms RetainedEarningsAndDistributionChoice.witness_concrete
