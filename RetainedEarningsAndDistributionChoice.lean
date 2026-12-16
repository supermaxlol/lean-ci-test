/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StationaryDividendEquilibrium

/-!
# RetainedEarningsAndDistributionChoice (Stage 1573)

TEER roadmap 1517--1616, Stage 1573: `RetainedEarningsAndDistributionChoice`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed dividend equilibrium is the bridge leg; the allocation identity here does not re-derive the choice.

**Results.**

* `SurplusAllocation`
* `allocationResidual`
* `allocationResidual_eq_zero`
* `allocationResidual_nonneg`
* `allocations_le_of_residual_nonneg`
* `over_distribution_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** surplus and its retained, distributed and reserve allocations.
**Derived:** the unallocated residual and exact exhaustion of surplus, the NEGATIVE, and the witness arithmetic.

**Built on.** `StationaryDividendEquilibrium`: `equilibrium_exists_unique` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that the supplied allocation is optimal or an equilibrium choice. Witness numbers are stated numbers,
not measurements.
-/

namespace RetainedEarningsAndDistributionChoice

noncomputable section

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

/-- Cited landed leg, whole: `StationaryDividendEquilibrium.equilibrium_exists_unique`, imported not
re-derived. -/
abbrev cited_leg := @StationaryDividendEquilibrium.equilibrium_exists_unique

theorem headline (s : SurplusAllocation) :
    s.retained + s.distributed + s.reserveAlloc = s.surplus → allocationResidual s = 0 ∧ 0 ≤ allocationResidual s := by
  intro h; exact ⟨allocationResidual_eq_zero s h, allocationResidual_nonneg s (by linarith)⟩

theorem witness_concrete : allocationResidual ⟨10, 4, 4, 2⟩ = 0 ∧ 0 ≤ allocationResidual ⟨10, 4, 4, 2⟩ :=
  by unfold allocationResidual; norm_num

#print axioms RetainedEarningsAndDistributionChoice.SurplusAllocation
#print axioms RetainedEarningsAndDistributionChoice.allocationResidual
#print axioms RetainedEarningsAndDistributionChoice.allocationResidual_eq_zero
#print axioms RetainedEarningsAndDistributionChoice.allocationResidual_nonneg
#print axioms RetainedEarningsAndDistributionChoice.allocations_le_of_residual_nonneg
#print axioms RetainedEarningsAndDistributionChoice.over_distribution_NEGATIVE
#print axioms RetainedEarningsAndDistributionChoice.cited_leg
#print axioms RetainedEarningsAndDistributionChoice.headline
#print axioms RetainedEarningsAndDistributionChoice.witness_concrete

end

end RetainedEarningsAndDistributionChoice
