/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# ReproductiveKernelExistence (Stage 1591)

TEER roadmap 1517--1616, Stage 1591: `ReproductiveKernelExistence`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed kernel non-emptiness witness is cited whole; existence is not re-proved from the scalar margins.

**Results.**

* `ExistenceMargins`
* `weakestExistenceMargin`
* `weakest_le_physical`
* `weakest_le_institutional`
* `weakest_pos_of_all_pos`
* `boundary_not_interior_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** physical, financial and institutional margins at a candidate state.
**Derived:** the weakest margin and its interior-positivity criterion, the NEGATIVE, and the witness arithmetic.

**Built on.** `WholeDomainSuccessorClosure`: `kernel_nonempty_witness` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that positive supplied margins alone construct a kernel state; that construction is the cited leg. Witness numbers are stated numbers,
not measurements.
-/

namespace ReproductiveKernelExistence

noncomputable section

structure ExistenceMargins where
  physicalMargin : ℝ
  financialMargin : ℝ
  institutionalMargin : ℝ

def weakestExistenceMargin (s : ExistenceMargins) : ℝ :=
  min (min s.physicalMargin s.financialMargin) s.institutionalMargin

theorem weakest_le_physical (s : ExistenceMargins) :
    weakestExistenceMargin s ≤ s.physicalMargin :=
  le_trans (min_le_left _ _) (min_le_left _ _)

theorem weakest_le_institutional (s : ExistenceMargins) :
    weakestExistenceMargin s ≤ s.institutionalMargin :=
  min_le_right _ _

theorem weakest_pos_of_all_pos (s : ExistenceMargins) :
    0 < s.physicalMargin → 0 < s.financialMargin → 0 < s.institutionalMargin → 0 < weakestExistenceMargin s :=
  by intro h1 h2 h3; unfold weakestExistenceMargin; exact lt_min (lt_min h1 h2) h3

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem boundary_not_interior_NEGATIVE :
    weakestExistenceMargin ⟨3, 0, 3⟩ = 0 ∧ ¬ 0 < weakestExistenceMargin ⟨3, 0, 3⟩ :=
  by unfold weakestExistenceMargin; norm_num

/-- Cited landed leg, whole: `WholeDomainSuccessorClosure.kernel_nonempty_witness`, imported not
re-derived. -/
abbrev cited_leg := @WholeDomainSuccessorClosure.kernel_nonempty_witness

theorem headline (s : ExistenceMargins) :
    0 < s.physicalMargin → 0 < s.financialMargin → 0 < s.institutionalMargin → 0 < weakestExistenceMargin s ∧ weakestExistenceMargin s ≤ s.physicalMargin := by
  intro h1 h2 h3; exact ⟨weakest_pos_of_all_pos s h1 h2 h3, weakest_le_physical s⟩

theorem witness_concrete : weakestExistenceMargin ⟨4, 3, 5⟩ = 3 ∧ 0 < weakestExistenceMargin ⟨4, 3, 5⟩ :=
  by unfold weakestExistenceMargin; norm_num

#print axioms ReproductiveKernelExistence.ExistenceMargins
#print axioms ReproductiveKernelExistence.weakestExistenceMargin
#print axioms ReproductiveKernelExistence.weakest_le_physical
#print axioms ReproductiveKernelExistence.weakest_le_institutional
#print axioms ReproductiveKernelExistence.weakest_pos_of_all_pos
#print axioms ReproductiveKernelExistence.boundary_not_interior_NEGATIVE
#print axioms ReproductiveKernelExistence.cited_leg
#print axioms ReproductiveKernelExistence.headline
#print axioms ReproductiveKernelExistence.witness_concrete

end

end ReproductiveKernelExistence
