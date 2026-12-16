/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# MaximalReproductiveViabilityKernel (Stage 1590)

TEER roadmap 1517--1616, Stage 1590: `MaximalReproductiveViabilityKernel`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed kernel maximality is cited whole; the kernel is imported, not redefined or enlarged here.

**Results.**

* `KernelGapPosition`
* `kernelGap`
* `kernelGap_nonneg`
* `candidate_le_of_gap_nonneg`
* `kernelGap_eq_zero`
* `candidate_beyond_kernel_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** candidate, kernel and outside margins.
**Derived:** the gap between kernel margin and candidate margin, the NEGATIVE, and the witness arithmetic.

**Built on.** `WholeDomainSuccessorClosure`: `kernel_maximal` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that the scalar gap characterises set maximality beyond the cited leg. Witness numbers are stated numbers,
not measurements.
-/

namespace MaximalReproductiveViabilityKernel

noncomputable section

structure KernelGapPosition where
  candidateMargin : ℝ
  kernelMargin : ℝ
  outsideMargin : ℝ

def kernelGap (s : KernelGapPosition) : ℝ :=
  s.kernelMargin - s.candidateMargin

theorem kernelGap_nonneg (s : KernelGapPosition) :
    s.candidateMargin ≤ s.kernelMargin → 0 ≤ kernelGap s :=
  by intro h; unfold kernelGap; linarith

theorem candidate_le_of_gap_nonneg (s : KernelGapPosition) :
    0 ≤ kernelGap s → s.candidateMargin ≤ s.kernelMargin :=
  by intro h; unfold kernelGap at h; linarith

theorem kernelGap_eq_zero (s : KernelGapPosition) :
    s.candidateMargin = s.kernelMargin → kernelGap s = 0 :=
  by intro h; unfold kernelGap; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem candidate_beyond_kernel_NEGATIVE :
    kernelGap ⟨9, 5, 1⟩ = -4 ∧ ¬ 0 ≤ kernelGap ⟨9, 5, 1⟩ :=
  by unfold kernelGap; norm_num

/-- Cited landed leg, whole: `WholeDomainSuccessorClosure.kernel_maximal`, imported not
re-derived. -/
abbrev cited_leg := @WholeDomainSuccessorClosure.kernel_maximal

theorem headline (s : KernelGapPosition) :
    s.candidateMargin ≤ s.kernelMargin → 0 ≤ kernelGap s ∧ s.candidateMargin ≤ s.kernelMargin := by
  intro h; exact ⟨kernelGap_nonneg s h, candidate_le_of_gap_nonneg s (kernelGap_nonneg s h)⟩

theorem witness_concrete : kernelGap ⟨3, 5, 1⟩ = 2 ∧ 0 ≤ kernelGap ⟨3, 5, 1⟩ :=
  by unfold kernelGap; norm_num

#print axioms MaximalReproductiveViabilityKernel.KernelGapPosition
#print axioms MaximalReproductiveViabilityKernel.kernelGap
#print axioms MaximalReproductiveViabilityKernel.kernelGap_nonneg
#print axioms MaximalReproductiveViabilityKernel.candidate_le_of_gap_nonneg
#print axioms MaximalReproductiveViabilityKernel.kernelGap_eq_zero
#print axioms MaximalReproductiveViabilityKernel.candidate_beyond_kernel_NEGATIVE
#print axioms MaximalReproductiveViabilityKernel.cited_leg
#print axioms MaximalReproductiveViabilityKernel.headline
#print axioms MaximalReproductiveViabilityKernel.witness_concrete

end

end MaximalReproductiveViabilityKernel
