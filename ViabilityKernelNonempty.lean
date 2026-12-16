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
overlaps a landed result, that result is cited as a bridge leg
(`cited_leg`), not re-derived. The formula reading is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel;
this stage proves only the stated scalar layer of that reading.

**Results.**

* `KernelMargins`
* `weakestMargin`
* `weakest_le_domain`
* `weakest_le_successor`
* `weakest_pos_of_all_pos`
* `all_pos_of_weakest_pos`
* `boundary_not_interior_NEGATIVE`
* `headline`
* `witness_concrete`
* `cited_leg`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal bound or criterion with its companion.

**Supplied:** the domain, successor and floor margins at a candidate state.
**Derived:** the weakest margin, its positivity criterion, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure` (Stage 1324): `SuccessorViabilityKernel`, `kernel_good`, `kernel_maximal`, `kernel_nonempty_witness`, `feasible_not_viable_kernel`. The kernel is imported, not redefined; this stage states the margin conditions at its boundary.

**Status: PARTIAL.** The stated-numbers layer above is complete as
stated. Not yet joined: the full kernel dynamics over the imported
state, the empirical measurement of the supplied quantities, and the
neighbouring Full Formula stages, which are prose-cited only and not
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

theorem weakest_le_domain (m : KernelMargins) :
    weakestMargin m ≤ m.domainMargin :=
  le_trans (min_le_left _ _) (min_le_left _ _)

theorem weakest_le_successor (m : KernelMargins) :
    weakestMargin m ≤ m.successorMargin :=
  le_trans (min_le_left _ _) (min_le_right _ _)

theorem weakest_pos_of_all_pos (m : KernelMargins)
    (h1 : 0 < m.domainMargin) (h2 : 0 < m.successorMargin)
    (h3 : 0 < m.floorMargin) : 0 < weakestMargin m :=
  lt_min (lt_min h1 h2) h3

theorem all_pos_of_weakest_pos (m : KernelMargins)
    (h : 0 < weakestMargin m) :
    0 < m.domainMargin ∧ 0 < m.successorMargin ∧ 0 < m.floorMargin :=
  ⟨lt_of_lt_of_le h (weakest_le_domain m),
   lt_of_lt_of_le h (weakest_le_successor m),
   lt_of_lt_of_le h (min_le_right _ _)⟩

/-- NEGATIVE: positive domain margin with zero successor margin is
boundary, not interior: the weakest margin is zero. -/
theorem boundary_not_interior_NEGATIVE :
    weakestMargin ⟨1, 0, 1⟩ = 0 ∧ ¬ 0 < weakestMargin ⟨1, 0, 1⟩ := by
  unfold weakestMargin; norm_num

theorem headline (m : KernelMargins)
    (h1 : 0 < m.domainMargin) (h2 : 0 < m.successorMargin)
    (h3 : 0 < m.floorMargin) :
    0 < weakestMargin m ∧ weakestMargin m ≤ m.domainMargin :=
  ⟨weakest_pos_of_all_pos m h1 h2 h3, weakest_le_domain m⟩

theorem witness_concrete : weakestMargin ⟨1, 2, 3⟩ = 1 ∧
    0 < weakestMargin ⟨1, 2, 3⟩ := by
  unfold weakestMargin; norm_num

/-- Cited landed leg, whole: the Stage 1324 kernel is inhabited at the
stationary witness (`kernel_nonempty_witness`). -/
abbrev cited_leg := WholeDomainSuccessorClosure.kernel_nonempty_witness

#print axioms ViabilityKernelNonempty.KernelMargins
#print axioms ViabilityKernelNonempty.weakestMargin
#print axioms ViabilityKernelNonempty.weakest_le_domain
#print axioms ViabilityKernelNonempty.weakest_le_successor
#print axioms ViabilityKernelNonempty.weakest_pos_of_all_pos
#print axioms ViabilityKernelNonempty.all_pos_of_weakest_pos
#print axioms ViabilityKernelNonempty.boundary_not_interior_NEGATIVE
#print axioms ViabilityKernelNonempty.headline
#print axioms ViabilityKernelNonempty.witness_concrete
#print axioms ViabilityKernelNonempty.cited_leg

end

end ViabilityKernelNonempty
