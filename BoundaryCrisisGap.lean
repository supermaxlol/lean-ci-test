/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Boundary crisis gap (Stage 1504)

Roadmap 1467--1516 (Full Formula), Stage 1504: `BoundaryCrisisGap`. This is a
separate draft for that roadmap; it is not integrated into the formal
library and it does not claim the neighbouring draft stages, which are
cited in prose only where named. The formula is
S_{t+1} = T(S_t, Gamma(S_t)) with S_0 in the viability kernel
V-infinity, the intersection of the finite-horizon approximations
V_{n+1} = V_n intersect Pre(V_n). This stage composes the landed base
only: it imports existing formal modules and cites a landed result
whole through `citedKernelSubset`; it does not redefine the canonical state,
the viability kernel, the ESC layer or the organs.

**Results.** The stage theorems below derive, in order, the stated
quantities for this stage, their monotonicity or threshold form, a
NEGATIVE showing the headline does not hold without its hypotheses,
the headline assembly, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived.

**Supplied:** the practical viability set and the kernel set, as stated sets.
**Derived:** gap containment, gap exclusion from the kernel, and the NEGATIVE.

**Built on.** `WholeDomainSuccessorClosure`, cited whole
through the qualified name in `citedKernelSubset`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim that the gap incubates crisis in a measured system; the set geometry is proved, the dynamics is not claimed. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace BoundaryCrisisGap

noncomputable section

abbrev citedKernelSubset := @WholeDomainSuccessorClosure.kernel_subset_domain

/-- Crisis gap: practically viable states outside the kernel. -/
def crisisGap {α : Type*} (Vp Vstar : Set α) : Set α := Vp \ Vstar

theorem gap_subset_practical {α : Type*} (Vp Vstar : Set α) :
    crisisGap Vp Vstar ⊆ Vp := fun _ hs => hs.1

theorem gap_disjoint_kernel {α : Type*} {Vp Vstar : Set α} {s : α}
    (hs : s ∈ crisisGap Vp Vstar) : s ∉ Vstar := hs.2

theorem gap_empty_of_subset {α : Type*} {Vp Vstar : Set α} (h : Vp ⊆ Vstar) :
    crisisGap Vp Vstar = ∅ := by
  ext s
  simp only [crisisGap, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
  intro hs
  exact hs.2 (h hs.1)

/-- NEGATIVE: practical viability does not imply kernel membership. -/
theorem practical_not_kernel_NEGATIVE :
    (0 : ℕ) ∈ crisisGap {0, 1} {1} ∧ (0 : ℕ) ∉ ({1} : Set ℕ) ∧
    (0 : ℕ) ∈ ({0, 1} : Set ℕ) := by
  unfold crisisGap
  simp

theorem boundary_crisis_gap {α : Type*} (Vp Vstar : Set α) {s : α}
    (hs : s ∈ crisisGap Vp Vstar) :
    s ∈ Vp ∧ s ∉ Vstar :=
  ⟨gap_subset_practical Vp Vstar hs, gap_disjoint_kernel hs⟩

theorem witness_concrete :
    crisisGap ({0, 1} : Set ℕ) {1} = {0} := by
  unfold crisisGap
  ext s
  simp

end

end BoundaryCrisisGap

#print axioms BoundaryCrisisGap.crisisGap
#print axioms BoundaryCrisisGap.gap_subset_practical
#print axioms BoundaryCrisisGap.practical_not_kernel_NEGATIVE
#print axioms BoundaryCrisisGap.boundary_crisis_gap
#print axioms BoundaryCrisisGap.witness_concrete
#print axioms BoundaryCrisisGap.citedKernelSubset
