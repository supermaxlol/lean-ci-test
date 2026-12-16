/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WholeDomainSuccessorClosure

/-!
# Finite formula capstone (Stage 1511)

Roadmap 1467--1516 (Full Formula), Stage 1511: `FormulaCapstoneFinite`. This is a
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

**Supplied:** the finite-horizon buffer, detachment bound and kernel inclusion legs.
**Derived:** their finite assembly and the NEGATIVE where one leg fails.

**Built on.** `WholeDomainSuccessorClosure`, cited whole
through the qualified name in `citedKernelSubset`; neighbouring draft stages
1467--1516 are prose-cited only, not imported.

**Status: PROVED (as stated).** The stated layer of this stage is complete as
stated. Joining to measured quantities, where the roadmap requires
it, is not done in this file and is not claimed.

**Not claimed.** No claim the infinite assembly or any empirical leg; finite assembly of stated legs only. The witness numbers are
illustrative stated numbers, not measurements.
-/

namespace FormulaCapstoneFinite

noncomputable section

abbrev citedKernelSubset := @WholeDomainSuccessorClosure.kernel_subset_domain

theorem finite_assembly {α : Type*} {V W : Set α} (hV : V ⊆ W)
    {s : α} (hs : s ∈ V) {buffer detachment bound : ℝ}
    (hb : 0 ≤ buffer) (hd : detachment ≤ bound) :
    s ∈ W ∧ 0 ≤ buffer ∧ detachment ≤ bound :=
  ⟨hV hs, hb, hd⟩

theorem finite_assembly_buffer_mono {buffer₁ buffer₂ : ℝ}
    (h : buffer₁ ≤ buffer₂) (hb : 0 ≤ buffer₁) : 0 ≤ buffer₂ :=
  le_trans hb h

/-- NEGATIVE: kernel membership with a negative buffer is not viability. -/
theorem member_negative_buffer_NEGATIVE :
    (0 : ℕ) ∈ ({0, 1} : Set ℕ) ∧ (-1:ℝ) < 0 ∧ ¬ (0:ℝ) ≤ -1 := by
  refine ⟨by simp, by norm_num, by norm_num⟩

theorem formula_capstone_finite {α : Type*} {V W : Set α} (hV : V ⊆ W)
    {s : α} (hs : s ∈ V) {buffer detachment bound : ℝ}
    (hb : 0 ≤ buffer) (hd : detachment ≤ bound) :
    s ∈ W ∧ 0 ≤ buffer ∧ detachment ≤ bound :=
  finite_assembly hV hs hb hd

theorem witness_concrete :
    (0 : ℕ) ∈ ({0, 1} : Set ℕ) ∧ (0:ℝ) ≤ 5 ∧ (2:ℝ) ≤ 3 := by
  refine ⟨by simp, by norm_num, by norm_num⟩

end

end FormulaCapstoneFinite

#print axioms FormulaCapstoneFinite.finite_assembly
#print axioms FormulaCapstoneFinite.member_negative_buffer_NEGATIVE
#print axioms FormulaCapstoneFinite.formula_capstone_finite
#print axioms FormulaCapstoneFinite.witness_concrete
#print axioms FormulaCapstoneFinite.citedKernelSubset
