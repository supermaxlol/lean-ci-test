/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CertifiedAlgorithms

/-!
# Computational complexity / implementation (Stage 1737)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no separate draft. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Implementation is certified, not trusted: any bundle between a lower certificate `lo ≤ A lo + c` and an upper certificate `A up + c ≤ up` bounds the true gross output componentwise (`certified_bounds_bridge`, composing `CertifiedAlgorithms.certified_bounds`), and bisection width halves exactly, `width w n = w / 2^n` (`bisection_width_bridge`). No complexity class bound (polynomial-time equilibrium computation) is in the base; a supplied runtime field would breach the kill criterion, so complexity classification is PARTIAL -- certification and width are what is proved.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Productive matrix `A`, demand `c`, certificates `lo/up`, initial width `w` | Supplied (base hypotheses/fields) |
| Componentwise certified bounds; exact bisection width | Derived in-proof from the named base theorem |
| Polynomial-time / complexity-class claim for equilibrium computation; implementation runtime on real inputs | Not claimed; PARTIAL residual |

**NEGATIVE.** `width_positive_NEGATIVE`: at positive initial width every finite bisection width is positive -- no finite number of halvings reaches exact zero width; exactness is a limit, not a finite iterate.

**Non-vacuity.** `witness_concrete`: `width 8 3 = 1` by the width formula.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
-/

namespace ComplexityImplementation

/-- **Headline (BRIDGE).** Certified bounds composed in-proof
from `CertifiedAlgorithms.certified_bounds`. -/
theorem certified_bounds_bridge {G : Type*} [Fintype G]
    {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : SelfReproduction.Productive A)
    {c x lo up : G → ℝ}
    (hx : ∀ g, x g = SelfReproduction.mulVec A x g + c g)
    (hlo : ∀ g, lo g ≤ SelfReproduction.mulVec A lo g + c g)
    (hup : ∀ g, SelfReproduction.mulVec A up g + c g ≤ up g)
    (g : G) :
    lo g ≤ x g ∧ x g ≤ up g :=
  CertifiedAlgorithms.certified_bounds hA hP hx hlo hup g

/-- **Bisection width (separate leg).** Exact halving formula. -/
theorem bisection_width_bridge (w : ℝ) (n : ℕ) :
    CertifiedAlgorithms.width w n = w / 2 ^ n :=
  CertifiedAlgorithms.bisection_width w n

/-- **NEGATIVE.** Finite bisection never reaches zero width. -/
theorem width_positive_NEGATIVE {w : ℝ} (hw : 0 < w) (n : ℕ) :
    0 < CertifiedAlgorithms.width w n ∧
      CertifiedAlgorithms.width w n ≠ 0 := by
  rw [bisection_width_bridge]
  exact ⟨by positivity, by positivity⟩

/-- **Non-vacuity witness.** Width `8` after `3` halvings is `1`. -/
theorem witness_concrete :
    CertifiedAlgorithms.width 8 3 = 1 := by
  rw [bisection_width_bridge]
  norm_num

end ComplexityImplementation

#print axioms ComplexityImplementation.certified_bounds_bridge
#print axioms ComplexityImplementation.bisection_width_bridge
#print axioms ComplexityImplementation.width_positive_NEGATIVE
#print axioms ComplexityImplementation.witness_concrete
