/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CanonicalModelArchitecture

/-!
# TEERPropositionDependencyMap (Stage 1607)

TEER roadmap 1517--1616, Stage 1607: `TEERPropositionDependencyMap`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `teer_proposition_dependency_map` is wired directly to the audit-named existing
theorem `CanonicalModelArchitecture.canonical_no_duplicate` (imported from `CanonicalModelArchitecture`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `dependencyMargin`, `dependencyMargin_nonneg_iff`, `dependencyMargin_mono_available`, `dependencyMargin_below_required_NEGATIVE`, `teer_proposition_dependency_map`, `witness_concrete`.

**Supplied:** the hypotheses of `CanonicalModelArchitecture.canonical_no_duplicate` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `CanonicalModelArchitecture`: `CanonicalModelArchitecture.canonical_no_duplicate`, applied in `teer_proposition_dependency_map`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `CanonicalModelArchitecture.canonical_no_duplicate`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace TEERPropositionDependencyMap

/-- Stage margin: dependency capacity available over capacity required. -/
def dependencyMargin (available required : ℝ) : ℝ := available - required

theorem dependencyMargin_nonneg_iff (available required : ℝ) :
    0 ≤ dependencyMargin available required ↔ required ≤ available := by
  unfold dependencyMargin
  constructor <;> intro h <;> linarith

theorem dependencyMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    dependencyMargin a₁ required ≤ dependencyMargin a₂ required := by
  unfold dependencyMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem dependencyMargin_below_required_NEGATIVE :
    dependencyMargin 3 10 = -7 ∧ dependencyMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ dependencyMargin 3 10 := by
  unfold dependencyMargin
  norm_num

/-- Headline bridge/interface corollary: applies `CanonicalModelArchitecture.canonical_no_duplicate` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem teer_proposition_dependency_map (registry : List CanonicalModelArchitecture.ModuleRecord) (h1 : CanonicalModelArchitecture.CanonicalRegistry registry) :
    ∀ (name : String), ¬CanonicalModelArchitecture.DuplicateName registry name :=
  (@CanonicalModelArchitecture.canonical_no_duplicate registry h1)

theorem witness_concrete :
    dependencyMargin 12 5 = 7 ∧ 0 ≤ dependencyMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold dependencyMargin
  norm_num

end TEERPropositionDependencyMap

#print axioms TEERPropositionDependencyMap.dependencyMargin
#print axioms TEERPropositionDependencyMap.dependencyMargin_nonneg_iff
#print axioms TEERPropositionDependencyMap.dependencyMargin_mono_available
#print axioms TEERPropositionDependencyMap.dependencyMargin_below_required_NEGATIVE
#print axioms TEERPropositionDependencyMap.teer_proposition_dependency_map
#print axioms TEERPropositionDependencyMap.witness_concrete
