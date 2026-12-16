/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import UnifiedBoundaryAndFailureAtlas

/-!
# TEER failure and boundary atlas (Stage 1613)

Roadmap TEER 1517--1616, Stage 1613: `TEERFailureAndBoundaryAtlas`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `teer_failure_and_boundary_atlas` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the atlas quantities only; the cited catalogue length is unconditional.
**Derived:** that the landed failure catalogue has nine modes, the capacity threshold, and the NEGATIVE.

**Built on.** `UnifiedBoundaryAndFailureAtlas`, cited whole through the exact qualified name
`UnifiedBoundaryAndFailureAtlas.catalogue_length` in `cited_leg`, which the headline theorem applies.
Draft 1513 (negative atlas) is prose-cited only; the landed catalogue is reused, not duplicated.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim that the catalogue is exhaustive over TEER failure modes, instability regimes or boundaries. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace TEERFailureAndBoundaryAtlas

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @UnifiedBoundaryAndFailureAtlas.catalogue_length

/-- Stage margin: atlas capacity available over capacity required. -/
def atlasMargin (available required : ℝ) : ℝ := available - required

theorem atlasMargin_nonneg_iff (available required : ℝ) :
    0 ≤ atlasMargin available required ↔ required ≤ available := by
  unfold atlasMargin
  constructor <;> intro h <;> linarith

theorem atlasMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    atlasMargin a₁ required ≤ atlasMargin a₂ required := by
  unfold atlasMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem atlasMargin_below_required_NEGATIVE :
    atlasMargin 3 10 = -7 ∧ atlasMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ atlasMargin 3 10 := by
  unfold atlasMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem teer_failure_and_boundary_atlas {available required : ℝ} (hm : required ≤ available) :
    UnifiedBoundaryAndFailureAtlas.catalogue.length = 9 ∧
      0 ≤ atlasMargin available required :=
  ⟨cited_leg, (atlasMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    atlasMargin 12 5 = 7 ∧ 0 ≤ atlasMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold atlasMargin
  norm_num

end TEERFailureAndBoundaryAtlas

#print axioms TEERFailureAndBoundaryAtlas.cited_leg
#print axioms TEERFailureAndBoundaryAtlas.atlasMargin_nonneg_iff
#print axioms TEERFailureAndBoundaryAtlas.atlasMargin_mono_available
#print axioms TEERFailureAndBoundaryAtlas.atlasMargin_below_required_NEGATIVE
#print axioms TEERFailureAndBoundaryAtlas.teer_failure_and_boundary_atlas
#print axioms TEERFailureAndBoundaryAtlas.witness_concrete
