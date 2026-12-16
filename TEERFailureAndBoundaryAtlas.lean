/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import UnifiedBoundaryAndFailureAtlas

/-!
# TEERFailureAndBoundaryAtlas (Stage 1613)

TEER roadmap 1517--1616, Stage 1613: `TEERFailureAndBoundaryAtlas`. Separate draft, not
integrated into the formal library. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `teer_failure_and_boundary_atlas` is wired directly to the audit-named existing
theorem `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold` (imported from `UnifiedBoundaryAndFailureAtlas`): it applies that theorem to
the same objects and derives the forward direction of the iff. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Duplicate scalar content reduced to the bridge/interface headline above plus the NEGATIVE and the concrete witness below; the remaining definition is kept only to state those two.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `atlasMargin`, `atlasMargin_below_required_NEGATIVE`, `teer_failure_and_boundary_atlas`, `witness_concrete`.

**Supplied:** the hypotheses of `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `UnifiedBoundaryAndFailureAtlas`: `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold`, applied in `teer_failure_and_boundary_atlas`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace TEERFailureAndBoundaryAtlas

/-- Stage margin: atlas capacity available over capacity required. -/
def atlasMargin (available required : ℝ) : ℝ := available - required

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem atlasMargin_below_required_NEGATIVE :
    atlasMargin 3 10 = -7 ∧ atlasMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ atlasMargin 3 10 := by
  unfold atlasMargin
  norm_num

/-- Headline bridge/interface corollary: applies `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold` to the
same objects and derives the forward direction of the iff. -/
theorem teer_failure_and_boundary_atlas (m : UnifiedBoundaryAndFailureAtlas.LegMargins) :
    (UnifiedBoundaryAndFailureAtlas.SomeFail m) → ¬UnifiedBoundaryAndFailureAtlas.AllHold m :=
  (@UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold m).mp

theorem witness_concrete :
    atlasMargin 12 5 = 7 ∧ 0 ≤ atlasMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold atlasMargin
  norm_num

end TEERFailureAndBoundaryAtlas

#print axioms TEERFailureAndBoundaryAtlas.atlasMargin
#print axioms TEERFailureAndBoundaryAtlas.atlasMargin_below_required_NEGATIVE
#print axioms TEERFailureAndBoundaryAtlas.teer_failure_and_boundary_atlas
#print axioms TEERFailureAndBoundaryAtlas.witness_concrete
