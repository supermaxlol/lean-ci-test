/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import UnifiedBoundaryAndFailureAtlas

/-!
# TEERFailureAndBoundaryAtlas (Stage 1613)

TEER roadmap 1517--1616, Stage 1613: `TEERFailureAndBoundaryAtlas`. Integrated stage. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `teer_failure_and_boundary_atlas` is wired directly to the audit-named existing
theorem `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold` (imported from `UnifiedBoundaryAndFailureAtlas`): it applies that theorem to
the same objects and derives the forward direction of the iff. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: leg margins with the physical leg at minus one and the rest at one, so some leg fails and not all legs hold; the NEGATIVE drops the failing leg (all margins one), so all legs hold and none fails.

**Results.** `teer_failure_and_boundary_atlas`, `witness_concrete`, `all_legs_hold_NEGATIVE`.

**Supplied:** the hypotheses of `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `UnifiedBoundaryAndFailureAtlas`: `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold`, applied in `teer_failure_and_boundary_atlas`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace TEERFailureAndBoundaryAtlas

/-- Headline bridge/interface corollary: applies `UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold` to the
same objects and derives the forward direction of the iff. -/
theorem teer_failure_and_boundary_atlas (m : UnifiedBoundaryAndFailureAtlas.LegMargins) :
    (UnifiedBoundaryAndFailureAtlas.SomeFail m) → ¬UnifiedBoundaryAndFailureAtlas.AllHold m :=
  (@UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold m).mp
theorem witness_concrete :
    UnifiedBoundaryAndFailureAtlas.SomeFail ⟨-1, 1, 1, 1⟩ ∧
      ¬ UnifiedBoundaryAndFailureAtlas.AllHold ⟨-1, 1, 1, 1⟩ := by
  have hfail : UnifiedBoundaryAndFailureAtlas.SomeFail
      (⟨-1, 1, 1, 1⟩ :
        UnifiedBoundaryAndFailureAtlas.LegMargins) :=
    ⟨UnifiedBoundaryAndFailureAtlas.ViabilityLeg.physical, by
      norm_num [UnifiedBoundaryAndFailureAtlas.LegFails,
        UnifiedBoundaryAndFailureAtlas.margin]⟩
  exact ⟨hfail, teer_failure_and_boundary_atlas _ hfail⟩
/-- NEGATIVE: with every leg margin at one, all legs hold
and no leg fails. -/
theorem all_legs_hold_NEGATIVE :
    UnifiedBoundaryAndFailureAtlas.AllHold ⟨1, 1, 1, 1⟩ ∧
      ¬ UnifiedBoundaryAndFailureAtlas.SomeFail ⟨1, 1, 1, 1⟩ := by
  constructor
  · intro leg
    cases leg <;>
      norm_num [UnifiedBoundaryAndFailureAtlas.LegHolds,
        UnifiedBoundaryAndFailureAtlas.margin]
  · rintro ⟨leg, h⟩
    cases leg <;>
      norm_num [UnifiedBoundaryAndFailureAtlas.LegFails,
        UnifiedBoundaryAndFailureAtlas.margin] at h

end TEERFailureAndBoundaryAtlas

#print axioms TEERFailureAndBoundaryAtlas.teer_failure_and_boundary_atlas
#print axioms TEERFailureAndBoundaryAtlas.witness_concrete
#print axioms TEERFailureAndBoundaryAtlas.all_legs_hold_NEGATIVE
