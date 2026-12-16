/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import UnifiedBoundaryAndFailureAtlas

/-!
# Reproductive feasibility gap (Stage 1595)

Roadmap TEER 1517--1616, Stage 1595: `ReproductiveFeasibilityGapTheorem`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `reproductive_feasibility_gap_theorem` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the four leg margins, a nonnegative physical margin, failure of at least one leg, and the capacity quantities.
**Derived:** that joint reproductive feasibility fails despite the physical leg holding, the capacity threshold, and the NEGATIVE.

**Built on.** `UnifiedBoundaryAndFailureAtlas`, cited whole through the exact qualified name
`UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold` in `cited_leg`, which the headline theorem applies.
Draft 1504 (boundary crisis gap) is prose-cited only; the leg-margin frame is the landed one, not a rival definition.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim that the gap set is nonempty in a measured economy; nonemptiness here is the supplied failing-leg instance transported through the cited equivalence. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace ReproductiveFeasibilityGapTheorem

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @UnifiedBoundaryAndFailureAtlas.someFail_iff_not_allHold

/-- Stage margin: reproductive capacity available over capacity required. -/
def feasibilityGapMargin (available required : ℝ) : ℝ := available - required

theorem feasibilityGapMargin_nonneg_iff (available required : ℝ) :
    0 ≤ feasibilityGapMargin available required ↔ required ≤ available := by
  unfold feasibilityGapMargin
  constructor <;> intro h <;> linarith

theorem feasibilityGapMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    feasibilityGapMargin a₁ required ≤ feasibilityGapMargin a₂ required := by
  unfold feasibilityGapMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem feasibilityGapMargin_below_required_NEGATIVE :
    feasibilityGapMargin 3 10 = -7 ∧ feasibilityGapMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ feasibilityGapMargin 3 10 := by
  unfold feasibilityGapMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem reproductive_feasibility_gap_theorem (m : UnifiedBoundaryAndFailureAtlas.LegMargins)
    {available required : ℝ}
    (hphys : 0 ≤ m.physicalMargin)
    (hfail : UnifiedBoundaryAndFailureAtlas.SomeFail m)
    (hm : required ≤ available) :
    0 ≤ m.physicalMargin ∧
      ¬ UnifiedBoundaryAndFailureAtlas.AllHold m ∧
      0 ≤ feasibilityGapMargin available required :=
  ⟨hphys, (cited_leg m).1 hfail, (feasibilityGapMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    feasibilityGapMargin 12 5 = 7 ∧ 0 ≤ feasibilityGapMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold feasibilityGapMargin
  norm_num

end ReproductiveFeasibilityGapTheorem

#print axioms ReproductiveFeasibilityGapTheorem.cited_leg
#print axioms ReproductiveFeasibilityGapTheorem.feasibilityGapMargin_nonneg_iff
#print axioms ReproductiveFeasibilityGapTheorem.feasibilityGapMargin_mono_available
#print axioms ReproductiveFeasibilityGapTheorem.feasibilityGapMargin_below_required_NEGATIVE
#print axioms ReproductiveFeasibilityGapTheorem.reproductive_feasibility_gap_theorem
#print axioms ReproductiveFeasibilityGapTheorem.witness_concrete
