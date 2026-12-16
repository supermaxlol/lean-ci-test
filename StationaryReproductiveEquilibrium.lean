/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ReproductionEquilibrium

/-!
# Stationary reproductive equilibrium (Stage 1593)

Roadmap TEER 1517--1616, Stage 1593: `StationaryReproductiveEquilibrium`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `stationary_reproductive_equilibrium` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the parameters alpha, beta and delta in their stated ranges, and the stationary capacity quantities.
**Derived:** that the stationary saving share is below one, the capacity threshold, and the NEGATIVE.

**Built on.** `ReproductionEquilibrium`, cited whole through the exact qualified name
`ReproductionEquilibrium.sstar_lt_one` in `cited_leg`, which the headline theorem applies.
Draft 1470 (kernel nonempty) and draft 1499 are prose-cited only; no stationary object is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim of existence or uniqueness of a full stationary reproductive equilibrium of the joint system; only the cited stationary-share bound is composed. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace StationaryReproductiveEquilibrium

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @ReproductionEquilibrium.sstar_lt_one

/-- Stage margin: stationary capacity available over capacity required. -/
def stationaryMargin (available required : ℝ) : ℝ := available - required

theorem stationaryMargin_nonneg_iff (available required : ℝ) :
    0 ≤ stationaryMargin available required ↔ required ≤ available := by
  unfold stationaryMargin
  constructor <;> intro h <;> linarith

theorem stationaryMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    stationaryMargin a₁ required ≤ stationaryMargin a₂ required := by
  unfold stationaryMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem stationaryMargin_below_required_NEGATIVE :
    stationaryMargin 3 10 = -7 ∧ stationaryMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ stationaryMargin 3 10 := by
  unfold stationaryMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem stationary_reproductive_equilibrium {α β δ available required : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ)
    (hm : required ≤ available) :
    LabourConverge.sstar α β δ < 1 ∧
      0 ≤ stationaryMargin available required :=
  ⟨cited_leg hα hα1 hβ hβ1 hδ, (stationaryMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    stationaryMargin 12 5 = 7 ∧ 0 ≤ stationaryMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold stationaryMargin
  norm_num

end StationaryReproductiveEquilibrium

#print axioms StationaryReproductiveEquilibrium.cited_leg
#print axioms StationaryReproductiveEquilibrium.stationaryMargin_nonneg_iff
#print axioms StationaryReproductiveEquilibrium.stationaryMargin_mono_available
#print axioms StationaryReproductiveEquilibrium.stationaryMargin_below_required_NEGATIVE
#print axioms StationaryReproductiveEquilibrium.stationary_reproductive_equilibrium
#print axioms StationaryReproductiveEquilibrium.witness_concrete
