/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import NaturalCapitalAndClimateTransition

/-!
# Ecological and natural capital viability (Stage 1602)

Roadmap TEER 1517--1616, Stage 1602: `EcologicalAndNaturalCapitalViability`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `ecological_and_natural_capital_viability` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the natural-capital system, its stock at or above the critical stock, a nonnegative net change, and the regeneration quantities.
**Derived:** that the next natural stock stays at or above the critical stock, the regeneration threshold, and the NEGATIVE.

**Built on.** `NaturalCapitalAndClimateTransition`, cited whole through the exact qualified name
`NaturalCapitalAndClimateTransition.critical_stock_threshold` in `cited_leg`, which the headline theorem applies.
No draft in 1417--1516 is imported; this stage bridges to the landed natural-capital system only.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim of intergenerational ecological viability in measured ecosystems; only the cited critical-stock threshold is composed. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace EcologicalAndNaturalCapitalViability

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @NaturalCapitalAndClimateTransition.critical_stock_threshold

/-- Stage margin: regeneration available over regeneration required. -/
def ecologicalMargin (available required : ℝ) : ℝ := available - required

theorem ecologicalMargin_nonneg_iff (available required : ℝ) :
    0 ≤ ecologicalMargin available required ↔ required ≤ available := by
  unfold ecologicalMargin
  constructor <;> intro h <;> linarith

theorem ecologicalMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    ecologicalMargin a₁ required ≤ ecologicalMargin a₂ required := by
  unfold ecologicalMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem ecologicalMargin_below_required_NEGATIVE :
    ecologicalMargin 3 10 = -7 ∧ ecologicalMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ ecologicalMargin 3 10 := by
  unfold ecologicalMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem ecological_and_natural_capital_viability (c : NaturalCapitalAndClimateTransition.NaturalCapitalSystem)
    {available required : ℝ}
    (hstock : c.criticalStock ≤ c.naturalStock)
    (hnet : 0 ≤ NaturalCapitalAndClimateTransition.netChange c)
    (hm : required ≤ available) :
    c.criticalStock ≤ NaturalCapitalAndClimateTransition.naturalNext c ∧
      0 ≤ ecologicalMargin available required :=
  ⟨(cited_leg c).2.2.1 hstock hnet, (ecologicalMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    ecologicalMargin 12 5 = 7 ∧ 0 ≤ ecologicalMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold ecologicalMargin
  norm_num

end EcologicalAndNaturalCapitalViability

#print axioms EcologicalAndNaturalCapitalViability.cited_leg
#print axioms EcologicalAndNaturalCapitalViability.ecologicalMargin_nonneg_iff
#print axioms EcologicalAndNaturalCapitalViability.ecologicalMargin_mono_available
#print axioms EcologicalAndNaturalCapitalViability.ecologicalMargin_below_required_NEGATIVE
#print axioms EcologicalAndNaturalCapitalViability.ecological_and_natural_capital_viability
#print axioms EcologicalAndNaturalCapitalViability.witness_concrete
