/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousHumanCapital

/-!
# Human capital and demographic reproduction (Stage 1599)

Roadmap TEER 1517--1616, Stage 1599: `HumanCapitalAndDemographicReproduction`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `human_capital_and_demographic_reproduction` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the formation cost, a positive annual return, and the capacity quantities.
**Derived:** the payback-horizon equivalence, the capacity threshold, and the NEGATIVE.

**Built on.** `EndogenousHumanCapital`, cited whole through the exact qualified name
`EndogenousHumanCapital.payback_horizon` in `cited_leg`, which the headline theorem applies.
The intergenerational productive ownership draft in drafts-1417-1466 is prose-cited only; no human-capital object is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim about population, skills or intergenerational reproduction in measured data; only the cited payback horizon is composed. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace HumanCapitalAndDemographicReproduction

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @EndogenousHumanCapital.payback_horizon

/-- Stage margin: formation capacity available over capacity required. -/
def humanCapitalMargin (available required : ℝ) : ℝ := available - required

theorem humanCapitalMargin_nonneg_iff (available required : ℝ) :
    0 ≤ humanCapitalMargin available required ↔ required ≤ available := by
  unfold humanCapitalMargin
  constructor <;> intro h <;> linarith

theorem humanCapitalMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    humanCapitalMargin a₁ required ≤ humanCapitalMargin a₂ required := by
  unfold humanCapitalMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem humanCapitalMargin_below_required_NEGATIVE :
    humanCapitalMargin 3 10 = -7 ∧ humanCapitalMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ humanCapitalMargin 3 10 := by
  unfold humanCapitalMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem human_capital_and_demographic_reproduction {cost annual available required : ℝ} (hann : 0 < annual)
    (hm : required ≤ available) :
    (∀ t : ℝ, cost ≤ EndogenousHumanCapital.cumulativeReturn t annual
        ↔ cost / annual ≤ t) ∧
      0 ≤ humanCapitalMargin available required :=
  ⟨(cited_leg hann).1, (humanCapitalMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    humanCapitalMargin 12 5 = 7 ∧ 0 ≤ humanCapitalMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold humanCapitalMargin
  norm_num

end HumanCapitalAndDemographicReproduction

#print axioms HumanCapitalAndDemographicReproduction.cited_leg
#print axioms HumanCapitalAndDemographicReproduction.humanCapitalMargin_nonneg_iff
#print axioms HumanCapitalAndDemographicReproduction.humanCapitalMargin_mono_available
#print axioms HumanCapitalAndDemographicReproduction.humanCapitalMargin_below_required_NEGATIVE
#print axioms HumanCapitalAndDemographicReproduction.human_capital_and_demographic_reproduction
#print axioms HumanCapitalAndDemographicReproduction.witness_concrete
