/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import NaturalCapitalAndClimateTransition

/-!
# EcologicalAndNaturalCapitalViability (Stage 1602)

TEER roadmap 1517--1616, Stage 1602: `EcologicalAndNaturalCapitalViability`. Separate draft, not
integrated into the formal library. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `ecological_and_natural_capital_viability` is wired directly to the audit-named existing
theorem `NaturalCapitalAndClimateTransition.regeneration_and_extraction_balance` (imported from `NaturalCapitalAndClimateTransition`): it applies that theorem to
the same objects and derives the first-and-last conjuncts of the 5-fold conjunction. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Duplicate scalar content reduced to the bridge/interface headline above plus the NEGATIVE and the concrete witness below; the remaining definition is kept only to state those two.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `ecologicalMargin`, `ecologicalMargin_below_required_NEGATIVE`, `ecological_and_natural_capital_viability`, `witness_concrete`.

**Supplied:** the hypotheses of `NaturalCapitalAndClimateTransition.regeneration_and_extraction_balance` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `NaturalCapitalAndClimateTransition`: `NaturalCapitalAndClimateTransition.regeneration_and_extraction_balance`, applied in `ecological_and_natural_capital_viability`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `NaturalCapitalAndClimateTransition.regeneration_and_extraction_balance`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace EcologicalAndNaturalCapitalViability

/-- Stage margin: regeneration available over regeneration required. -/
def ecologicalMargin (available required : ℝ) : ℝ := available - required

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem ecologicalMargin_below_required_NEGATIVE :
    ecologicalMargin 3 10 = -7 ∧ ecologicalMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ ecologicalMargin 3 10 := by
  unfold ecologicalMargin
  norm_num

/-- Headline bridge/interface corollary: applies `NaturalCapitalAndClimateTransition.regeneration_and_extraction_balance` to the
same objects and derives the first-and-last conjuncts of the 5-fold conjunction. -/
theorem ecological_and_natural_capital_viability (c : NaturalCapitalAndClimateTransition.NaturalCapitalSystem) :
    (c.naturalStock ≤ NaturalCapitalAndClimateTransition.naturalNext c ↔ c.extraction + c.degradation ≤ c.regeneration + c.restoration) ∧ (0 ≤ NaturalCapitalAndClimateTransition.netChange c ↔ c.extraction + c.degradation ≤ c.regeneration + c.restoration) :=
  by
  have h := (@NaturalCapitalAndClimateTransition.regeneration_and_extraction_balance c)
  exact ⟨h.1, h.2.2.2.2⟩

theorem witness_concrete :
    ecologicalMargin 12 5 = 7 ∧ 0 ≤ ecologicalMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold ecologicalMargin
  norm_num

end EcologicalAndNaturalCapitalViability

#print axioms EcologicalAndNaturalCapitalViability.ecologicalMargin
#print axioms EcologicalAndNaturalCapitalViability.ecologicalMargin_below_required_NEGATIVE
#print axioms EcologicalAndNaturalCapitalViability.ecological_and_natural_capital_viability
#print axioms EcologicalAndNaturalCapitalViability.witness_concrete
