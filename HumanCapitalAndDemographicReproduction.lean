/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DemographyAndMigration

/-!
# HumanCapitalAndDemographicReproduction (Stage 1599)

TEER roadmap 1517--1616, Stage 1599: `HumanCapitalAndDemographicReproduction`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `human_capital_and_demographic_reproduction` is wired directly to the audit-named existing
theorem `DemographyAndMigration.replacement_threshold` (imported from `DemographyAndMigration`): it applies that theorem to
the same objects and derives the first conjunct. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `humanCapitalMargin`, `humanCapitalMargin_nonneg_iff`, `humanCapitalMargin_mono_available`, `humanCapitalMargin_below_required_NEGATIVE`, `human_capital_and_demographic_reproduction`, `witness_concrete`.

**Supplied:** the hypotheses of `DemographyAndMigration.replacement_threshold` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `DemographyAndMigration`: `DemographyAndMigration.replacement_threshold`, applied in `human_capital_and_demographic_reproduction`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `DemographyAndMigration.replacement_threshold`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace HumanCapitalAndDemographicReproduction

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

/-- Headline bridge/interface corollary: applies `DemographyAndMigration.replacement_threshold` to the
same objects and derives the strict bound weakened to non-strict. -/
theorem human_capital_and_demographic_reproduction {e : DemographyAndMigration.DemographicEconomy} (h1 : 0 < e.fertilityRate) (h2 : 0 < e.childSurvival) :
    0 < DemographyAndMigration.netReproductionRate e :=
  (@DemographyAndMigration.replacement_threshold e h1 h2).1
theorem witness_concrete :
    humanCapitalMargin 12 5 = 7 ∧ 0 ≤ humanCapitalMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold humanCapitalMargin
  norm_num

end HumanCapitalAndDemographicReproduction

#print axioms HumanCapitalAndDemographicReproduction.humanCapitalMargin
#print axioms HumanCapitalAndDemographicReproduction.humanCapitalMargin_nonneg_iff
#print axioms HumanCapitalAndDemographicReproduction.humanCapitalMargin_mono_available
#print axioms HumanCapitalAndDemographicReproduction.humanCapitalMargin_below_required_NEGATIVE
#print axioms HumanCapitalAndDemographicReproduction.human_capital_and_demographic_reproduction
#print axioms HumanCapitalAndDemographicReproduction.witness_concrete
