/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DemographyAndMigration

/-!
# Demographics / generational (Stage 1732)

Separate draft in `drafts-1667-closure/`; not integrated into the
formal library and not published. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no separate draft. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Generational replacement is a threshold theorem, not a supplied growth rate: next-generation adults equal `netReproductionRate e * adults`, shrinking below, fixed at, and growing above replacement `1` (`replacement_threshold_bridge`, extracting `DemographyAndMigration.replacement_threshold`). Fertility and survival are supplied fields; deriving them from household optimisation in the joint tuple would be a new supplied field, so endogenous fertility is PARTIAL.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Fertility rate, child survival and other demographic fields | Supplied (base hypotheses/fields) |
| Net reproduction rate sign, generational map and the three threshold regimes | Derived in-proof from the named base theorem |
| Endogenous fertility/survival derived from joint tuple; age-structure identification with ownership cohorts | Not claimed; PARTIAL residual |

**NEGATIVE.** `below_replacement_shrinks_NEGATIVE`: if `netReproductionRate e < 1` every positive adult generation strictly shrinks -- no stationary positive generation exists below replacement.

**Non-vacuity.** `witness_concrete`: the threshold equivalence `netReproductionRate e < 1 ↔ fertilityRate < 1 / childSurvival` at positive fertility/survival, extracted from the base theorem.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
-/

namespace DemographicsGenerational

open DemographyAndMigration

/-- **Headline (BRIDGE).** Replacement threshold extracted from
`DemographyAndMigration.replacement_threshold`. -/
theorem replacement_threshold_bridge {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsc : 0 < e.childSurvival) :
    0 < netReproductionRate e ∧
    (∀ adults : ℝ, 0 < adults →
      (netReproductionRate e < 1 → generationAdults e adults < adults) ∧
      (netReproductionRate e = 1 → generationAdults e adults = adults) ∧
      (1 < netReproductionRate e → adults < generationAdults e adults)) :=
  ⟨(replacement_threshold hf hsc).1,
    (replacement_threshold hf hsc).2.2.1⟩

/-- **NEGATIVE.** Below replacement, positive generations shrink
strictly; stationarity at a positive level is impossible. -/
theorem below_replacement_shrinks_NEGATIVE {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsc : 0 < e.childSurvival)
    (hbelow : netReproductionRate e < 1) {adults : ℝ}
    (ha : 0 < adults) :
    generationAdults e adults < adults ∧
      generationAdults e adults ≠ adults :=
  ⟨((replacement_threshold hf hsc).2.2.1 adults ha).1 hbelow,
    ne_of_lt (((replacement_threshold hf hsc).2.2.1 adults ha).1 hbelow)⟩

/-- **Non-vacuity witness.** Threshold in fertility units. -/
theorem witness_concrete {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsc : 0 < e.childSurvival) :
    (netReproductionRate e < 1 ↔
      e.fertilityRate < 1 / e.childSurvival) ∧
    0 < netReproductionRate e :=
  ⟨(replacement_threshold hf hsc).2.2.2.1,
    (replacement_threshold hf hsc).1⟩

end DemographicsGenerational

#print axioms DemographicsGenerational.replacement_threshold_bridge
#print axioms DemographicsGenerational.below_replacement_shrinks_NEGATIVE
#print axioms DemographicsGenerational.witness_concrete
