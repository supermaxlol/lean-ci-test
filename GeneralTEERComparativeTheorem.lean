/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComparativeFinancialArchitecture

/-!
# General TEER comparative theorem (Stage 1606)

Roadmap TEER 1517--1616, Stage 1606: `GeneralTEERComparativeTheorem`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `general_teer_comparative_theorem` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the architecture system, equality of debt-baseline and baseline capital, and the capacity quantities.
**Derived:** that the matching residual vanishes under the matched baseline, the capacity threshold, and the NEGATIVE.

**Built on.** `ComparativeFinancialArchitecture`, cited whole through the exact qualified name
`ComparativeFinancialArchitecture.matching_conditions` in `cited_leg`, which the headline theorem applies.
Drafts 1472 and 1499 are prose-cited only; no comparative frame is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim identifying which reproductive results extend across all model classes; only the cited matched-baseline condition is composed. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace GeneralTEERComparativeTheorem

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @ComparativeFinancialArchitecture.matching_conditions

/-- Stage margin: comparative capacity available over capacity required. -/
def comparativeMargin (available required : ℝ) : ℝ := available - required

theorem comparativeMargin_nonneg_iff (available required : ℝ) :
    0 ≤ comparativeMargin available required ↔ required ≤ available := by
  unfold comparativeMargin
  constructor <;> intro h <;> linarith

theorem comparativeMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    comparativeMargin a₁ required ≤ comparativeMargin a₂ required := by
  unfold comparativeMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem comparativeMargin_below_required_NEGATIVE :
    comparativeMargin 3 10 = -7 ∧ comparativeMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ comparativeMargin 3 10 := by
  unfold comparativeMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem general_teer_comparative_theorem (s : ComparativeFinancialArchitecture.ArchitectureSystem)
    {available required : ℝ}
    (heq : s.debtBaselineCapital = s.baselineCapital)
    (hm : required ≤ available) :
    ComparativeFinancialArchitecture.matchingResidualOf
        s.debtBaselineCapital s.baselineCapital = 0 ∧
      0 ≤ comparativeMargin available required :=
  ⟨(cited_leg s).2.1.2 heq, (comparativeMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    comparativeMargin 12 5 = 7 ∧ 0 ≤ comparativeMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold comparativeMargin
  norm_num

end GeneralTEERComparativeTheorem

#print axioms GeneralTEERComparativeTheorem.cited_leg
#print axioms GeneralTEERComparativeTheorem.comparativeMargin_nonneg_iff
#print axioms GeneralTEERComparativeTheorem.comparativeMargin_mono_available
#print axioms GeneralTEERComparativeTheorem.comparativeMargin_below_required_NEGATIVE
#print axioms GeneralTEERComparativeTheorem.general_teer_comparative_theorem
#print axioms GeneralTEERComparativeTheorem.witness_concrete
