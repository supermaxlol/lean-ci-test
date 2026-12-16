/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IdentificationLimits

/-!
# Institutional reproduction identification (Stage 1610)

Roadmap TEER 1517--1616, Stage 1610: `InstitutionalReproductionIdentification`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `institutional_reproduction_identification` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the identification quantities only; the cited leg itself is unconditional.
**Derived:** that no estimator from the stated observables separates the two regimes, the capacity threshold, and the NEGATIVE.

**Built on.** `IdentificationLimits`, cited whole through the exact qualified name
`IdentificationLimits.identification_not_estimation` in `cited_leg`, which the headline theorem applies.
Drafts 1462 and 1489 are prose-cited only; no identification object is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No empirical test of recognised rights and productive reproduction is performed or claimed; the cited leg is an identification boundary. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace InstitutionalReproductionIdentification

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @IdentificationLimits.identification_not_estimation

/-- Stage margin: identification capacity available over capacity required. -/
def identificationMargin (available required : ℝ) : ℝ := available - required

theorem identificationMargin_nonneg_iff (available required : ℝ) :
    0 ≤ identificationMargin available required ↔ required ≤ available := by
  unfold identificationMargin
  constructor <;> intro h <;> linarith

theorem identificationMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    identificationMargin a₁ required ≤ identificationMargin a₂ required := by
  unfold identificationMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem identificationMargin_below_required_NEGATIVE :
    identificationMargin 3 10 = -7 ∧ identificationMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ identificationMargin 3 10 := by
  unfold identificationMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem institutional_reproduction_identification {available required : ℝ} (hm : required ≤ available) :
    (¬ ∃ est : ObservableMap.ObservableVector →
        IdentificationLimits.Regime,
      est (IdentificationLimits.regimeObservables
          IdentificationLimits.r0Economy) =
        IdentificationLimits.Regime.R0 ∧
      est (IdentificationLimits.regimeObservables
          IdentificationLimits.r1Economy) =
        IdentificationLimits.Regime.R1) ∧
      0 ≤ identificationMargin available required :=
  ⟨cited_leg, (identificationMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    identificationMargin 12 5 = 7 ∧ 0 ≤ identificationMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold identificationMargin
  norm_num

end InstitutionalReproductionIdentification

#print axioms InstitutionalReproductionIdentification.cited_leg
#print axioms InstitutionalReproductionIdentification.identificationMargin_nonneg_iff
#print axioms InstitutionalReproductionIdentification.identificationMargin_mono_available
#print axioms InstitutionalReproductionIdentification.identificationMargin_below_required_NEGATIVE
#print axioms InstitutionalReproductionIdentification.institutional_reproduction_identification
#print axioms InstitutionalReproductionIdentification.witness_concrete
