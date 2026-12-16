/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GeneralProductionTechnology

/-!
# General production technology classes (Stage 1600)

Roadmap TEER 1517--1616, Stage 1600: `GeneralProductionTechnologyClasses`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `general_production_technology_classes` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the CES weights, substitution parameter, nonnegative inputs, a positive scale, and the capacity quantities.
**Derived:** nonnegativity of CES output in the stated class, the capacity threshold, and the NEGATIVE.

**Built on.** `GeneralProductionTechnology`, cited whole through the exact qualified name
`GeneralProductionTechnology.cesOutput_homogeneous_and_nonneg` in `cited_leg`, which the headline theorem applies.
Draft 1497 is prose-cited only; no production technology is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim covering all production technology classes or substitution structures; the cited CES leg is one class only. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace GeneralProductionTechnologyClasses

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @GeneralProductionTechnology.cesOutput_homogeneous_and_nonneg

/-- Stage margin: technology capacity available over capacity required. -/
def technologyMargin (available required : ℝ) : ℝ := available - required

theorem technologyMargin_nonneg_iff (available required : ℝ) :
    0 ≤ technologyMargin available required ↔ required ≤ available := by
  unfold technologyMargin
  constructor <;> intro h <;> linarith

theorem technologyMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    technologyMargin a₁ required ≤ technologyMargin a₂ required := by
  unfold technologyMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem technologyMargin_below_required_NEGATIVE :
    technologyMargin 3 10 = -7 ∧ technologyMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ technologyMargin 3 10 := by
  unfold technologyMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem general_production_technology_classes {I : Type*} [Fintype I] (a : I → ℝ) (ρ : ℝ) (hρ : ρ ≠ 0)
    (ha : ∀ i : I, 0 ≤ a i) (x : I → ℝ) (hx : ∀ i : I, 0 ≤ x i)
    (c : ℝ) (hc : 0 < c) {available required : ℝ}
    (hm : required ≤ available) :
    0 ≤ GeneralProductionTechnology.cesOutput a ρ x ∧
      0 ≤ technologyMargin available required :=
  ⟨(cited_leg a ρ hρ ha x hx c hc).2, (technologyMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    technologyMargin 12 5 = 7 ∧ 0 ≤ technologyMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold technologyMargin
  norm_num

end GeneralProductionTechnologyClasses

#print axioms GeneralProductionTechnologyClasses.cited_leg
#print axioms GeneralProductionTechnologyClasses.technologyMargin_nonneg_iff
#print axioms GeneralProductionTechnologyClasses.technologyMargin_mono_available
#print axioms GeneralProductionTechnologyClasses.technologyMargin_below_required_NEGATIVE
#print axioms GeneralProductionTechnologyClasses.general_production_technology_classes
#print axioms GeneralProductionTechnologyClasses.witness_concrete
