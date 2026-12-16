/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership

/-!
# Post-wage distributional reproduction (Stage 1604)

Roadmap TEER 1517--1616, Stage 1604: `PostWageDistributionalReproduction`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `post_wage_distributional_reproduction` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the wage and ownership shares, revenue, a labour share in range, an ownership floor for the household, and the capacity quantities.
**Derived:** the household income floor as wages shrink, the capacity threshold, and the NEGATIVE.

**Built on.** `AutomationOwnership`, cited whole through the exact qualified name
`AutomationOwnership.income_floor` in `cited_leg`, which the headline theorem applies.
Drafts 1459 and 1498 are prose-cited only; this is a bridge to the landed income floor, not a duplicate post-wage model.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim that household demand is sustained at zero wages in a measured economy; the floor is conditional on the supplied ownership floor and revenue. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace PostWageDistributionalReproduction

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @AutomationOwnership.income_floor

/-- Stage margin: household capacity available over capacity required. -/
def postWageMargin (available required : ℝ) : ℝ := available - required

theorem postWageMargin_nonneg_iff (available required : ℝ) :
    0 ≤ postWageMargin available required ↔ required ≤ available := by
  unfold postWageMargin
  constructor <;> intro h <;> linarith

theorem postWageMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    postWageMargin a₁ required ≤ postWageMargin a₂ required := by
  unfold postWageMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem postWageMargin_below_required_NEGATIVE :
    postWageMargin 3 10 = -7 ∧ postWageMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ postWageMargin 3 10 := by
  unfold postWageMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem post_wage_distributional_reproduction {H : Type*} [Fintype H] (wsh θ : H → ℝ) (R lam m : ℝ) (h : H)
    {available required : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hw : 0 ≤ wsh h)
    (hR : 0 ≤ R) (hfloor : m ≤ θ h) (hm : required ≤ available) :
    (1 - lam) * m * R ≤ AutomationOwnership.income wsh θ R lam h ∧
      0 ≤ postWageMargin available required :=
  ⟨cited_leg wsh θ R lam m h hlam0 hlam1 hw hR hfloor, (postWageMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    postWageMargin 12 5 = 7 ∧ 0 ≤ postWageMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold postWageMargin
  norm_num

end PostWageDistributionalReproduction

#print axioms PostWageDistributionalReproduction.cited_leg
#print axioms PostWageDistributionalReproduction.postWageMargin_nonneg_iff
#print axioms PostWageDistributionalReproduction.postWageMargin_mono_available
#print axioms PostWageDistributionalReproduction.postWageMargin_below_required_NEGATIVE
#print axioms PostWageDistributionalReproduction.post_wage_distributional_reproduction
#print axioms PostWageDistributionalReproduction.witness_concrete
