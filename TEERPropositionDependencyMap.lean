/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GlobalAssumptionAndDependencyAudit

/-!
# TEER proposition dependency map (Stage 1607)

Roadmap TEER 1517--1616, Stage 1607: `TEERPropositionDependencyMap`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `teer_proposition_dependency_map` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** the dependency relation, three proposition nodes, reachability through the middle node, and the capacity quantities.
**Derived:** transitive reachability in the dependency map, the capacity threshold, and the NEGATIVE.

**Built on.** `GlobalAssumptionAndDependencyAudit`, cited whole through the exact qualified name
`GlobalAssumptionAndDependencyAudit.reach_trans` in `cited_leg`, which the headline theorem applies.
Draft 1489 (identification) is prose-cited only; no dependency object is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim that P1--P8, their assumptions, counterexamples or evidence requirements are fully mapped; only the cited reachability transport is composed. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace TEERPropositionDependencyMap

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @GlobalAssumptionAndDependencyAudit.reach_trans

/-- Stage margin: dependency capacity available over capacity required. -/
def dependencyMargin (available required : ℝ) : ℝ := available - required

theorem dependencyMargin_nonneg_iff (available required : ℝ) :
    0 ≤ dependencyMargin available required ↔ required ≤ available := by
  unfold dependencyMargin
  constructor <;> intro h <;> linarith

theorem dependencyMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    dependencyMargin a₁ required ≤ dependencyMargin a₂ required := by
  unfold dependencyMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem dependencyMargin_below_required_NEGATIVE :
    dependencyMargin 3 10 = -7 ∧ dependencyMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ dependencyMargin 3 10 := by
  unfold dependencyMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem teer_proposition_dependency_map (dep : Nat → Nat → Prop) (a b c : Nat)
    {available required : ℝ}
    (h1 : GlobalAssumptionAndDependencyAudit.Reach dep a b)
    (h2 : GlobalAssumptionAndDependencyAudit.Reach dep b c)
    (hm : required ≤ available) :
    GlobalAssumptionAndDependencyAudit.Reach dep a c ∧
      0 ≤ dependencyMargin available required :=
  ⟨cited_leg dep a b c h1 h2, (dependencyMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    dependencyMargin 12 5 = 7 ∧ 0 ≤ dependencyMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold dependencyMargin
  norm_num

end TEERPropositionDependencyMap

#print axioms TEERPropositionDependencyMap.cited_leg
#print axioms TEERPropositionDependencyMap.dependencyMargin_nonneg_iff
#print axioms TEERPropositionDependencyMap.dependencyMargin_mono_available
#print axioms TEERPropositionDependencyMap.dependencyMargin_below_required_NEGATIVE
#print axioms TEERPropositionDependencyMap.teer_proposition_dependency_map
#print axioms TEERPropositionDependencyMap.witness_concrete
