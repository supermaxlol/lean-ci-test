/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HeterogeneousSharing

/-!
# Heterogeneous ownership agents (Stage 1598)

Roadmap TEER 1517--1616, Stage 1598: `HeterogeneousOwnershipAgents`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `heterogeneous_ownership_agents` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** heterogeneous ownership weights summing to one, state-independent payments, and the capacity quantities.
**Derived:** that the side payments cancel in aggregate, the capacity threshold, and the NEGATIVE.

**Built on.** `HeterogeneousSharing`, cited whole through the exact qualified name
`HeterogeneousSharing.side_payments_cancel` in `cited_leg`, which the headline theorem applies.
Drafts 1447--1450 (ownership regimes) are prose-cited only; no ownership object is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim that heterogeneous preferences, firms or institutions are fully modelled; only the cited aggregate cancellation is composed. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace HeterogeneousOwnershipAgents

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @HeterogeneousSharing.side_payments_cancel

/-- Stage margin: ownership capacity available over capacity required. -/
def heterogeneityMargin (available required : ℝ) : ℝ := available - required

theorem heterogeneityMargin_nonneg_iff (available required : ℝ) :
    0 ≤ heterogeneityMargin available required ↔ required ≤ available := by
  unfold heterogeneityMargin
  constructor <;> intro h <;> linarith

theorem heterogeneityMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    heterogeneityMargin a₁ required ≤ heterogeneityMargin a₂ required := by
  unfold heterogeneityMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem heterogeneityMargin_below_required_NEGATIVE :
    heterogeneityMargin 3 10 = -7 ∧ heterogeneityMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ heterogeneityMargin 3 10 := by
  unfold heterogeneityMargin
  norm_num

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem heterogeneous_ownership_agents {I : Type*} [Fintype I] (w a : I → ℝ) {available required : ℝ}
    (hw1 : ∑ i, w i = 1) (hm : required ≤ available) :
    (∑ i, (w i * (∑ j, a j) - a i) = 0) ∧
      0 ≤ heterogeneityMargin available required :=
  ⟨cited_leg w a hw1, (heterogeneityMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    heterogeneityMargin 12 5 = 7 ∧ 0 ≤ heterogeneityMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold heterogeneityMargin
  norm_num

end HeterogeneousOwnershipAgents

#print axioms HeterogeneousOwnershipAgents.cited_leg
#print axioms HeterogeneousOwnershipAgents.heterogeneityMargin_nonneg_iff
#print axioms HeterogeneousOwnershipAgents.heterogeneityMargin_mono_available
#print axioms HeterogeneousOwnershipAgents.heterogeneityMargin_below_required_NEGATIVE
#print axioms HeterogeneousOwnershipAgents.heterogeneous_ownership_agents
#print axioms HeterogeneousOwnershipAgents.witness_concrete
