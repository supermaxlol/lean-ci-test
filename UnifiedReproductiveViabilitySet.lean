/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MacroeconomicViabilityAndResilience

/-!
# UnifiedReproductiveViabilitySet (Stage 1587)

TEER roadmap 1517--1616, Stage 1587: `UnifiedReproductiveViabilitySet`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed viability invariance is cited; the four viability sets themselves are not redefined, and draft 1499 TEER bridge is prose-cited only.

**Results.**

* `JointMargins`
* `weakestJointMargin`
* `weakest_le_physical`
* `weakest_le_financial`
* `weakest_pos_of_all_pos`
* `physical_without_financial_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** physical, financial, institutional and coordination margins.
**Derived:** the weakest joint margin, with the feasibility gap in miniature, the NEGATIVE, and the witness arithmetic.

**Built on.** `MacroeconomicViabilityAndResilience`: `viability_invariance` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that the intersection is viable merely by definition; successor invariance is stage 1589 and the cited leg. Witness numbers are stated numbers,
not measurements.
-/

namespace UnifiedReproductiveViabilitySet

noncomputable section

structure JointMargins where
  physicalMargin : ℝ
  financialMargin : ℝ
  institutionalMargin : ℝ
  coordinationMargin : ℝ

def weakestJointMargin (s : JointMargins) : ℝ :=
  min (min s.physicalMargin s.financialMargin) (min s.institutionalMargin s.coordinationMargin)

theorem weakest_le_physical (s : JointMargins) :
    weakestJointMargin s ≤ s.physicalMargin :=
  le_trans (min_le_left _ _) (min_le_left _ _)

theorem weakest_le_financial (s : JointMargins) :
    weakestJointMargin s ≤ s.financialMargin :=
  le_trans (min_le_left _ _) (min_le_right _ _)

theorem weakest_pos_of_all_pos (s : JointMargins) :
    0 < s.physicalMargin → 0 < s.financialMargin → 0 < s.institutionalMargin → 0 < s.coordinationMargin → 0 < weakestJointMargin s :=
  by intro h1 h2 h3 h4; unfold weakestJointMargin; exact lt_min (lt_min h1 h2) (lt_min h3 h4)

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem physical_without_financial_NEGATIVE :
    weakestJointMargin ⟨5, -1, 3, 3⟩ = -1 ∧ ¬ 0 < weakestJointMargin ⟨5, -1, 3, 3⟩ :=
  by unfold weakestJointMargin; norm_num

/-- Cited landed leg, whole: `MacroeconomicViabilityAndResilience.viability_invariance`, imported not
re-derived. -/
abbrev cited_leg := @MacroeconomicViabilityAndResilience.viability_invariance

theorem headline (s : JointMargins) :
    0 < s.physicalMargin → 0 < s.financialMargin → 0 < s.institutionalMargin → 0 < s.coordinationMargin → 0 < weakestJointMargin s ∧ weakestJointMargin s ≤ s.physicalMargin := by
  intro h1 h2 h3 h4; exact ⟨weakest_pos_of_all_pos s h1 h2 h3 h4, weakest_le_physical s⟩

theorem witness_concrete : weakestJointMargin ⟨5, 4, 3, 6⟩ = 3 ∧ 0 < weakestJointMargin ⟨5, 4, 3, 6⟩ :=
  by unfold weakestJointMargin; norm_num

#print axioms UnifiedReproductiveViabilitySet.JointMargins
#print axioms UnifiedReproductiveViabilitySet.weakestJointMargin
#print axioms UnifiedReproductiveViabilitySet.weakest_le_physical
#print axioms UnifiedReproductiveViabilitySet.weakest_le_financial
#print axioms UnifiedReproductiveViabilitySet.weakest_pos_of_all_pos
#print axioms UnifiedReproductiveViabilitySet.physical_without_financial_NEGATIVE
#print axioms UnifiedReproductiveViabilitySet.cited_leg
#print axioms UnifiedReproductiveViabilitySet.headline
#print axioms UnifiedReproductiveViabilitySet.witness_concrete

end

end UnifiedReproductiveViabilitySet
