/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import GovernanceProductionFeedback

/-!
# InstitutionalStateTransition (Stage 1577)

TEER roadmap 1517--1616, Stage 1577: `InstitutionalStateTransition`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed governance-feedback step is cited; the institutional state itself is not redefined, and draft 1457 is prose-cited only.

**Results.**

* `InstitutionalMargins`
* `weakestInstitutionalMargin`
* `weakest_le_rule`
* `weakest_le_legitimacy`
* `weakest_pos_of_all_pos`
* `zero_legitimacy_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** rule quality, enforcement capacity and legitimacy margins at a transition.
**Derived:** the weakest institutional margin after the transition, the NEGATIVE, and the witness arithmetic.

**Built on.** `GovernanceProductionFeedback`: `step_constitution_version` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that positive margins make the transition the landed governed equilibrium. Witness numbers are stated numbers,
not measurements.
-/

namespace InstitutionalStateTransition

noncomputable section

structure InstitutionalMargins where
  ruleMargin : ℝ
  enforcementMargin : ℝ
  legitimacyMargin : ℝ

def weakestInstitutionalMargin (s : InstitutionalMargins) : ℝ :=
  min (min s.ruleMargin s.enforcementMargin) s.legitimacyMargin

theorem weakest_le_rule (s : InstitutionalMargins) :
    weakestInstitutionalMargin s ≤ s.ruleMargin :=
  le_trans (min_le_left _ _) (min_le_left _ _)

theorem weakest_le_legitimacy (s : InstitutionalMargins) :
    weakestInstitutionalMargin s ≤ s.legitimacyMargin :=
  min_le_right _ _

theorem weakest_pos_of_all_pos (s : InstitutionalMargins) :
    0 < s.ruleMargin → 0 < s.enforcementMargin → 0 < s.legitimacyMargin → 0 < weakestInstitutionalMargin s :=
  by intro h1 h2 h3; unfold weakestInstitutionalMargin; exact lt_min (lt_min h1 h2) h3

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem zero_legitimacy_NEGATIVE :
    weakestInstitutionalMargin ⟨2, 2, 0⟩ = 0 ∧ ¬ 0 < weakestInstitutionalMargin ⟨2, 2, 0⟩ :=
  by unfold weakestInstitutionalMargin; norm_num

/-- Cited landed leg, whole: `GovernanceProductionFeedback.step_constitution_version`, imported not
re-derived. -/
abbrev cited_leg := @GovernanceProductionFeedback.step_constitution_version

theorem headline (s : InstitutionalMargins) :
    0 < s.ruleMargin → 0 < s.enforcementMargin → 0 < s.legitimacyMargin → 0 < weakestInstitutionalMargin s ∧ weakestInstitutionalMargin s ≤ s.ruleMargin := by
  intro h1 h2 h3; exact ⟨weakest_pos_of_all_pos s h1 h2 h3, weakest_le_rule s⟩

theorem witness_concrete : weakestInstitutionalMargin ⟨3, 2, 4⟩ = 2 ∧ 0 < weakestInstitutionalMargin ⟨3, 2, 4⟩ :=
  by unfold weakestInstitutionalMargin; norm_num

#print axioms InstitutionalStateTransition.InstitutionalMargins
#print axioms InstitutionalStateTransition.weakestInstitutionalMargin
#print axioms InstitutionalStateTransition.weakest_le_rule
#print axioms InstitutionalStateTransition.weakest_le_legitimacy
#print axioms InstitutionalStateTransition.weakest_pos_of_all_pos
#print axioms InstitutionalStateTransition.zero_legitimacy_NEGATIVE
#print axioms InstitutionalStateTransition.cited_leg
#print axioms InstitutionalStateTransition.headline
#print axioms InstitutionalStateTransition.witness_concrete

end

end InstitutionalStateTransition
