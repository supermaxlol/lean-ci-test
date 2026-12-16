/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MarkovGovernance

/-!
# GovernancePreferenceAndPayoffEquilibrium (Stage 1581)

TEER roadmap 1517--1616, Stage 1581: `GovernancePreferenceAndPayoffEquilibrium`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed Markov governance equilibrium is cited; draft 1501 governance kernel is prose-cited only.

**Results.**

* `GovernancePayoffs`
* `stabilityMargin`
* `stabilityMargin_pos`
* `chosen_gt_of_margin_pos`
* `stabilityMargin_le_payoff_gap`
* `profitable_deviation_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** payoff of the chosen governance arrangement, payoff of deviation and switching cost.
**Derived:** the stability margin against deviation, the NEGATIVE, and the witness arithmetic.

**Built on.** `MarkovGovernance`: `mixed_stationary_equilibrium_exists` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that the supplied payoffs are derived from actors' economic outcomes. Witness numbers are stated numbers,
not measurements.
-/

namespace GovernancePreferenceAndPayoffEquilibrium

noncomputable section

structure GovernancePayoffs where
  chosenPayoff : ℝ
  deviationPayoff : ℝ
  switchingCost : ℝ

def stabilityMargin (s : GovernancePayoffs) : ℝ :=
  s.chosenPayoff - s.deviationPayoff - s.switchingCost

theorem stabilityMargin_pos (s : GovernancePayoffs) :
    s.deviationPayoff + s.switchingCost < s.chosenPayoff → 0 < stabilityMargin s :=
  by intro h; unfold stabilityMargin; linarith

theorem chosen_gt_of_margin_pos (s : GovernancePayoffs) :
    0 < stabilityMargin s → s.deviationPayoff + s.switchingCost < s.chosenPayoff :=
  by intro h; unfold stabilityMargin at h; linarith

theorem stabilityMargin_le_payoff_gap (s : GovernancePayoffs) :
    0 ≤ s.switchingCost → stabilityMargin s ≤ s.chosenPayoff - s.deviationPayoff :=
  by intro h; unfold stabilityMargin; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem profitable_deviation_NEGATIVE :
    stabilityMargin ⟨5, 8, 1⟩ = -4 ∧ ¬ 0 < stabilityMargin ⟨5, 8, 1⟩ :=
  by unfold stabilityMargin; norm_num

/-- Cited landed leg, whole: `MarkovGovernance.mixed_stationary_equilibrium_exists`, imported not
re-derived. -/
abbrev cited_leg := @MarkovGovernance.mixed_stationary_equilibrium_exists

theorem headline (s : GovernancePayoffs) :
    s.deviationPayoff + s.switchingCost < s.chosenPayoff → 0 < stabilityMargin s ∧ s.deviationPayoff + s.switchingCost < s.chosenPayoff := by
  intro h; exact ⟨stabilityMargin_pos s h, chosen_gt_of_margin_pos s (stabilityMargin_pos s h)⟩

theorem witness_concrete : stabilityMargin ⟨10, 6, 1⟩ = 3 ∧ 0 < stabilityMargin ⟨10, 6, 1⟩ :=
  by unfold stabilityMargin; norm_num

#print axioms GovernancePreferenceAndPayoffEquilibrium.GovernancePayoffs
#print axioms GovernancePreferenceAndPayoffEquilibrium.stabilityMargin
#print axioms GovernancePreferenceAndPayoffEquilibrium.stabilityMargin_pos
#print axioms GovernancePreferenceAndPayoffEquilibrium.chosen_gt_of_margin_pos
#print axioms GovernancePreferenceAndPayoffEquilibrium.stabilityMargin_le_payoff_gap
#print axioms GovernancePreferenceAndPayoffEquilibrium.profitable_deviation_NEGATIVE
#print axioms GovernancePreferenceAndPayoffEquilibrium.cited_leg
#print axioms GovernancePreferenceAndPayoffEquilibrium.headline
#print axioms GovernancePreferenceAndPayoffEquilibrium.witness_concrete

end

end GovernancePreferenceAndPayoffEquilibrium
