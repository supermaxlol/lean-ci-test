/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MarkovGovernance

/-!
# GovernancePreferenceAndPayoffEquilibrium (Stage 1581)

TEER roadmap 1517--1616, Stage 1581: `GovernancePreferenceAndPayoffEquilibrium`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `MarkovGovernance.mixed_stationary_equilibrium_exists` (imported from `MarkovGovernance`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `GovernancePayoffs`, `stabilityMargin`, `stabilityMargin_pos`, `chosen_gt_of_margin_pos`, `stabilityMargin_le_payoff_gap`, `profitable_deviation_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `MarkovGovernance.mixed_stationary_equilibrium_exists` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `MarkovGovernance`: `MarkovGovernance.mixed_stationary_equilibrium_exists`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `MarkovGovernance.mixed_stationary_equilibrium_exists`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace GovernancePreferenceAndPayoffEquilibrium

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

/-- Headline bridge/interface corollary: applies `MarkovGovernance.mixed_stationary_equilibrium_exists` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem headline {G : Type*} {I : Type*} [inst : Fintype G] [inst2 : Fintype I] [inst3 : DecidableEq I] {w : G → I → ℝ} {q : G → ℝ} {prop : G → G} {pay : G → I → ℝ} {β : ℝ} (h1 : (∀ (c : G) (i : I), 0 ≤ w c i)) (h2 : (∀ (c : G), 1 / 2 ≤ q c)) (h3 : 0 ≤ β) (h4 : β < 1) :
    ∀ (B : ℝ), 0 ≤ B → (∀ (c : G) (i : I), |pay c i| ≤ B) → Nonempty (MarkovGovernance.MixedStationaryVotingEquilibrium w q prop pay β) :=
  (@MarkovGovernance.mixed_stationary_equilibrium_exists G I inst inst2 inst3 w q prop pay β h1 h2 h3 h4)

theorem witness_concrete : stabilityMargin ⟨10, 6, 1⟩ = 3 ∧ 0 < stabilityMargin ⟨10, 6, 1⟩ :=
  by unfold stabilityMargin; norm_num

end GovernancePreferenceAndPayoffEquilibrium

#print axioms GovernancePreferenceAndPayoffEquilibrium.GovernancePayoffs
#print axioms GovernancePreferenceAndPayoffEquilibrium.stabilityMargin
#print axioms GovernancePreferenceAndPayoffEquilibrium.stabilityMargin_pos
#print axioms GovernancePreferenceAndPayoffEquilibrium.chosen_gt_of_margin_pos
#print axioms GovernancePreferenceAndPayoffEquilibrium.stabilityMargin_le_payoff_gap
#print axioms GovernancePreferenceAndPayoffEquilibrium.profitable_deviation_NEGATIVE
#print axioms GovernancePreferenceAndPayoffEquilibrium.headline
#print axioms GovernancePreferenceAndPayoffEquilibrium.witness_concrete
