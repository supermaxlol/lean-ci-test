/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import MarkovGovernance

/-!
# InstitutionalStateTransition (Stage 1577)

TEER roadmap 1517--1616, Stage 1577: `InstitutionalStateTransition`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `MarkovGovernance.stationary_value_exists_unique` (imported from `MarkovGovernance`): it applies that theorem to
the same objects and derives the existence and uniqueness conjuncts. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `InstitutionalMargins`, `weakestInstitutionalMargin`, `weakest_le_rule`, `weakest_le_legitimacy`, `weakest_pos_of_all_pos`, `zero_legitimacy_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `MarkovGovernance.stationary_value_exists_unique` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `MarkovGovernance`: `MarkovGovernance.stationary_value_exists_unique`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `MarkovGovernance.stationary_value_exists_unique`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace InstitutionalStateTransition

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

/-- Headline bridge/interface corollary: applies `MarkovGovernance.stationary_value_exists_unique` to the
same objects and derives the statement instantiated whole (type inferred from the audit theorem, avoiding a lambda in the copied statement). -/
theorem headline {G : Type*} {I : Type*} [inst : Fintype G] [inst2 : Fintype I] (prop : G → G) (pay : G → I → ℝ) {β : ℝ} {p : G → ℝ} (h1 : 0 ≤ β) (h2 : β < 1) (h3 : (∀ (c : G), p c ∈ Set.Icc 0 1)) :
    ∃ V, V = MarkovGovernance.valueOp prop pay β p V ∧ ∀ (W : G → I → ℝ), W = MarkovGovernance.valueOp prop pay β p W → W = V := by
  obtain ⟨V, hV, huniq, _htend⟩ := @MarkovGovernance.stationary_value_exists_unique G I inst inst2 prop pay β h1 h2 p h3
  exact ⟨V, hV, huniq⟩
theorem witness_concrete : weakestInstitutionalMargin ⟨3, 2, 4⟩ = 2 ∧ 0 < weakestInstitutionalMargin ⟨3, 2, 4⟩ :=
  by unfold weakestInstitutionalMargin; norm_num

end InstitutionalStateTransition

#print axioms InstitutionalStateTransition.InstitutionalMargins
#print axioms InstitutionalStateTransition.weakestInstitutionalMargin
#print axioms InstitutionalStateTransition.weakest_le_rule
#print axioms InstitutionalStateTransition.weakest_le_legitimacy
#print axioms InstitutionalStateTransition.weakest_pos_of_all_pos
#print axioms InstitutionalStateTransition.zero_legitimacy_NEGATIVE
#print axioms InstitutionalStateTransition.headline
#print axioms InstitutionalStateTransition.witness_concrete
