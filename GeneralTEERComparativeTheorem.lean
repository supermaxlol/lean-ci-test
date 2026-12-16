/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RegimeComparisonFrame

/-!
# GeneralTEERComparativeTheorem (Stage 1606)

TEER roadmap 1517--1616, Stage 1606: `GeneralTEERComparativeTheorem`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `general_teer_comparative_theorem` is wired directly to the audit-named existing
theorem `RegimeComparisonFrame.restriction_recovers_r0` (imported from `RegimeComparisonFrame`): it applies that theorem to
the same objects and derives the first-and-last conjuncts of the 5-fold conjunction. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `comparativeMargin`, `comparativeMargin_nonneg_iff`, `comparativeMargin_mono_available`, `comparativeMargin_below_required_NEGATIVE`, `general_teer_comparative_theorem`, `witness_concrete`.

**Supplied:** the hypotheses of `RegimeComparisonFrame.restriction_recovers_r0` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `RegimeComparisonFrame`: `RegimeComparisonFrame.restriction_recovers_r0`, applied in `general_teer_comparative_theorem`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `RegimeComparisonFrame.restriction_recovers_r0`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace GeneralTEERComparativeTheorem

/-- Stage margin: comparative capacity available over capacity required. -/
def comparativeMargin (available required : ℝ) : ℝ := available - required

theorem comparativeMargin_nonneg_iff (available required : ℝ) :
    0 ≤ comparativeMargin available required ↔ required ≤ available := by
  unfold comparativeMargin
  constructor <;> intro h <;> linarith

theorem comparativeMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    comparativeMargin a₁ required ≤ comparativeMargin a₂ required := by
  unfold comparativeMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem comparativeMargin_below_required_NEGATIVE :
    comparativeMargin 3 10 = -7 ∧ comparativeMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ comparativeMargin 3 10 := by
  unfold comparativeMargin
  norm_num

/-- Headline bridge/interface corollary: applies `RegimeComparisonFrame.restriction_recovers_r0` to the
same objects and derives the first-and-last conjuncts of the 5-fold conjunction. -/
theorem general_teer_comparative_theorem {I : Type*} {κ : Type*} {J : Type*} {P : Type*} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype κ] [inst_3 : Fintype J] [inst_4 : Nonempty J] (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams I κ J) (menu : GovernanceFeedbackAndAmendment.GovernanceMenu I) (b : InvariantDomainAndTruncation.DomainBounds) (T : ℕ) (terms : DebtRegimeEquilibrium.DebtTerms) (eq : DebtRegimeEquilibrium.DebtEquilibrium (P := P) par menu b T terms) (h1 : terms.allowed = false) :
    (∀ t ≤ T, eq.debt t = 0) ∧ ∀ t < T, ∀ (Kc : ℝ), OwnershipShareMap.gammaIOf par.ph (DebtRegimeEquilibrium.fundsWithDebt terms (EndogenousDateConsistency.savingsAt par (eq.base.state t) (eq.base.sel t)) (eq.base.sel t).retained (eq.debt t) (eq.netBorrowing t)) (eq.base.sel t).alloc Kc = OwnershipShareMap.gammaIOf par.ph (FundingPortfolioAndGoodsClosure.fundsOf (EndogenousDateConsistency.savingsAt par (eq.base.state t) (eq.base.sel t)) (eq.base.sel t).retained) (eq.base.sel t).alloc Kc :=
  by
  have h := (@RegimeComparisonFrame.restriction_recovers_r0 I κ J P inst inst_1 inst_2 inst_3 inst_4 par menu b T terms eq h1)
  exact ⟨h.1, h.2.2.2.2⟩

theorem witness_concrete :
    comparativeMargin 12 5 = 7 ∧ 0 ≤ comparativeMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold comparativeMargin
  norm_num

end GeneralTEERComparativeTheorem

#print axioms GeneralTEERComparativeTheorem.comparativeMargin
#print axioms GeneralTEERComparativeTheorem.comparativeMargin_nonneg_iff
#print axioms GeneralTEERComparativeTheorem.comparativeMargin_mono_available
#print axioms GeneralTEERComparativeTheorem.comparativeMargin_below_required_NEGATIVE
#print axioms GeneralTEERComparativeTheorem.general_teer_comparative_theorem
#print axioms GeneralTEERComparativeTheorem.witness_concrete
