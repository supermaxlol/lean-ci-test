/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComparativeFinancialArchitecture

/-!
# ComparativeOwnershipAndFinancialRegimes (Stage 1605)

TEER roadmap 1517--1616, Stage 1605: `ComparativeOwnershipAndFinancialRegimes`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `comparative_ownership_and_financial_regimes` is wired directly to the audit-named existing
theorem `ComparativeFinancialArchitecture.broad_ownership_comparison` (imported from `ComparativeFinancialArchitecture`): it applies that theorem to
the same objects and derives the first-and-last conjuncts of the 6-fold conjunction. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `regimeMargin`, `regimeMargin_nonneg_iff`, `regimeMargin_mono_available`, `regimeMargin_below_required_NEGATIVE`, `comparative_ownership_and_financial_regimes`, `witness_concrete`.

**Supplied:** the hypotheses of `ComparativeFinancialArchitecture.broad_ownership_comparison` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `ComparativeFinancialArchitecture`: `ComparativeFinancialArchitecture.broad_ownership_comparison`, applied in `comparative_ownership_and_financial_regimes`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `ComparativeFinancialArchitecture.broad_ownership_comparison`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace ComparativeOwnershipAndFinancialRegimes

/-- Stage margin: regime capacity available over capacity required. -/
def regimeMargin (available required : ℝ) : ℝ := available - required

theorem regimeMargin_nonneg_iff (available required : ℝ) :
    0 ≤ regimeMargin available required ↔ required ≤ available := by
  unfold regimeMargin
  constructor <;> intro h <;> linarith

theorem regimeMargin_mono_available {a₁ a₂ required : ℝ}
    (h : a₁ ≤ a₂) :
    regimeMargin a₁ required ≤ regimeMargin a₂ required := by
  unfold regimeMargin
  linarith

/-- NEGATIVE: below the required quantity the stage margin is
negative, so the headline threshold does not hold without its
hypothesis. -/
theorem regimeMargin_below_required_NEGATIVE :
    regimeMargin 3 10 = -7 ∧ regimeMargin 3 10 < 0 ∧
      ¬ (0 : ℝ) ≤ regimeMargin 3 10 := by
  unfold regimeMargin
  norm_num

/-- Headline bridge/interface corollary: applies `ComparativeFinancialArchitecture.broad_ownership_comparison` to the
same objects and derives the first-and-last conjuncts of the 6-fold conjunction. -/
theorem comparative_ownership_and_financial_regimes (s : ComparativeFinancialArchitecture.ArchitectureSystem) :
    ComparativeFinancialArchitecture.broadShareGap s = s.ownershipBroadShare - s.debtBroadShare ∧ s.ownershipBroadShare = s.debtBroadShare + ComparativeFinancialArchitecture.broadShareGap s :=
  by
  have h := (@ComparativeFinancialArchitecture.broad_ownership_comparison s)
  exact ⟨h.1, h.2.2.2.2.2⟩

theorem witness_concrete :
    regimeMargin 12 5 = 7 ∧ 0 ≤ regimeMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold regimeMargin
  norm_num

end ComparativeOwnershipAndFinancialRegimes

#print axioms ComparativeOwnershipAndFinancialRegimes.regimeMargin
#print axioms ComparativeOwnershipAndFinancialRegimes.regimeMargin_nonneg_iff
#print axioms ComparativeOwnershipAndFinancialRegimes.regimeMargin_mono_available
#print axioms ComparativeOwnershipAndFinancialRegimes.regimeMargin_below_required_NEGATIVE
#print axioms ComparativeOwnershipAndFinancialRegimes.comparative_ownership_and_financial_regimes
#print axioms ComparativeOwnershipAndFinancialRegimes.witness_concrete
