/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import BenchmarkEconomicModels

/-!
# Comparative ownership and financial regimes (Stage 1605)

Roadmap TEER 1517--1616, Stage 1605: `ComparativeOwnershipAndFinancialRegimes`. This is a separate
draft in `drafts-1517-1616/`; it is not integrated into the formal
library, not published, and it does not claim the neighbouring TEER
draft stages, which are cited in prose only where named. It composes
the landed base only and redefines no canonical state, viability
kernel, ESC layer, organ, decision architecture or transition.

**Results.** The headline theorem `comparative_ownership_and_financial_regimes` composes the cited landed
leg whole and derives the stage margin threshold alongside it. The
file also proves the margin equivalence, margin monotonicity in the
available quantity, a NEGATIVE showing the threshold fails below the
required quantity, and a concrete non-vacuity witness at stated
numbers. The cited landed leg is composed, not re-derived; where it
already covers part of this stage, this file is a bridge/interface
only and adds no duplicate definition of that part.

**Supplied:** a nonzero ownership share, a debt payment, two outcome levels that coincide, the matched payoff at that outcome, and the capacity quantities.
**Derived:** that ownership and debt payoffs coincide at both outcomes exactly in the matched case, the capacity threshold, and the NEGATIVE.

**Built on.** `BenchmarkEconomicModels`, cited whole through the exact qualified name
`BenchmarkEconomicModels.ownership_eq_debt_iff` in `cited_leg`, which the headline theorem applies.
Drafts 1451 and 1472 are prose-cited only; no regime object is redefined here.

**Status: PARTIAL.** The stated layer of this stage is complete as
stated. The full roadmap result for this stage, including any
measured, simulated, reviewed or published component, is not done
in this file and is not claimed.

**Not claimed.** No claim that any ownership or financial regime dominates another; matched payoffs at one outcome do not rank regimes. The witness numbers are illustrative
stated numbers, not measurements.
-/

namespace ComparativeOwnershipAndFinancialRegimes

/-- The cited landed leg for this stage, named whole. -/
abbrev cited_leg := @BenchmarkEconomicModels.ownership_eq_debt_iff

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

/-- Headline: the cited landed leg, composed whole, together with
the derived stage margin threshold. -/
theorem comparative_ownership_and_financial_regimes (share d Y1 Y2 available required : ℝ) (hshare : share ≠ 0)
    (hmatched : Y1 = Y2 ∧
      BenchmarkEconomicModels.ownershipPayoff share Y2 = d)
    (hm : required ≤ available) :
    (BenchmarkEconomicModels.ownershipPayoff share Y1 =
        BenchmarkEconomicModels.debtPayoff d Y1 ∧
      BenchmarkEconomicModels.ownershipPayoff share Y2 =
        BenchmarkEconomicModels.debtPayoff d Y2) ∧
      0 ≤ regimeMargin available required :=
  ⟨(cited_leg share d Y1 Y2 hshare).2 hmatched, (regimeMargin_nonneg_iff available required).2 hm⟩

theorem witness_concrete :
    regimeMargin 12 5 = 7 ∧ 0 ≤ regimeMargin 12 5 ∧ (5 : ℝ) ≤ 12 := by
  unfold regimeMargin
  norm_num

end ComparativeOwnershipAndFinancialRegimes

#print axioms ComparativeOwnershipAndFinancialRegimes.cited_leg
#print axioms ComparativeOwnershipAndFinancialRegimes.regimeMargin_nonneg_iff
#print axioms ComparativeOwnershipAndFinancialRegimes.regimeMargin_mono_available
#print axioms ComparativeOwnershipAndFinancialRegimes.regimeMargin_below_required_NEGATIVE
#print axioms ComparativeOwnershipAndFinancialRegimes.comparative_ownership_and_financial_regimes
#print axioms ComparativeOwnershipAndFinancialRegimes.witness_concrete
