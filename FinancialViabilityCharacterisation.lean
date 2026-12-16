/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FinanceabilityFrontier

/-!
# FinancialViabilityCharacterisation (Stage 1576)

TEER roadmap 1517--1616, Stage 1576: `FinancialViabilityCharacterisation`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed financeability frontier is cited; physical reproduction stages 1527-1536 are prose-cited, not imported.

**Results.**

* `ViabilityMargins`
* `weakestViabilityMargin`
* `weakest_le_financial`
* `weakest_le_physical`
* `weakest_pos_of_both`
* `finance_without_physical_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** available and required finance alongside physical capacity and need.
**Derived:** the weakest of the financial and physical margins, the NEGATIVE, and the witness arithmetic.

**Built on.** `FinanceabilityFrontier`: `exact_frontier` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that financial viability implies physical viability, or conversely. Witness numbers are stated numbers,
not measurements.
-/

namespace FinancialViabilityCharacterisation

noncomputable section

structure ViabilityMargins where
  availableFinance : ℝ
  requiredFinance : ℝ
  physicalCapacity : ℝ
  physicalNeed : ℝ

def weakestViabilityMargin (s : ViabilityMargins) : ℝ :=
  min (s.availableFinance - s.requiredFinance) (s.physicalCapacity - s.physicalNeed)

theorem weakest_le_financial (s : ViabilityMargins) :
    weakestViabilityMargin s ≤ s.availableFinance - s.requiredFinance :=
  min_le_left _ _

theorem weakest_le_physical (s : ViabilityMargins) :
    weakestViabilityMargin s ≤ s.physicalCapacity - s.physicalNeed :=
  min_le_right _ _

theorem weakest_pos_of_both (s : ViabilityMargins) :
    s.requiredFinance < s.availableFinance → s.physicalNeed < s.physicalCapacity → 0 < weakestViabilityMargin s :=
  by intro h1 h2; unfold weakestViabilityMargin; exact lt_min (by linarith) (by linarith)

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem finance_without_physical_NEGATIVE :
    weakestViabilityMargin ⟨10, 4, 3, 5⟩ = -2 ∧ ¬ 0 < weakestViabilityMargin ⟨10, 4, 3, 5⟩ :=
  by unfold weakestViabilityMargin; norm_num

/-- Cited landed leg, whole: `FinanceabilityFrontier.exact_frontier`, imported not
re-derived. -/
abbrev cited_leg := @FinanceabilityFrontier.exact_frontier

theorem headline (s : ViabilityMargins) :
    s.requiredFinance < s.availableFinance → s.physicalNeed < s.physicalCapacity → 0 < weakestViabilityMargin s ∧ weakestViabilityMargin s ≤ s.availableFinance - s.requiredFinance := by
  intro h1 h2; exact ⟨weakest_pos_of_both s h1 h2, weakest_le_financial s⟩

theorem witness_concrete : weakestViabilityMargin ⟨10, 4, 9, 5⟩ = 4 ∧ 0 < weakestViabilityMargin ⟨10, 4, 9, 5⟩ :=
  by unfold weakestViabilityMargin; norm_num

#print axioms FinancialViabilityCharacterisation.ViabilityMargins
#print axioms FinancialViabilityCharacterisation.weakestViabilityMargin
#print axioms FinancialViabilityCharacterisation.weakest_le_financial
#print axioms FinancialViabilityCharacterisation.weakest_le_physical
#print axioms FinancialViabilityCharacterisation.weakest_pos_of_both
#print axioms FinancialViabilityCharacterisation.finance_without_physical_NEGATIVE
#print axioms FinancialViabilityCharacterisation.cited_leg
#print axioms FinancialViabilityCharacterisation.headline
#print axioms FinancialViabilityCharacterisation.witness_concrete

end

end FinancialViabilityCharacterisation
