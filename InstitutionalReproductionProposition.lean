/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ConstitutionalIntegrityAndSafeguards

/-!
# InstitutionalReproductionProposition (Stage 1586)

TEER roadmap 1517--1616, Stage 1586: `InstitutionalReproductionProposition`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed constitutional-integrity headline is cited; gate D content beyond this scalar layer remains open.

**Results.**

* `ReproductionMargins`
* `weakestReproductionMargin`
* `weakest_le_capacity`
* `weakest_le_budget`
* `weakest_pos_of_all_pos`
* `zero_budget_margin_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** capacity, budget and legitimacy margins for institutional reproduction.
**Derived:** the weakest reproduction margin, the NEGATIVE, and the witness arithmetic.

**Built on.** `ConstitutionalIntegrityAndSafeguards`: `constitutional_integrity_headline` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that gate D is passed, or that governance reproduces itself at supplied margins. Witness numbers are stated numbers,
not measurements.
-/

namespace InstitutionalReproductionProposition

noncomputable section

structure ReproductionMargins where
  capacityMargin : ℝ
  budgetMargin : ℝ
  legitimacyMargin : ℝ

def weakestReproductionMargin (s : ReproductionMargins) : ℝ :=
  min (min s.capacityMargin s.budgetMargin) s.legitimacyMargin

theorem weakest_le_capacity (s : ReproductionMargins) :
    weakestReproductionMargin s ≤ s.capacityMargin :=
  le_trans (min_le_left _ _) (min_le_left _ _)

theorem weakest_le_budget (s : ReproductionMargins) :
    weakestReproductionMargin s ≤ s.budgetMargin :=
  le_trans (min_le_left _ _) (min_le_right _ _)

theorem weakest_pos_of_all_pos (s : ReproductionMargins) :
    0 < s.capacityMargin → 0 < s.budgetMargin → 0 < s.legitimacyMargin → 0 < weakestReproductionMargin s :=
  by intro h1 h2 h3; unfold weakestReproductionMargin; exact lt_min (lt_min h1 h2) h3

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem zero_budget_margin_NEGATIVE :
    weakestReproductionMargin ⟨3, 0, 3⟩ = 0 ∧ ¬ 0 < weakestReproductionMargin ⟨3, 0, 3⟩ :=
  by unfold weakestReproductionMargin; norm_num

/-- Cited landed leg, whole: `ConstitutionalIntegrityAndSafeguards.constitutional_integrity_headline`, imported not
re-derived. -/
abbrev cited_leg := @ConstitutionalIntegrityAndSafeguards.constitutional_integrity_headline

theorem headline (s : ReproductionMargins) :
    0 < s.capacityMargin → 0 < s.budgetMargin → 0 < s.legitimacyMargin → 0 < weakestReproductionMargin s ∧ weakestReproductionMargin s ≤ s.capacityMargin := by
  intro h1 h2 h3; exact ⟨weakest_pos_of_all_pos s h1 h2 h3, weakest_le_capacity s⟩

theorem witness_concrete : weakestReproductionMargin ⟨4, 3, 5⟩ = 3 ∧ 0 < weakestReproductionMargin ⟨4, 3, 5⟩ :=
  by unfold weakestReproductionMargin; norm_num

#print axioms InstitutionalReproductionProposition.ReproductionMargins
#print axioms InstitutionalReproductionProposition.weakestReproductionMargin
#print axioms InstitutionalReproductionProposition.weakest_le_capacity
#print axioms InstitutionalReproductionProposition.weakest_le_budget
#print axioms InstitutionalReproductionProposition.weakest_pos_of_all_pos
#print axioms InstitutionalReproductionProposition.zero_budget_margin_NEGATIVE
#print axioms InstitutionalReproductionProposition.cited_leg
#print axioms InstitutionalReproductionProposition.headline
#print axioms InstitutionalReproductionProposition.witness_concrete

end

end InstitutionalReproductionProposition
