/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import SolvencyByConstruction

/-!
# FinancialSolvencyAndEnterpriseResolution (Stage 1575)

TEER roadmap 1517--1616, Stage 1575: `FinancialSolvencyAndEnterpriseResolution`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed solvency-by-construction is the bridge leg; resolution law is not formalised here.

**Results.**

* `SolvencySheet`
* `solvencyMargin`
* `solvencyMargin_pos`
* `assets_gt_of_margin_pos`
* `solvencyMargin_le_netWorth`
* `insolvent_before_resolution_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** assets, liabilities and the cost of resolution.
**Derived:** the solvency margin net of resolution cost, the NEGATIVE, and the witness arithmetic.

**Built on.** `SolvencyByConstruction`: `share_solvent` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim that a positive margin prevents contagion or guarantees orderly exit. Witness numbers are stated numbers,
not measurements.
-/

namespace FinancialSolvencyAndEnterpriseResolution

noncomputable section

structure SolvencySheet where
  assets : ℝ
  liabilities : ℝ
  resolutionCost : ℝ

def solvencyMargin (s : SolvencySheet) : ℝ :=
  s.assets - s.liabilities - s.resolutionCost

theorem solvencyMargin_pos (s : SolvencySheet) :
    s.liabilities + s.resolutionCost < s.assets → 0 < solvencyMargin s :=
  by intro h; unfold solvencyMargin; linarith

theorem assets_gt_of_margin_pos (s : SolvencySheet) :
    0 < solvencyMargin s → s.liabilities + s.resolutionCost < s.assets :=
  by intro h; unfold solvencyMargin at h; linarith

theorem solvencyMargin_le_netWorth (s : SolvencySheet) :
    0 ≤ s.resolutionCost → solvencyMargin s ≤ s.assets - s.liabilities :=
  by intro h; unfold solvencyMargin; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem insolvent_before_resolution_NEGATIVE :
    solvencyMargin ⟨5, 8, 1⟩ = -4 ∧ ¬ 0 < solvencyMargin ⟨5, 8, 1⟩ :=
  by unfold solvencyMargin; norm_num

/-- Cited landed leg, whole: `SolvencyByConstruction.share_solvent`, imported not
re-derived. -/
abbrev cited_leg := @SolvencyByConstruction.share_solvent

theorem headline (s : SolvencySheet) :
    s.liabilities + s.resolutionCost < s.assets → 0 < solvencyMargin s ∧ s.liabilities + s.resolutionCost < s.assets := by
  intro h; exact ⟨solvencyMargin_pos s h, assets_gt_of_margin_pos s (solvencyMargin_pos s h)⟩

theorem witness_concrete : solvencyMargin ⟨12, 7, 2⟩ = 3 ∧ 0 < solvencyMargin ⟨12, 7, 2⟩ :=
  by unfold solvencyMargin; norm_num

#print axioms FinancialSolvencyAndEnterpriseResolution.SolvencySheet
#print axioms FinancialSolvencyAndEnterpriseResolution.solvencyMargin
#print axioms FinancialSolvencyAndEnterpriseResolution.solvencyMargin_pos
#print axioms FinancialSolvencyAndEnterpriseResolution.assets_gt_of_margin_pos
#print axioms FinancialSolvencyAndEnterpriseResolution.solvencyMargin_le_netWorth
#print axioms FinancialSolvencyAndEnterpriseResolution.insolvent_before_resolution_NEGATIVE
#print axioms FinancialSolvencyAndEnterpriseResolution.cited_leg
#print axioms FinancialSolvencyAndEnterpriseResolution.headline
#print axioms FinancialSolvencyAndEnterpriseResolution.witness_concrete

end

end FinancialSolvencyAndEnterpriseResolution
