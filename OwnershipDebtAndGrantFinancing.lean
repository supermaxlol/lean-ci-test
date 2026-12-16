/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComparativeFinancialArchitecture

/-!
# OwnershipDebtAndGrantFinancing (Stage 1572)

TEER roadmap 1517--1616, Stage 1572: `OwnershipDebtAndGrantFinancing`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed matched comparison and draft 1485 ownership-under-shock are bridge/prose legs; no financing regime is re-derived.

**Results.**

* `FinancingPackage`
* `fundingGap`
* `fundingGap_nonneg`
* `required_le_of_gap_nonneg`
* `fundingGap_eq_zero`
* `package_underfunded_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** ownership, debt and grant finance raised against a funding requirement.
**Derived:** the funding gap of the combined package, the NEGATIVE, and the witness arithmetic.

**Built on.** `ComparativeFinancialArchitecture`: `joint_matched_comparison` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No dominance claim for any financing channel; matched comparison is the cited leg's content. Witness numbers are stated numbers,
not measurements.
-/

namespace OwnershipDebtAndGrantFinancing

noncomputable section

structure FinancingPackage where
  ownershipFinance : ℝ
  debtFinance : ℝ
  grantFinance : ℝ
  requiredFunding : ℝ

def fundingGap (s : FinancingPackage) : ℝ :=
  (s.ownershipFinance + s.debtFinance + s.grantFinance) - s.requiredFunding

theorem fundingGap_nonneg (s : FinancingPackage) :
    s.requiredFunding ≤ s.ownershipFinance + s.debtFinance + s.grantFinance → 0 ≤ fundingGap s :=
  by intro h; unfold fundingGap; linarith

theorem required_le_of_gap_nonneg (s : FinancingPackage) :
    0 ≤ fundingGap s → s.requiredFunding ≤ s.ownershipFinance + s.debtFinance + s.grantFinance :=
  by intro h; unfold fundingGap at h; linarith

theorem fundingGap_eq_zero (s : FinancingPackage) :
    s.ownershipFinance + s.debtFinance + s.grantFinance = s.requiredFunding → fundingGap s = 0 :=
  by intro h; unfold fundingGap; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem package_underfunded_NEGATIVE :
    fundingGap ⟨2, 2, 1, 9⟩ = -4 ∧ ¬ 0 ≤ fundingGap ⟨2, 2, 1, 9⟩ :=
  by unfold fundingGap; norm_num

/-- Cited landed leg, whole: `ComparativeFinancialArchitecture.joint_matched_comparison`, imported not
re-derived. -/
abbrev cited_leg := @ComparativeFinancialArchitecture.joint_matched_comparison

theorem headline (s : FinancingPackage) :
    s.requiredFunding ≤ s.ownershipFinance + s.debtFinance + s.grantFinance → 0 ≤ fundingGap s ∧ s.requiredFunding ≤ s.ownershipFinance + s.debtFinance + s.grantFinance := by
  intro h; exact ⟨fundingGap_nonneg s h, required_le_of_gap_nonneg s (fundingGap_nonneg s h)⟩

theorem witness_concrete : fundingGap ⟨4, 3, 2, 8⟩ = 1 ∧ 0 ≤ fundingGap ⟨4, 3, 2, 8⟩ :=
  by unfold fundingGap; norm_num

#print axioms OwnershipDebtAndGrantFinancing.FinancingPackage
#print axioms OwnershipDebtAndGrantFinancing.fundingGap
#print axioms OwnershipDebtAndGrantFinancing.fundingGap_nonneg
#print axioms OwnershipDebtAndGrantFinancing.required_le_of_gap_nonneg
#print axioms OwnershipDebtAndGrantFinancing.fundingGap_eq_zero
#print axioms OwnershipDebtAndGrantFinancing.package_underfunded_NEGATIVE
#print axioms OwnershipDebtAndGrantFinancing.cited_leg
#print axioms OwnershipDebtAndGrantFinancing.headline
#print axioms OwnershipDebtAndGrantFinancing.witness_concrete

end

end OwnershipDebtAndGrantFinancing
