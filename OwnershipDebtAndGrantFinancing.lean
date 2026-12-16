/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import OwnershipDebtCapstone

/-!
# OwnershipDebtAndGrantFinancing (Stage 1572)

TEER roadmap 1517--1616, Stage 1572: `OwnershipDebtAndGrantFinancing`. Separate draft, not
integrated into the formal library. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `OwnershipDebtCapstone.channels_exact` (imported from `OwnershipDebtCapstone`): it applies that theorem to
the same objects and derives the first conjunct. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Kept as the stage interface quantity with its criterion theorems; it is a stated-number layer, not derived from the imported objects, and the headline does not depend on it.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `FinancingPackage`, `fundingGap`, `fundingGap_nonneg`, `required_le_of_gap_nonneg`, `fundingGap_eq_zero`, `package_underfunded_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `OwnershipDebtCapstone.channels_exact` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `OwnershipDebtCapstone`: `OwnershipDebtCapstone.channels_exact`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. 

**Not claimed.** No new proof of `OwnershipDebtCapstone.channels_exact`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace OwnershipDebtAndGrantFinancing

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

/-- Headline bridge/interface corollary: applies `OwnershipDebtCapstone.channels_exact` to the
same objects and derives the first conjunct (type inferred from the audit theorem). -/
theorem headline (terms : DebtRegimeEquilibrium.DebtTerms) {ι : Type} [Fintype ι] (op : CollateralConstraint.OperatorFunds ι) (i : ι) (h1 : op.landValue i = 0) (h2 : op.ownFunds i = 0) (h3 : 0 ≤ op.sought i) :
    CollateralConstraint.investmentR1 terms op i = 0 :=
  (OwnershipDebtCapstone.channels_exact.{0, 0, 0}).1 terms op i h1 h2 h3
theorem witness_concrete : fundingGap ⟨4, 3, 2, 8⟩ = 1 ∧ 0 ≤ fundingGap ⟨4, 3, 2, 8⟩ :=
  by unfold fundingGap; norm_num

end OwnershipDebtAndGrantFinancing

#print axioms OwnershipDebtAndGrantFinancing.FinancingPackage
#print axioms OwnershipDebtAndGrantFinancing.fundingGap
#print axioms OwnershipDebtAndGrantFinancing.fundingGap_nonneg
#print axioms OwnershipDebtAndGrantFinancing.required_le_of_gap_nonneg
#print axioms OwnershipDebtAndGrantFinancing.fundingGap_eq_zero
#print axioms OwnershipDebtAndGrantFinancing.package_underfunded_NEGATIVE
#print axioms OwnershipDebtAndGrantFinancing.headline
#print axioms OwnershipDebtAndGrantFinancing.witness_concrete
