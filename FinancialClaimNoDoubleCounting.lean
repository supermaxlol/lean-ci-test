/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FinancingClaims

/-!
# FinancialClaimNoDoubleCounting (Stage 1574)

TEER roadmap 1517--1616, Stage 1574: `FinancialClaimNoDoubleCounting`. Separate draft, not
integrated into the formal library. It composes the existing base
named under Built on; it does not redefine the state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma. Where
this layer overlaps a landed result, that result is cited as a bridge
leg (`cited_leg`), not re-derived. Landed waterfall accounting is cited; priority rules themselves are not redefined.

**Results.**

* `ClaimStack`
* `residualCashFlow`
* `residualCashFlow_nonneg`
* `claims_le_of_residual_nonneg`
* `residualCashFlow_le_underlying`
* `double_counted_claims_NEGATIVE`
* `cited_leg`
* `headline`
* `witness_concrete`

The NEGATIVE and the concrete witness are among the results above;
`headline` joins the principal criterion with its companion and uses
`cited_leg`.

**Supplied:** underlying cash flow and the senior and junior claims against it.
**Derived:** the residual cash flow after both claims, the NEGATIVE, and the witness arithmetic.

**Built on.** `FinancingClaims`: `waterfall_sum` (grep-verified in the formal base),
cited whole as `cited_leg`. Neighbouring TEER stages 1567--1591 and
drafts 1417--1516 are prose-cited only where named above and are not
imported here.

**Status: PARTIAL.** The stated-numbers scalar layer above is
complete as stated. Not yet joined: the full dynamics over the
imported state, derivation of the supplied quantities from the
canonical economy, and empirical measurement.

**Not claimed.** No claim about legal priority or encumbrance beyond the cited waterfall leg. Witness numbers are stated numbers,
not measurements.
-/

namespace FinancialClaimNoDoubleCounting

noncomputable section

structure ClaimStack where
  underlyingCashFlow : ℝ
  seniorClaim : ℝ
  juniorClaim : ℝ

def residualCashFlow (s : ClaimStack) : ℝ :=
  s.underlyingCashFlow - s.seniorClaim - s.juniorClaim

theorem residualCashFlow_nonneg (s : ClaimStack) :
    s.seniorClaim + s.juniorClaim ≤ s.underlyingCashFlow → 0 ≤ residualCashFlow s :=
  by intro h; unfold residualCashFlow; linarith

theorem claims_le_of_residual_nonneg (s : ClaimStack) :
    0 ≤ residualCashFlow s → s.seniorClaim + s.juniorClaim ≤ s.underlyingCashFlow :=
  by intro h; unfold residualCashFlow at h; linarith

theorem residualCashFlow_le_underlying (s : ClaimStack) :
    0 ≤ s.seniorClaim → 0 ≤ s.juniorClaim → residualCashFlow s ≤ s.underlyingCashFlow :=
  by intro h1 h2; unfold residualCashFlow; linarith

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem double_counted_claims_NEGATIVE :
    residualCashFlow ⟨10, 7, 6⟩ = -3 ∧ ¬ 0 ≤ residualCashFlow ⟨10, 7, 6⟩ :=
  by unfold residualCashFlow; norm_num

/-- Cited landed leg, whole: `FinancingClaims.waterfall_sum`, imported not
re-derived. -/
abbrev cited_leg := @FinancingClaims.waterfall_sum

theorem headline (s : ClaimStack) :
    s.seniorClaim + s.juniorClaim ≤ s.underlyingCashFlow → 0 ≤ residualCashFlow s ∧ s.seniorClaim + s.juniorClaim ≤ s.underlyingCashFlow := by
  intro h; exact ⟨residualCashFlow_nonneg s h, claims_le_of_residual_nonneg s (residualCashFlow_nonneg s h)⟩

theorem witness_concrete : residualCashFlow ⟨10, 4, 3⟩ = 3 ∧ 0 ≤ residualCashFlow ⟨10, 4, 3⟩ :=
  by unfold residualCashFlow; norm_num

#print axioms FinancialClaimNoDoubleCounting.ClaimStack
#print axioms FinancialClaimNoDoubleCounting.residualCashFlow
#print axioms FinancialClaimNoDoubleCounting.residualCashFlow_nonneg
#print axioms FinancialClaimNoDoubleCounting.claims_le_of_residual_nonneg
#print axioms FinancialClaimNoDoubleCounting.residualCashFlow_le_underlying
#print axioms FinancialClaimNoDoubleCounting.double_counted_claims_NEGATIVE
#print axioms FinancialClaimNoDoubleCounting.cited_leg
#print axioms FinancialClaimNoDoubleCounting.headline
#print axioms FinancialClaimNoDoubleCounting.witness_concrete

end

end FinancialClaimNoDoubleCounting
