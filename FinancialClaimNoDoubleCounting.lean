/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeAssetRegister

/-!
# FinancialClaimNoDoubleCounting (Stage 1574)

TEER roadmap 1517--1616, Stage 1574: `FinancialClaimNoDoubleCounting`. Separate draft, not
integrated into the formal library. Overlap-audit class:
DUPLICATE-bridge. It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `headline` is wired directly to the audit-named existing
theorem `ComputeAssetRegister.no_double_count` (imported from `ComputeAssetRegister`): it applies that theorem to
the same objects and derives the quantified statement, instantiated whole. There is no token cited leg
and no conjunction with an unrelated scalar margin.

**Scalar layer.** Duplicate scalar content reduced to the bridge/interface headline above plus the NEGATIVE and the concrete witness below; the remaining definition is kept only to state those two.
The NEGATIVE is the boundary/failure case at explicit numbers and
`witness_concrete` is the non-vacuity witness at stated numbers.

**Results.** `ClaimStack`, `residualCashFlow`, `double_counted_claims_NEGATIVE`, `headline`, `witness_concrete`.

**Supplied:** the hypotheses of `ComputeAssetRegister.no_double_count` and the stated numbers in
the NEGATIVE/witness. **Derived:** the headline corollary above.

**Built on.** `ComputeAssetRegister`: `ComputeAssetRegister.no_double_count`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the scalar interface quantities
from the canonical economy, the full roadmap dynamics, and empirical
measurement. This stage is a duplicate of the landed result and should be folded into it as a corollary/interface note rather than integrated as an independent stage.

**Not claimed.** No new proof of `ComputeAssetRegister.no_double_count`, no measured-economy claim,
and no claim that the stated witness numbers are measurements.
-/

namespace FinancialClaimNoDoubleCounting

structure ClaimStack where
  underlyingCashFlow : ℝ
  seniorClaim : ℝ
  juniorClaim : ℝ

def residualCashFlow (s : ClaimStack) : ℝ :=
  s.underlyingCashFlow - s.seniorClaim - s.juniorClaim

/-- NEGATIVE: the boundary/failure case stated in the header, at
explicit numbers. -/
theorem double_counted_claims_NEGATIVE :
    residualCashFlow ⟨10, 7, 6⟩ = -3 ∧ ¬ 0 ≤ residualCashFlow ⟨10, 7, 6⟩ :=
  by unfold residualCashFlow; norm_num

/-- Headline bridge/interface corollary: applies `ComputeAssetRegister.no_double_count` to the
same objects and derives the quantified statement, instantiated whole. -/
theorem headline {J : Type*} [inst : Fintype J] {r : ComputeAssetRegister.Register J} {Kc I δc : ℕ → ℝ} (h1 : r.Valid) :
    ∀ (q : ℝ) (t : ℕ), r.Kreg t = Kc t → ∑ j, r.additions j t = I t → 0 < ∑ j, r.retired j t + ∑ j, r.resold j t → ∑ j, r.wear j t = δc t * Kc t → r.Kreg (t + 1) ≠ (1 - δc t) * Kc t + I t ∧ (1 - δc t) * Kc t + I t - r.Kreg (t + 1) = ∑ j, r.retired j t + ∑ j, r.resold j t ∧ q * ∑ j, r.installed j t - q * r.Kreg t = q * ∑ j, r.degraded j t ∧ q * r.Kreg t - q * ∑ j, r.dispatched j t = q * ∑ j, r.idle j t :=
  (@ComputeAssetRegister.no_double_count J inst r Kc I δc h1)

theorem witness_concrete : residualCashFlow ⟨10, 4, 3⟩ = 3 ∧ 0 ≤ residualCashFlow ⟨10, 4, 3⟩ :=
  by unfold residualCashFlow; norm_num

end FinancialClaimNoDoubleCounting

#print axioms FinancialClaimNoDoubleCounting.ClaimStack
#print axioms FinancialClaimNoDoubleCounting.residualCashFlow
#print axioms FinancialClaimNoDoubleCounting.double_counted_claims_NEGATIVE
#print axioms FinancialClaimNoDoubleCounting.headline
#print axioms FinancialClaimNoDoubleCounting.witness_concrete
