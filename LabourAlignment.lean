/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourIssuance

/-!
# Ownership follows labour income (Stage 934)

Combine Stage 925 (household `i` earns `ℓ_i w`) with Stage 929 (issuance weighted by `ℓ`). In the
single-saver state:

* `floor_is_income_share`: each non-saver's ownership share is the fixed fraction
  `(1 - λ) γ / (1 + γ)` of its share of total wage income.
* `aligned`: for any two non-savers, ownership shares stand in the same ratio as wage incomes.
* `no_labour_no_floor`: a non-saver that supplies no labour holds nothing.

So with labour-weighted issuance, ownership among those who do not save tracks what they earn
from production, not a headcount. The wage itself is unchanged by issuance: wages pay labour,
issuance allocates ownership, and only the weight is shared.

**Not claimed here.** Labour supply chosen by households.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace LabourAlignment
open LabourIssuance

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem floor_is_income_share (γ lam w : ℝ) (ℓ : I → ℝ) (i0 i : I) (hi : i ≠ i0)
    (hsum : ∑ j, ℓ j = 1) (hw : 0 < w) :
    issueL γ lam ℓ (fun k => if k = i0 then 1 else 0) i =
      (1 - lam) * γ / (1 + γ) * (ℓ i * w / ∑ j, ℓ j * w) := by
  have hs : ∑ j, ℓ j * w = w := by rw [← sum_mul, hsum, one_mul]
  rw [(labour_shares γ lam ℓ i0).2 i hi, hs, mul_div_cancel_right₀ _ hw.ne']
  ring

omit [Fintype I] in
theorem aligned (γ lam w : ℝ) (ℓ : I → ℝ) (i0 i j : I) (hi : i ≠ i0) (hj : j ≠ i0) :
    issueL γ lam ℓ (fun k => if k = i0 then 1 else 0) i * (ℓ j * w) =
      issueL γ lam ℓ (fun k => if k = i0 then 1 else 0) j * (ℓ i * w) := by
  rw [(labour_shares γ lam ℓ i0).2 i hi, (labour_shares γ lam ℓ i0).2 j hj]
  ring

omit [Fintype I] in
theorem no_labour_no_floor (γ lam : ℝ) (ℓ : I → ℝ) (i0 i : I) (hi : i ≠ i0) (h0 : ℓ i = 0) :
    issueL γ lam ℓ (fun k => if k = i0 then 1 else 0) i = 0 := by
  rw [(labour_shares γ lam ℓ i0).2 i hi, h0]
  simp

end LabourAlignment

#print axioms LabourAlignment.floor_is_income_share
#print axioms LabourAlignment.aligned
#print axioms LabourAlignment.no_labour_no_floor
