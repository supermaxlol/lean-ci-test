/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourCapitalCRS

/-!
# Where output goes in the economy with chosen labour (Stage 975)

Capital per unit of labour `k > 0`, total labour `L > 0`, worker labour `L_w`. The holder earns
the net return `ρ = (R(k) - 1) k` per unit of labour on capital `kL`, plus the wage on its own
hours `L - L_w`. Workers earn the wage on `L_w`.

* `resources`: holder consumption `ρL + w(L - L_w)`, worker consumption `w L_w` and replacement
  of worn capital `δ k L` add up exactly to output `A (kL)^α L^(1-α)`.
* `holder_cons_pos`: if the holder's hours are non-negative and `ρ > 0`, its consumption is
  positive.

So the joint stationary state of Stage 966 uses all output and no more: nothing is created or
lost between production, wear, and the two kinds of household.

**Not claimed here.** That consumption equals income out of steady state.
-/

noncomputable section

namespace JointResources
open ModifiedGoldenRule WageGrant DepreciationGolden LabourCapitalCRS

theorem resources (α A δ k L Lw : ℝ) (hk : 0 < k) (hL : 0 < L) :
    ((rgross α A δ k - 1) * k * L + wage α A k * (L - Lw)) + wage α A k * Lw +
      δ * (k * L) = out α A (k * L) L := by
  rw [exhaust α A k L hk hL]
  unfold rgross
  ring

theorem holder_cons_pos (α A δ k L Lw : ℝ) (hα1 : α < 1) (hA : 0 < A) (hk : 0 < k)
    (hL : 0 < L) (hρ : 0 < (rgross α A δ k - 1) * k) (hh : Lw ≤ L) :
    0 < (rgross α A δ k - 1) * k * L + wage α A k * (L - Lw) := by
  have hw := wage_pos α A k hα1 hA hk
  have h1 := mul_pos hρ hL
  have h2 := mul_nonneg hw.le (sub_nonneg.2 hh)
  linarith

end JointResources

#print axioms JointResources.resources
#print axioms JointResources.holder_cons_pos
