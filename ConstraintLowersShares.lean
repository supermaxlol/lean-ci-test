/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryUniqueN
import ConstrainedShares

/-!
# The no-borrowing limit lowers impatient households' shares to the floor (Stage 918)

Stage 911 found the resting shares when every household saves a fraction of wealth (the
unconstrained step). Stage 909 found that under the no-borrowing limit, with one saver, every
other household holds exactly the issuance floor `(1 - λ) γ / n / (1 + γ)`.

* `unconstrained_above_floor`: in the unconstrained resting distribution every share is
  strictly above the floor.
* `constraint_lowers_shares`: so for each non-saver, the constrained share (the floor) is
  strictly below its unconstrained resting share.

The borrowing limit matters for the result. Without it, impatient households keep a share above
the floor; with it, they keep only what issuance gives them.

**Not claimed here.** The size of the gap in closed form, and the many-saver constrained case.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ConstraintLowersShares
open VotedOwnership GrantSaving StationaryUniqueN ConstrainedShares

variable {I : Type*} [Fintype I]

/-- **Unconstrained resting shares sit strictly above the floor.** -/
theorem unconstrained_above_floor [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s)
    (hfix : jointStep γ lam β s = s) (i : I) :
    (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) < s i := by
  have hB := weight_pos β s hβ hs
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hsi := fixed_pos γ lam β s hγ hl0 hl1 hβ hs hfix i
  have ha : 0 < 1 + lam * γ := by nlinarith [mul_nonneg hl0 hγ.le]
  have e := fixed_eq γ lam β s hγ.le hβ hs hfix i
  have e2 : s i * (1 + γ) * (∑ j, β j * s j) =
      (1 - lam) * γ / (Fintype.card I : ℝ) * (∑ j, β j * s j) +
        s i * (1 + lam * γ) * β i := by linear_combination e
  have hpos : 0 < s i * (1 + lam * γ) * β i := mul_pos (mul_pos hsi ha) (hβ i)
  rw [div_lt_iff₀ h1γ]
  by_contra hc
  have hc := not_lt.1 hc
  have := mul_le_mul_of_nonneg_right hc hB.le
  linarith

/-- **The borrowing limit pushes each non-saver down to the floor.** -/
theorem constraint_lowers_shares [Nonempty I] [DecidableEq I] (γ lam : ℝ) (β s : I → ℝ)
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s)
    (hfix : jointStep γ lam β s = s) (i0 i : I) (hi : i ≠ i0) :
    issue γ lam (fun k => if k = i0 then (1 : ℝ) else 0) i < s i := by
  rw [other_share γ lam i0 i hi]
  exact unconstrained_above_floor γ lam β s hγ hl0 hl1 hβ hs hfix i

end ConstraintLowersShares

#print axioms ConstraintLowersShares.unconstrained_above_floor
#print axioms ConstraintLowersShares.constraint_lowers_shares
