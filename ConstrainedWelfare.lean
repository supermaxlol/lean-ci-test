/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryHolder

/-!
# Welfare in the no-borrowing stationary state (Stage 914)

Stage 908 gave the stationary state under the no-borrowing limit: the most patient household
holds all capital `K` and consumes `(R - 1) K + y`; the others consume their grant `y`.
This stage computes and compares lifetime values.

* `htm_value`: a hand-to-mouth household on a constant grant gets `log y / (1 - β)`.
* `holder_value`: the capital holder gets `log ((R - 1) K + y) / (1 - β)`.
* `holder_gap`: with `R > 1` and `K > 0`, the holder's consumption is strictly above the
  grant, so its value is strictly higher at the same discount factor.
* `grant_floor_value`: a grant `y > 0` gives every household a finite lifetime value
  `log y / (1 - β)`. With no grant (`y = 0`) a hand-to-mouth household consumes nothing,
  so the grant is what keeps non-holders' welfare finite.

**Not claimed here.** Comparison of values across different discount factors (they are not on
one scale), and welfare along the transition to the stationary state.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ConstrainedWelfare

theorem const_value (β x : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * x) ((1 - β)⁻¹ * x) :=
  (hasSum_geometric_of_lt_one hβ0 hβ1).mul_right x

theorem htm_value (β y : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * Real.log y) (Real.log y / (1 - β)) := by
  have := const_value β (Real.log y) hβ0 hβ1
  rwa [inv_mul_eq_div] at this

theorem holder_value (β R K y : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t * Real.log ((R - 1) * K + y))
      (Real.log ((R - 1) * K + y) / (1 - β)) := by
  have := const_value β (Real.log ((R - 1) * K + y)) hβ0 hβ1
  rwa [inv_mul_eq_div] at this

/-- **The capital holder is strictly better off than a hand-to-mouth household at the same
discount factor.** -/
theorem holder_gap (β R K y : ℝ) (hβ1 : β < 1) (hR : 1 < R) (hK : 0 < K) (hy : 0 < y) :
    Real.log y / (1 - β) < Real.log ((R - 1) * K + y) / (1 - β) := by
  have h1 : 0 < 1 - β := by linarith
  have hlt : y < (R - 1) * K + y := by nlinarith [mul_pos (sub_pos.2 hR) hK]
  exact div_lt_div_of_pos_right (Real.log_lt_log hy hlt) h1

theorem grant_floor_value (β y : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Summable (fun t : ℕ => β ^ t * Real.log y) :=
  (htm_value β y hβ0 hβ1).summable

theorem no_grant_htm_zero (R : ℝ) (t : ℕ) :
    ConstrainedEuler.cons R 0 (fun _ => 0) (fun _ => 0) t = 0 := by
  cases t with
  | zero => rw [ConstrainedEuler.cons_zero]; ring
  | succ t => rw [ConstrainedEuler.cons_succ]; ring

/-- Concrete witness. Discount factor one half, gross return two, capital
three and grant one. The holder consumes four against the grant one, the
value gap of `holder_gap` is strict, and `holder_value` gives the holder
lifetime value at these numbers. -/
theorem holder_gap_witness :
    Real.log 1 / (1 - (1 : ℝ) / 2) < Real.log ((2 - 1) * 3 + 1) / (1 - (1 : ℝ) / 2) ∧
    HasSum (fun t : ℕ => ((1 : ℝ) / 2) ^ t * Real.log ((2 - 1) * 3 + 1))
      (Real.log ((2 - 1) * 3 + 1) / (1 - (1 : ℝ) / 2)) :=
  ⟨holder_gap (1 / 2) 2 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    holder_value (1 / 2) 2 3 1 (by norm_num) (by norm_num)⟩

/-- NEGATIVE. Drop the hypothesis `1 < R`. At gross return one the holder
consumes exactly the grant, so the strict value gap fails. -/
theorem holder_gap_NEGATIVE (β K y : ℝ) :
    ¬ Real.log y / (1 - β) < Real.log ((1 - 1) * K + y) / (1 - β) := by
  simp

/-- Composition with Stage 908. The holder consumption path of
`StationaryHolder.holder_cons` is the constant stream whose lifetime value
is `holder_value`, at the same return, grant and capital. -/
theorem holder_value_stationary_composition (β R K y : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    HasSum (fun t : ℕ => β ^ t *
        Real.log (ConstrainedEuler.cons R (R * K + y) (fun _ => y) (fun _ => K) t))
      (Real.log ((R - 1) * K + y) / (1 - β)) := by
  simp only [StationaryHolder.holder_cons]
  exact holder_value β R K y hβ0 hβ1


end ConstrainedWelfare

#print axioms ConstrainedWelfare.const_value
#print axioms ConstrainedWelfare.htm_value
#print axioms ConstrainedWelfare.holder_value
#print axioms ConstrainedWelfare.holder_gap
#print axioms ConstrainedWelfare.grant_floor_value
#print axioms ConstrainedWelfare.no_grant_htm_zero
#print axioms ConstrainedWelfare.holder_gap_witness
#print axioms ConstrainedWelfare.holder_gap_NEGATIVE
#print axioms ConstrainedWelfare.holder_value_stationary_composition
