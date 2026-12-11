/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TransitionPath
import ModifiedGoldenRule

/-!
# The transition path satisfies the household's conditions (Stage 946)

Along the path of Stage 945, consumption is `c_t = (1 - α β) A K_t^α`, with `α β < 1`.

* `resources`: `c_t + K_{t+1} = A K_t^α` at every date. With `δ = 1` nothing is left of the old
  stock, so output splits into consumption and next-date capital.
* `cons_pos`: consumption is positive at every date.
* `euler`: `c_{t+1} = β · α A K_{t+1}^(α-1) · c_t` at every date. This is the log-utility Euler
  equation with gross return equal to the marginal product.
* `transversality`: `β^t K_{t+1} / c_t = β^t · α β / (1 - α β)`, which goes to zero.
* `cons_limit`: consumption converges to its stationary value `(1 - α β) A (K*)^α`.

So the path clears goods at every date, meets the Euler equation and transversality, and settles
at the stationary state from any start.

**Not claimed here.** That these conditions make the path optimal among all feasible paths
(sufficiency) is not proved in this stage. Several households, depreciation below one, and
wages are not covered.
-/

noncomputable section
open Filter Topology

namespace TransitionEuler
open DepreciationGolden ModifiedGoldenRule TransitionPath

/-- Consumption along the path. -/
def cpath (α A β K0 : ℝ) (t : ℕ) : ℝ := (1 - α * β) * A * kpath α A β K0 t ^ α

theorem resources (α A β K0 : ℝ) (t : ℕ) :
    cpath α A β K0 t + kpath α A β K0 (t + 1) = A * kpath α A β K0 t ^ α := by
  show (1 - α * β) * A * kpath α A β K0 t ^ α + α * A * β * kpath α A β K0 t ^ α = _
  ring

theorem cons_pos (α A β K0 : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0)
    (hab : α * β < 1) (t : ℕ) : 0 < cpath α A β K0 t :=
  mul_pos (mul_pos (by linarith) hA) (Real.rpow_pos_of_pos (path_pos α A β K0 hα hA hβ hK0 t) α)

theorem euler (α A β K0 : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    cpath α A β K0 (t + 1) = β * mpk α A (kpath α A β K0 (t + 1)) * cpath α A β K0 t := by
  have hk1 := path_pos α A β K0 hα hA hβ hK0 (t + 1)
  have e : kpath α A β K0 (t + 1) = α * A * β * kpath α A β K0 t ^ α := rfl
  have hr : kpath α A β K0 (t + 1) ^ (α - 1) * kpath α A β K0 (t + 1) =
      kpath α A β K0 (t + 1) ^ α := by
    rw [Real.rpow_sub_one hk1.ne', div_mul_cancel₀ _ hk1.ne']
  unfold cpath mpk
  linear_combination (1 - α * β) * A * kpath α A β K0 (t + 1) ^ (α - 1) * e -
    (1 - α * β) * A * hr

theorem transversality (α A β K0 : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1)
    (hK0 : 0 < K0) (hab : α * β < 1) :
    (∀ t, β ^ t * kpath α A β K0 (t + 1) / cpath α A β K0 t =
      β ^ t * (α * β / (1 - α * β))) ∧
    Tendsto (fun t : ℕ => β ^ t * kpath α A β K0 (t + 1) / cpath α A β K0 t) atTop (𝓝 0) := by
  have key : ∀ t, β ^ t * kpath α A β K0 (t + 1) / cpath α A β K0 t =
      β ^ t * (α * β / (1 - α * β)) := by
    intro t
    have hp := Real.rpow_pos_of_pos (path_pos α A β K0 hα hA hβ hK0 t) α
    have h1 : (1 - α * β) ≠ 0 := by linarith
    show β ^ t * (α * A * β * kpath α A β K0 t ^ α) / ((1 - α * β) * A * kpath α A β K0 t ^ α) = _
    field_simp
  refine ⟨key, ?_⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const (α * β / (1 - α * β))
  rw [zero_mul] at h
  exact h.congr (fun t => (key t).symm)

theorem cons_limit (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hK0 : 0 < K0) :
    Tendsto (cpath α A β K0) atTop (𝓝 ((1 - α * β) * A * kstar_d α A β 1 ^ α)) := by
  have hK : 0 < kstar_d α A β 1 := by
    rw [kstar_one]; exact Real.rpow_pos_of_pos (mul_pos (mul_pos hα hA) hβ) _
  have h := (converges α A β K0 hα hα1 hA hβ hK0).rpow_const (p := α) (Or.inl hK.ne')
  exact h.const_mul ((1 - α * β) * A)

end TransitionEuler

#print axioms TransitionEuler.resources
#print axioms TransitionEuler.cons_pos
#print axioms TransitionEuler.euler
#print axioms TransitionEuler.transversality
#print axioms TransitionEuler.cons_limit
