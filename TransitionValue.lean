/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TransitionOptimal

/-!
# The transition path is optimal (Stage 948)

* `log_cons`: `log c_t = log ((1 - α β) A) + α log K_t`.
* `value`: discounted log utility along the path converges, to
  `V = a / (1 - β) + α g / (1 - α β)`, where `a = log ((1 - α β) A) + α log K*` and
  `g = log K_0 - log K*`. So the value is affine in `log K_0` with slope `α / (1 - α β)`.
* `optimal`: if another feasible path from the same `K_0` has discounted log utility converging to
  `U'`, then `U' ≤ V`.

Together with Stages 945 and 946: from any starting capital, the reinvestment policy `K_{t+1} =
α β A K_t^α` is optimal for a log-utility planner with full depreciation, clears goods at every
date, and converges to the stationary stock.

**Not claimed here.** Depreciation below one, several households, and paths whose utility sums do
not converge.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace TransitionValue
open DepreciationGolden ModifiedGoldenRule TransitionPath TransitionEuler TransitionOptimal

theorem log_cons (α A β K0 : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0)
    (hab : α * β < 1) (t : ℕ) :
    Real.log (cpath α A β K0 t) =
      Real.log ((1 - α * β) * A) + α * Real.log (kpath α A β K0 t) := by
  have hk := path_pos α A β K0 hα hA hβ hK0 t
  have hc : 0 < (1 - α * β) * A := mul_pos (by linarith) hA
  unfold cpath
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hk α).ne', Real.log_rpow hk]

theorem value (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hK0 : 0 < K0) :
    Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (cpath α A β K0 t)) atTop
      (𝓝 ((Real.log ((1 - α * β) * A) + α * Real.log (kstar_d α A β 1)) * (1 - β)⁻¹ +
        α * (Real.log K0 - Real.log (kstar_d α A β 1)) * (1 - α * β)⁻¹)) := by
  have hab : α * β < 1 := by nlinarith
  set a := Real.log ((1 - α * β) * A) + α * Real.log (kstar_d α A β 1)
  set g := Real.log K0 - Real.log (kstar_d α A β 1)
  have hterm : ∀ t, β ^ t * Real.log (cpath α A β K0 t) = a * β ^ t + α * g * (α * β) ^ t := by
    intro t
    rw [log_cons α A β K0 hα hA hβ hK0 hab t]
    have hg := log_gap α A β K0 hα hα1 hA hβ hK0 t
    have hk : Real.log (kpath α A β K0 t) = Real.log (kstar_d α A β 1) + α ^ t * g := by
      linarith
    rw [hk, mul_pow]
    ring
  have h1 := (hasSum_geometric_of_lt_one hβ.le hβ1).mul_left a
  have h2 := (hasSum_geometric_of_lt_one (mul_pos hα hβ).le hab).mul_left (α * g)
  have h := (h1.add h2).tendsto_sum_nat
  refine h.congr (fun n => ?_)
  exact sum_congr rfl (fun t _ => (hterm t).symm)

theorem optimal (α A β K0 : ℝ) (kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hK0 : 0 < K0) (hkk0 : kk 0 = K0) (hkk : ∀ t, 0 < kk t)
    (hcc : ∀ t, 0 < A * kk t ^ α - kk (t + 1)) (U' : ℝ)
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (A * kk t ^ α - kk (t + 1)))
      atTop (𝓝 U')) :
    U' ≤ (Real.log ((1 - α * β) * A) + α * Real.log (kstar_d α A β 1)) * (1 - β)⁻¹ +
        α * (Real.log K0 - Real.log (kstar_d α A β 1)) * (1 - α * β)⁻¹ := by
  have hab : α * β < 1 := by nlinarith
  set V := (Real.log ((1 - α * β) * A) + α * Real.log (kstar_d α A β 1)) * (1 - β)⁻¹ +
    α * (Real.log K0 - Real.log (kstar_d α A β 1)) * (1 - α * β)⁻¹
  have hV := value α A β K0 hα hα1 hA hβ hβ1 hK0
  have hD : Tendsto (fun T : ℕ => ∑ t ∈ range (T + 1), β ^ t *
      (Real.log (A * kk t ^ α - kk (t + 1)) - Real.log (cpath α A β K0 t))) atTop
      (𝓝 (U' - V)) := by
    have h := (hU'.comp (tendsto_add_atTop_nat 1)).sub (hV.comp (tendsto_add_atTop_nat 1))
    refine h.congr (fun T => ?_)
    simp only [Function.comp, ← sum_sub_distrib, mul_sub]
  have hE : Tendsto (fun T : ℕ => β ^ T * (α * β / (1 - α * β))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const (α * β / (1 - α * β))
    rwa [zero_mul] at this
  have := le_of_tendsto_of_tendsto' hD hE
    (fun T => gain_le_tail α A β K0 kk hα hα1 hA hβ hK0 hab hkk0 hkk hcc T)
  linarith

end TransitionValue

#print axioms TransitionValue.log_cons
#print axioms TransitionValue.value
#print axioms TransitionValue.optimal
