/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DepreciationGolden

/-!
# Convergence of capital from any starting stock (Stage 945)

This is the first transition result for the capital stock. Take full depreciation, `δ = 1`, and
let the holder reinvest the share `α β` of output, the classical log-utility policy:

  `K_{t+1} = α A β K_t^α`, from any `K_0 > 0`.

* `path_pos`: the stock stays positive.
* `kstar_one`: with `δ = 1` the stationary stock of Stage 922 is `K* = (α A β)^(1/(1-α))`.
* `log_step`: `log K_{t+1} = log (α A β) + α log K_t`.
* `log_gap`: `log K_t - log K* = α^t (log K_0 - log K*)`. The log gap shrinks by the factor `α`
  each date, whatever the start.
* `fixed_point`: `K*` is a rest point of the path.
* `converges`: `K_t → K*` from every `K_0 > 0`.

So with this policy the economy reaches the stationary stock from any starting capital.

**Not claimed here.** Optimality of the policy is Stage 946 (Euler equation and transversality;
sufficiency among all feasible paths is not proved). Depreciation below one and several
households with unequal patience are not covered.
-/

noncomputable section
open Filter Topology

namespace TransitionPath
open DepreciationGolden

/-- The capital path under the reinvestment share `α β`, with `δ = 1`. -/
def kpath (α A β K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => α * A * β * kpath α A β K0 t ^ α

theorem path_pos (α A β K0 : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0) :
    ∀ t, 0 < kpath α A β K0 t
  | 0 => hK0
  | t + 1 => by
    show 0 < α * A * β * kpath α A β K0 t ^ α
    exact mul_pos (mul_pos (mul_pos hα hA) hβ)
      (Real.rpow_pos_of_pos (path_pos α A β K0 hα hA hβ hK0 t) α)

theorem kstar_one (α A β : ℝ) : kstar_d α A β 1 = (α * A * β) ^ (1 / (1 - α)) := by
  unfold kstar_d
  norm_num

theorem log_kstar (α A β : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) :
    Real.log (kstar_d α A β 1) = Real.log (α * A * β) / (1 - α) := by
  rw [kstar_one, Real.log_rpow (mul_pos (mul_pos hα hA) hβ)]
  ring

theorem log_step (α A β K0 : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    Real.log (kpath α A β K0 (t + 1)) =
      Real.log (α * A * β) + α * Real.log (kpath α A β K0 t) := by
  have hk := path_pos α A β K0 hα hA hβ hK0 t
  show Real.log (α * A * β * kpath α A β K0 t ^ α) = _
  rw [Real.log_mul (mul_pos (mul_pos hα hA) hβ).ne' (Real.rpow_pos_of_pos hk α).ne',
    Real.log_rpow hk]

theorem log_gap (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hK0 : 0 < K0) (t : ℕ) :
    Real.log (kpath α A β K0 t) - Real.log (kstar_d α A β 1) =
      α ^ t * (Real.log K0 - Real.log (kstar_d α A β 1)) := by
  have hL := log_kstar α A β hα hA hβ
  have h1 : (1 - α) ≠ 0 := by linarith
  have hfix : Real.log (α * A * β) = (1 - α) * Real.log (kstar_d α A β 1) := by
    rw [hL]; field_simp
  induction t with
  | zero => simp [kpath]
  | succ t ih =>
    rw [log_step α A β K0 hα hA hβ hK0 t, pow_succ, hfix]
    linear_combination α * ih

theorem fixed_point (α A β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β) :
    α * A * β * kstar_d α A β 1 ^ α = kstar_d α A β 1 := by
  have hK : 0 < kstar_d α A β 1 := by
    rw [kstar_one]; exact Real.rpow_pos_of_pos (mul_pos (mul_pos hα hA) hβ) _
  have hc : 0 < α * A * β := mul_pos (mul_pos hα hA) hβ
  have hL := log_kstar α A β hα hA hβ
  have h1 : (1 - α) ≠ 0 := by linarith
  apply Real.log_injOn_pos (Set.mem_Ioi.2 (mul_pos hc (Real.rpow_pos_of_pos hK α)))
    (Set.mem_Ioi.2 hK)
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hK α).ne', Real.log_rpow hK, hL]
  field_simp
  ring

theorem converges (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hK0 : 0 < K0) :
    Tendsto (kpath α A β K0) atTop (𝓝 (kstar_d α A β 1)) := by
  have hK : 0 < kstar_d α A β 1 := by
    rw [kstar_one]; exact Real.rpow_pos_of_pos (mul_pos (mul_pos hα hA) hβ) _
  have hpow : Tendsto (fun t : ℕ => α ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα.le hα1
  have hlog : Tendsto (fun t => Real.log (kpath α A β K0 t)) atTop
      (𝓝 (Real.log (kstar_d α A β 1))) := by
    have h2 : Tendsto (fun t : ℕ => α ^ t * (Real.log K0 - Real.log (kstar_d α A β 1)) +
        Real.log (kstar_d α A β 1)) atTop
        (𝓝 (0 * (Real.log K0 - Real.log (kstar_d α A β 1)) + Real.log (kstar_d α A β 1))) :=
      (hpow.mul_const _).add_const _
    rw [zero_mul, zero_add] at h2
    refine h2.congr (fun t => ?_)
    have := log_gap α A β K0 hα hα1 hA hβ hK0 t
    linarith
  have he := (Real.continuous_exp.tendsto _).comp hlog
  rw [Real.exp_log hK] at he
  refine he.congr (fun t => ?_)
  simp only [Function.comp]
  exact Real.exp_log (path_pos α A β K0 hα hA hβ hK0 t)

end TransitionPath

#print axioms TransitionPath.path_pos
#print axioms TransitionPath.kstar_one
#print axioms TransitionPath.log_step
#print axioms TransitionPath.log_gap
#print axioms TransitionPath.fixed_point
#print axioms TransitionPath.converges
