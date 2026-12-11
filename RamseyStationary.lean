/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseySufficient
import WageGrant

/-!
# Staying at the patient stationary stock is optimal, with partial depreciation (Stage 981)

Setting of Stage 980. Let `k* = K*_δ` (Stage 937) and `c* = A k*^α - δ k*`.

* `cstar_pos`: `c* > 0`.
* `stay_euler`: the constant path `k_t = k*` satisfies the Euler equation.
* `stay_tvc`: it satisfies transversality, `β^T k* / c* → 0`.
* `stay_value`: its discounted utility is `log c* / (1 - β)`.
* `stay_optimal`: starting from `K_0 = k*`, no feasible path with positive capital and
  consumption and a convergent utility sum does better than staying at `k*`.

So with any depreciation rate `0 ≤ δ ≤ 1`, the patient stationary state is not only a rest point
of the Euler equation but the optimum from that start.

**Not claimed here.** The optimal path from `K_0 ≠ k*` when `δ < 1` (no closed form is known to
us, and existence is not proved here).
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace RamseyStationary
open ModifiedGoldenRule WageGrant DepreciationGolden RamseyConcave RamseySufficient

theorem cstar_pos (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    0 < fK α A δ (kstar_d α A β δ) - kstar_d α A β δ := by
  have hk := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  have h1 := euler_exhaust α A (kstar_d α A β δ) hk
  have hw := wage_pos α A (kstar_d α A β δ) hα1 hA hk
  have h2 := golden_rule_d α A β δ hα hα1 hA hβ hβ1 hδ0
  unfold rgross at h2
  have hPd : δ < mpk α A (kstar_d α A β δ) := by nlinarith
  have h3 : δ * kstar_d α A β δ < mpk α A (kstar_d α A β δ) * kstar_d α A β δ :=
    mul_lt_mul_of_pos_right hPd hk
  have e : fK α A δ (kstar_d α A β δ) - kstar_d α A β δ =
      A * kstar_d α A β δ ^ α - δ * kstar_d α A β δ := by unfold fK; ring
  linarith

theorem stay_euler (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (t : ℕ) :
    cons α A δ (fun _ => kstar_d α A β δ) (t + 1) =
      β * rgross α A δ (kstar_d α A β δ) * cons α A δ (fun _ => kstar_d α A β δ) t := by
  rw [golden_rule_d α A β δ hα hα1 hA hβ hβ1 hδ0, one_mul]
  rfl

theorem stay_tvc (α A β δ : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun T : ℕ => β ^ T * kstar_d α A β δ /
      cons α A δ (fun _ => kstar_d α A β δ) T) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const
    (kstar_d α A β δ / (fK α A δ (kstar_d α A β δ) - kstar_d α A β δ))
  rw [zero_mul] at h
  refine h.congr (fun T => ?_)
  show β ^ T * (kstar_d α A β δ / (fK α A δ (kstar_d α A β δ) - kstar_d α A β δ)) =
    β ^ T * kstar_d α A β δ / (fK α A δ (kstar_d α A β δ) - kstar_d α A β δ)
  ring

theorem stay_value (α A β δ : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      Real.log (cons α A δ (fun _ => kstar_d α A β δ) t)) atTop
      (𝓝 (Real.log (fK α A δ (kstar_d α A β δ) - kstar_d α A β δ) * (1 - β)⁻¹)) := by
  have h := ((hasSum_geometric_of_lt_one hβ.le hβ1).mul_left
    (Real.log (fK α A δ (kstar_d α A β δ) - kstar_d α A β δ))).tendsto_sum_nat
  refine h.congr (fun n => sum_congr rfl (fun t _ => ?_))
  show Real.log (fK α A δ (kstar_d α A β δ) - kstar_d α A β δ) * β ^ t =
    β ^ t * Real.log (fK α A δ (kstar_d α A β δ) - kstar_d α A β δ)
  ring

theorem stay_optimal (α A β δ : ℝ) (kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hkk0 : kk 0 = kstar_d α A β δ)
    (hkk : ∀ t, 0 < kk t) (hcc : ∀ t, 0 < cons α A δ kk t) (U' : ℝ)
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (cons α A δ kk t)) atTop (𝓝 U')) :
    U' ≤ Real.log (fK α A δ (kstar_d α A β δ) - kstar_d α A β δ) * (1 - β)⁻¹ := by
  have hk := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  have hc := cstar_pos α A β δ hα hα1 hA hβ hβ1 hδ0
  exact optimal α A β δ (kstar_d α A β δ) (fun _ => kstar_d α A β δ) kk hα hα1 hA hβ rfl hkk0
    (fun _ => hk) hkk (fun _ => hc) hcc (stay_euler α A β δ hα hα1 hA hβ hβ1 hδ0)
    (stay_tvc α A β δ hβ hβ1) _ U' (stay_value α A β δ hβ hβ1) hU'

end RamseyStationary

#print axioms RamseyStationary.cstar_pos
#print axioms RamseyStationary.stay_euler
#print axioms RamseyStationary.stay_tvc
#print axioms RamseyStationary.stay_value
#print axioms RamseyStationary.stay_optimal
