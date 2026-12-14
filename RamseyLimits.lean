/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseySpeed
import GoldenCompare
import TransitionValue
import TransitionWorkersSave

/-!
# Boundary cases of the stationary stock, and the full-depreciation bridge (Stage 1001)

Resources `f(K) = A K^α + (1-δ)K` (Stage 979), log utility, `0 < α < 1`,
`K*_δ = (α β A / (1 - β(1-δ)))^(1/(1-α))` (Stage 922).

**Depreciation limits.**

* `kstar_d_continuousAt_delta`: `K*_δ` is continuous in `δ` wherever `1 - β(1-δ) ≠ 0`.
* `limit_delta_one`: as `δ → 1`, `K*_δ → (α β A)^(1/(1-α))`, the full-depreciation stock of
  Stage 945.
* `limit_delta_zero`: as `δ → 0`, `K*_δ → K*`, the no-depreciation stock of Stage 916.

**Patience limits.**

* `patience_limit_golden`: with `δ > 0`, as `β → 1`, `K*_δ → (α A/δ)^(1/(1-α))`, the golden-rule
  stock of Stage 982. Perfect patience recovers the golden rule; Stage 982 shows `K*_δ` stays
  strictly below it for every `β < 1`.
* `patience_limit_zero`: as `β → 0`, `K*_δ → 0`.
* `no_wear_unbounded`, `no_wear_diverges`: with `δ = 0` there is no golden-rule stock, and
  `K*_0 → ∞` as `β → 1` from below.

**Productivity limits.**

* `productivity_limit_zero`: as `A → 0`, `K*_δ → 0`.
* `productivity_diverges`: as `A → ∞`, `K*_δ → ∞`.

**Full depreciation reconnects to Stages 945-950.** With `δ = 1`:

* `fK_one`, `rgross_one`: resources are `A K^α` and the gross return is the marginal product,
  so the problem of Stage 980 is the problem of Stages 945-948.
* `cons_one_path`: on the path `k_{t+1} = α β A k_t^α` of Stage 945, consumption in the sense
  of Stage 980 is the consumption `(1 - αβ) A k_t^α` of Stage 946.
* `euler_one_path`, `tvc_one_path`: that path meets Stage 980's Euler equation and
  transversality condition.
* `optimal_one`: so Stage 980's sufficiency theorem gives the optimality of Stage 948 again,
  from a different proof.
* `workers_save_one`: Stage 950's result in Stage 980's notation: from a low enough `K_0`, any
  patience `b > 0` gives `b R(k_1) > 1`.

Status: **PROVED** for the limits and the bridge as stated.

**Not claimed here.** Limits of the optimal path itself (rather than of its rest point) as
`δ`, `β` or `A` move. Uniform convergence of the paths. Anything for `α → 0` or `α → 1`.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology Set

namespace RamseyLimits
open ModifiedGoldenRule DepreciationGolden RamseyConcave RamseySufficient TransitionPath
  TransitionEuler GoldenCompare RamseySpeed

/-! ## Depreciation limits -/

theorem kstar_d_continuousAt_delta (α A β δ0 : ℝ) (hα1 : α < 1)
    (hD : 1 - β * (1 - δ0) ≠ 0) : ContinuousAt (fun δ => kstar_d α A β δ) δ0 := by
  have hexp : 0 ≤ 1 / (1 - α) := (div_pos one_pos (by linarith)).le
  have hnum : ContinuousAt (fun _ : ℝ => α * A * β) δ0 := continuousAt_const
  have hden : ContinuousAt (fun δ : ℝ => 1 - β * (1 - δ)) δ0 := by fun_prop
  have hb : ContinuousAt (fun δ => α * A * β / (1 - β * (1 - δ))) δ0 := hnum.div hden hD
  exact hb.rpow_const (Or.inr hexp)

/-- **As `δ → 1` the stationary stock tends to the full-depreciation stock.** -/
theorem limit_delta_one (α A β : ℝ) (hα1 : α < 1) :
    Tendsto (fun δ => kstar_d α A β δ) (𝓝 1) (𝓝 ((α * A * β) ^ (1 / (1 - α)))) := by
  have hD : 1 - β * (1 - (1 : ℝ)) ≠ 0 := by simp
  have h := (kstar_d_continuousAt_delta α A β 1 hα1 hD).tendsto
  rwa [kstar_one] at h

/-- **As `δ → 0` the stationary stock tends to the no-depreciation stock.** -/
theorem limit_delta_zero (α A β : ℝ) (hα1 : α < 1) (hβ1 : β < 1) :
    Tendsto (fun δ => kstar_d α A β δ) (𝓝 0) (𝓝 (kstar α A β)) := by
  have hD : 1 - β * (1 - (0 : ℝ)) ≠ 0 := by
    rw [sub_zero, mul_one]; exact ne_of_gt (by linarith)
  have h := (kstar_d_continuousAt_delta α A β 0 hα1 hD).tendsto
  rwa [kstar_d_zero] at h

/-! ## Patience limits -/

theorem kstar_d_continuousAt_beta (α A δ β0 : ℝ) (hα1 : α < 1)
    (hD : 1 - β0 * (1 - δ) ≠ 0) : ContinuousAt (fun β => kstar_d α A β δ) β0 := by
  have hexp : 0 ≤ 1 / (1 - α) := (div_pos one_pos (by linarith)).le
  have hnum : ContinuousAt (fun β : ℝ => α * A * β) β0 := by fun_prop
  have hden : ContinuousAt (fun β : ℝ => 1 - β * (1 - δ)) β0 := by fun_prop
  have hb : ContinuousAt (fun β => α * A * β / (1 - β * (1 - δ))) β0 := hnum.div hden hD
  exact hb.rpow_const (Or.inr hexp)

/-- **Perfect patience recovers the golden rule.** -/
theorem patience_limit_golden (α A δ : ℝ) (hα1 : α < 1) (hδ : 0 < δ) :
    Tendsto (fun β => kstar_d α A β δ) (𝓝 1) (𝓝 (kgold α A δ)) := by
  have hD : 1 - (1 : ℝ) * (1 - δ) ≠ 0 := by
    rw [one_mul, sub_sub_cancel]; exact hδ.ne'
  have h := (kstar_d_continuousAt_beta α A δ 1 hα1 hD).tendsto
  have e : kstar_d α A 1 δ = kgold α A δ := by
    unfold kstar_d kgold
    rw [mul_one, one_mul, sub_sub_cancel]
  rwa [e] at h

/-- **With no patience there is no capital.** -/
theorem patience_limit_zero (α A δ : ℝ) (hα1 : α < 1) :
    Tendsto (fun β => kstar_d α A β δ) (𝓝 0) (𝓝 0) := by
  have hD : 1 - (0 : ℝ) * (1 - δ) ≠ 0 := by simp
  have h := (kstar_d_continuousAt_beta α A δ 0 hα1 hD).tendsto
  have e : kstar_d α A 0 δ = 0 := by
    unfold kstar_d
    rw [mul_zero, zero_div]
    exact Real.zero_rpow (div_pos one_pos (by linarith)).ne'
  rwa [e] at h

/-- **Without wear, patience close to one gives an arbitrarily large stationary stock.** -/
theorem no_wear_unbounded (α A M : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) :
    ∃ β, 0 < β ∧ β < 1 ∧ M < kstar_d α A β 0 := by
  have hαA : 0 < α * A := mul_pos hα hA
  set t := max M 1 + 1 with ht
  have ht1 : 1 ≤ t := by have := le_max_right M 1; linarith
  have htM : M < t := by have := le_max_left M 1; linarith
  have ht0 : 0 < t := by linarith
  have hden : 0 < t + α * A := by linarith
  refine ⟨t / (t + α * A), div_pos ht0 hden, (div_lt_one hden).2 (by linarith), ?_⟩
  have hbase : α * A * (t / (t + α * A)) / (1 - t / (t + α * A) * (1 - 0)) = t := by
    rw [sub_zero, mul_one]
    have h1 : 1 - t / (t + α * A) = α * A / (t + α * A) := by
      rw [eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']
      ring
    rw [h1, div_eq_iff (div_pos hαA hden).ne']
    ring
  have hexp : 1 ≤ 1 / (1 - α) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold kstar_d
  rw [hbase]
  calc M < t := htM
    _ = t ^ (1 : ℝ) := (Real.rpow_one t).symm
    _ ≤ t ^ (1 / (1 - α)) := Real.rpow_le_rpow_of_exponent_le ht1 hexp

/-- **Without wear, the stationary stock diverges as patience tends to one.** -/
theorem no_wear_diverges (α A : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) :
    Tendsto (fun β => kstar_d α A β 0) (𝓝[<] 1) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨β0, hβ0, hβ01, hM⟩ := no_wear_unbounded α A M hα hα1 hA
  filter_upwards [Ioo_mem_nhdsLT hβ01] with β hβ
  exact (hM.trans (kstar_d_mono_beta α A β0 β 0 hα hα1 hA hβ0 hβ.1 hβ.2 le_rfl)).le

/-! ## Productivity limits -/

theorem kstar_d_continuousAt_A (α β δ A0 : ℝ) (hα1 : α < 1)
    (hD : 1 - β * (1 - δ) ≠ 0) : ContinuousAt (fun A => kstar_d α A β δ) A0 := by
  have hexp : 0 ≤ 1 / (1 - α) := (div_pos one_pos (by linarith)).le
  have hnum : ContinuousAt (fun A : ℝ => α * A * β) A0 := by fun_prop
  have hden : ContinuousAt (fun _ : ℝ => 1 - β * (1 - δ)) A0 := continuousAt_const
  have hb : ContinuousAt (fun A => α * A * β / (1 - β * (1 - δ))) A0 := hnum.div hden hD
  exact hb.rpow_const (Or.inr hexp)

/-- **With no productivity there is no capital.** -/
theorem productivity_limit_zero (α β δ : ℝ) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 ≤ δ) : Tendsto (fun A => kstar_d α A β δ) (𝓝 0) (𝓝 0) := by
  have hD := D_pos β δ hβ hβ1 hδ0
  have h := (kstar_d_continuousAt_A α β δ 0 hα1 hD.ne').tendsto
  have e : kstar_d α 0 β δ = 0 := by
    unfold kstar_d
    rw [mul_zero, zero_mul, zero_div]
    exact Real.zero_rpow (div_pos one_pos (by linarith)).ne'
  rwa [e] at h

/-- **Unbounded productivity gives an unbounded stationary stock.** -/
theorem productivity_diverges (α β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) : Tendsto (fun A => kstar_d α A β δ) atTop atTop := by
  have hD := D_pos β δ hβ hβ1 hδ0
  have hc : 0 < α * β / (1 - β * (1 - δ)) := div_pos (mul_pos hα hβ) hD
  have hexp : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  have h1 : Tendsto (fun A : ℝ => α * β / (1 - β * (1 - δ)) * A) atTop atTop :=
    Tendsto.const_mul_atTop hc tendsto_id
  refine ((tendsto_rpow_atTop hexp).comp h1).congr (fun A => ?_)
  show (α * β / (1 - β * (1 - δ)) * A) ^ (1 / (1 - α)) = kstar_d α A β δ
  unfold kstar_d
  congr 1
  ring

/-! ## Full depreciation: the bridge to Stages 945-950 -/

theorem fK_one (α A K : ℝ) : fK α A 1 K = A * K ^ α := by
  unfold fK; ring

theorem rgross_one (α A K : ℝ) : rgross α A 1 K = mpk α A K := by
  unfold rgross; ring

/-- On the path of Stage 945, Stage 980's consumption is Stage 946's consumption. -/
theorem cons_one_path (α A β K0 : ℝ) (t : ℕ) :
    cons α A 1 (kpath α A β K0) t = cpath α A β K0 t := by
  have h := TransitionEuler.resources α A β K0 t
  show fK α A 1 (kpath α A β K0 t) - kpath α A β K0 (t + 1) = _
  rw [fK_one]
  linarith

theorem euler_one_path (α A β K0 : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0)
    (t : ℕ) :
    cons α A 1 (kpath α A β K0) (t + 1) =
      β * rgross α A 1 (kpath α A β K0 (t + 1)) * cons α A 1 (kpath α A β K0) t := by
  rw [cons_one_path, cons_one_path, rgross_one]
  exact TransitionEuler.euler α A β K0 hα hA hβ hK0 t

theorem tvc_one_path (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hK0 : 0 < K0) :
    Tendsto (fun T : ℕ => β ^ T * kpath α A β K0 (T + 1) / cons α A 1 (kpath α A β K0) T)
      atTop (𝓝 0) := by
  have hab : α * β < 1 := by nlinarith
  refine (TransitionEuler.transversality α A β K0 hα hA hβ hβ1 hK0 hab).2.congr (fun T => ?_)
  rw [cons_one_path]

/-- **Stage 980's sufficiency theorem gives the optimality of Stage 948.** -/
theorem optimal_one (α A β K0 : ℝ) (kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hK0 : 0 < K0) (hkk0 : kk 0 = K0) (hkk : ∀ t, 0 < kk t)
    (hcc : ∀ t, 0 < cons α A 1 kk t) (U' : ℝ)
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (cons α A 1 kk t)) atTop
      (𝓝 U')) :
    U' ≤ (Real.log ((1 - α * β) * A) + α * Real.log (kstar_d α A β 1)) * (1 - β)⁻¹ +
        α * (Real.log K0 - Real.log (kstar_d α A β 1)) * (1 - α * β)⁻¹ := by
  have hab : α * β < 1 := by nlinarith
  have hU := TransitionValue.value α A β K0 hα hα1 hA hβ hβ1 hK0
  have hU1 : Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      Real.log (cons α A 1 (kpath α A β K0) t)) atTop
      (𝓝 ((Real.log ((1 - α * β) * A) + α * Real.log (kstar_d α A β 1)) * (1 - β)⁻¹ +
        α * (Real.log K0 - Real.log (kstar_d α A β 1)) * (1 - α * β)⁻¹)) :=
    hU.congr (fun n => sum_congr rfl (fun t _ => by rw [cons_one_path]))
  exact RamseySufficient.optimal α A β 1 K0 (kpath α A β K0) kk hα hα1 hA hβ rfl hkk0
    (path_pos α A β K0 hα hA hβ hK0) hkk
    (fun t => by rw [cons_one_path]; exact TransitionEuler.cons_pos α A β K0 hα hA hβ hK0 hab t)
    hcc (euler_one_path α A β K0 hα hA hβ hK0) (tvc_one_path α A β K0 hα hα1 hA hβ hβ1 hK0)
    _ U' hU1 hU'

/-- **Stage 950 in Stage 980's notation.** -/
theorem workers_save_one (α A β b : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hb : 0 < b) : ∃ K0 : ℝ, 0 < K0 ∧ 1 < b * rgross α A 1 (kpath α A β K0 1) := by
  obtain ⟨K0, hK0, h⟩ := TransitionWorkersSave.workers_save α A β b hα hα1 hA hβ hb
  exact ⟨K0, hK0, by rw [rgross_one]; exact h⟩

end RamseyLimits

#print axioms RamseyLimits.kstar_d_continuousAt_delta
#print axioms RamseyLimits.limit_delta_one
#print axioms RamseyLimits.limit_delta_zero
#print axioms RamseyLimits.kstar_d_continuousAt_beta
#print axioms RamseyLimits.patience_limit_golden
#print axioms RamseyLimits.patience_limit_zero
#print axioms RamseyLimits.no_wear_unbounded
#print axioms RamseyLimits.no_wear_diverges
#print axioms RamseyLimits.kstar_d_continuousAt_A
#print axioms RamseyLimits.productivity_limit_zero
#print axioms RamseyLimits.productivity_diverges
#print axioms RamseyLimits.fK_one
#print axioms RamseyLimits.rgross_one
#print axioms RamseyLimits.cons_one_path
#print axioms RamseyLimits.euler_one_path
#print axioms RamseyLimits.tvc_one_path
#print axioms RamseyLimits.optimal_one
#print axioms RamseyLimits.workers_save_one
