/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import CapacityReplacement

/-!
# Interval and uncertain parameters (Stage 1092)

Parameters known only to lie in intervals. Each result says that the computed bounds contain
every value the true parameters could give.

* `add_mem`, `mul_mem_nonneg`: sums and products of non-negative interval parameters lie in the
  interval of the endpoint sums and products.
* `mono_mem`: a monotone formula evaluated at the endpoints bounds its value at any parameter.
* `steady_capacity_mem`: with investment `I ∈ [Il, Ih]` and wear `δ ∈ [δl, δh]`, `0 < δl`,
  `0 ≤ Il`, the steady capacity `I / δ` of Stage 1073 lies in `[Il / δh, Ih / δl]`.

**Built on earlier stages.** The steady state and convergence of capacity are Stage 1073
(`converges_1073`).

**Not claimed here.** Outward rounding of floating-point endpoints.
-/

noncomputable section
open Set

namespace IntervalParameters

theorem add_mem {a b al ah bl bh : ℝ} (ha : a ∈ Icc al ah) (hb : b ∈ Icc bl bh) :
    a + b ∈ Icc (al + bl) (ah + bh) := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

theorem mul_mem_nonneg {a b al ah bl bh : ℝ} (hal : 0 ≤ al) (hbl : 0 ≤ bl)
    (ha : a ∈ Icc al ah) (hb : b ∈ Icc bl bh) : a * b ∈ Icc (al * bl) (ah * bh) :=
  ⟨mul_le_mul ha.1 hb.1 hbl (hal.trans ha.1),
   mul_le_mul ha.2 hb.2 (hbl.trans hb.1) ((hal.trans ha.1).trans ha.2)⟩

theorem mono_mem {f : ℝ → ℝ} (hf : Monotone f) {a al ah : ℝ} (ha : a ∈ Icc al ah) :
    f a ∈ Icc (f al) (f ah) := ⟨hf ha.1, hf ha.2⟩

theorem steady_capacity_mem {I δ Il Ih δl δh : ℝ} (hIl : 0 ≤ Il) (hδl : 0 < δl)
    (hI : I ∈ Icc Il Ih) (hδ : δ ∈ Icc δl δh) : I / δ ∈ Icc (Il / δh) (Ih / δl) := by
  have hδ0 : 0 < δ := hδl.trans_le hδ.1
  have hδh : 0 < δh := hδ0.trans_le hδ.2
  constructor
  · calc Il / δh ≤ I / δh := div_le_div_of_nonneg_right hI.1 hδh.le
      _ ≤ I / δ := div_le_div_of_nonneg_left (hIl.trans hI.1) hδ0 hδ.2
  · calc I / δ ≤ Ih / δ := div_le_div_of_nonneg_right hI.2 hδ0.le
      _ ≤ Ih / δl := div_le_div_of_nonneg_left ((hIl.trans hI.1).trans hI.2) hδl hδ.1

alias converges_1073 := CapacityReplacement.converges

end IntervalParameters

#print axioms IntervalParameters.add_mem
#print axioms IntervalParameters.mul_mem_nonneg
#print axioms IntervalParameters.mono_mem
#print axioms IntervalParameters.steady_capacity_mem
