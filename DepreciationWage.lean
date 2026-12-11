/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import WageGrant
import DepreciationGolden

/-!
# Wages, holdings and resources with depreciation (Stage 923)

Stage 921 closed the no-borrowing stationary state with wage grants and no depreciation. Stage
922 found the capital stock `K*_δ` when a fraction `δ ≥ 0` (economically `δ ≤ 1`) wears out each date. This stage joins
them.

* `resources_d`: with the holder consuming `(R - 1) K` plus its wage share and every other
  household consuming its wage share, total consumption is `A K^α - δ K`. That is output less the
  capital needed to replace wear, so the stock stays at `K`.
* `stationary_d`: at `K*_δ` with `R = 1 - δ + α A K*_δ^(α - 1)` and each grant equal to the wage
  share, the most patient household holding `K*_δ` is optimal for it, every other household's
  best plan is to live on its wage, and capital clears.

So depreciation changes the size of the stock and what is left to consume. It does not change who
holds capital or how the others live.

**Not claimed here.** Paths away from the stationary state.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace DepreciationWage
open ConstrainedEuler StationaryHolder ModifiedGoldenRule WageGrant DepreciationGolden

/-- **Consumption is output less replacement of worn capital.** -/
theorem resources_d {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (α A δ K : ℝ)
    (i0 : I) (hK : 0 < K) :
    ∑ i, ((if i = i0 then (rgross α A δ K - 1) * K else 0) +
        wage α A K / (Fintype.card I : ℝ)) = A * K ^ α - δ * K := by
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_add_distrib, sum_ite_eq' univ i0]
  simp only [mem_univ, ite_true]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  have := euler_exhaust α A K hK
  unfold rgross
  linear_combination this

/-- **The stationary state with wage grants and depreciation.** -/
theorem stationary_d {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (α A δ : ℝ)
    (β : I → ℝ) (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ0 : 0 ≤ δ)
    (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0) :
    let K := kstar_d α A (β i0) δ
    let R := rgross α A δ K
    let y := wage α A K / (Fintype.card I : ℝ)
    (∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R y (fun _ => y) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R y (fun _ => y) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log y) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y) (fun _ => y) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y) (fun _ => y) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y)) := by
  intro K R y
  have hK : 0 < K := kstar_d_pos α A (β i0) δ hα hA (hβ i0) hβ1 hδ0
  have hy : 0 < y := share_pos (I := I) α A K hα1 hA hK
  have h0 : β i0 * R = 1 := golden_rule_d α A (β i0) δ hα hα1 hA (hβ i0) hβ1 hδ0
  have hR1 : 1 < R := by
    have := hβ i0
    nlinarith
  have hc : 0 < (R - 1) * K + y := by
    have := mul_pos (sub_pos.2 hR1) hK
    linarith
  exact stationary_ownership β R (fun _ => y) i0 K hβ hβ1 h0
    (fun i => others_d α A (β i0) δ (β i) hα hα1 hA (hβ i0) hβ1 hδ0 (htop i))
    (fun _ => hy) hK.le hc

end DepreciationWage

#print axioms DepreciationWage.resources_d
#print axioms DepreciationWage.stationary_d
