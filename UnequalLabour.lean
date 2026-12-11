/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import WageGrant

/-!
# Wages with unequal labour (Stage 925)

Stage 921 split one unit of labour equally. Here household `i` supplies `ℓ_i > 0`, with
`Σ ℓ_i = 1`, and earns `ℓ_i w(K)`.

* `unequal_stationary`: at Stage 917's `(R*, K*)`, with each grant equal to `ℓ_i w(K*)`, the most
  patient household holding `K*` is optimal for it, and every other household's best plan is to
  live on its wage.
* `resources_unequal`: total consumption equals output.
* `holder_gap_wage`: at equal labour, the holder consumes strictly more than any other household,
  by exactly its capital income `(R* - 1) K*`.

So unequal labour changes how wages are split. It does not change who holds capital: that is
still set by patience alone.

**Not claimed here.** Labour supply chosen by households, and paths away from the stationary
state.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace UnequalLabour
open ConstrainedEuler StationaryHolder ModifiedGoldenRule ProductionHolder WageGrant

/-- **The stationary state with wages paid by labour supplied.** -/
theorem unequal_stationary {I : Type*} [Fintype I] [DecidableEq I] (α A : ℝ) (β ℓ : I → ℝ)
    (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : ∀ i, 0 < β i)
    (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0) (hℓ : ∀ i, 0 < ℓ i) :
    let K := kstar α A (β i0)
    let R := rstar α A (β i0)
    (∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (ℓ i * wage α A K) (fun _ => ℓ i * wage α A K) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t *
          Real.log (cons R (ℓ i * wage α A K) (fun _ => ℓ i * wage α A K) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (ℓ i * wage α A K)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + ℓ i0 * wage α A K) (fun _ => ℓ i0 * wage α A K) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T, β i0 ^ t * Real.log
        (cons R (R * K + ℓ i0 * wage α A K) (fun _ => ℓ i0 * wage α A K) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + ℓ i0 * wage α A K)) := by
  intro K R
  have hK : 0 < K := kstar_pos α A (β i0) hα hA (hβ i0) hβ1
  have hw := wage_pos α A K hα1 hA hK
  exact production_stationary α A β (fun i => ℓ i * wage α A K) i0 hα hα1 hA hβ hβ1 htop
    (fun i => mul_pos (hℓ i) hw)

/-- **Resources clear with unequal labour.** -/
theorem resources_unequal {I : Type*} [Fintype I] [DecidableEq I] (α A b : ℝ) (ℓ : I → ℝ)
    (i0 : I) (hα : 0 < α) (hA : 0 < A) (hb : 0 < b) (hb1 : b < 1) (hsum : ∑ i, ℓ i = 1) :
    ∑ i, ((if i = i0 then (rstar α A b - 1) * kstar α A b else 0) +
        ℓ i * wage α A (kstar α A b)) = A * kstar α A b ^ α := by
  have hK := kstar_pos α A b hα hA hb hb1
  rw [sum_add_distrib, sum_ite_eq' univ i0]
  simp only [mem_univ, ite_true]
  rw [← sum_mul, hsum, one_mul]
  have := euler_exhaust α A (kstar α A b) hK
  unfold rstar
  linear_combination this

/-- **The holder consumes more, by exactly its capital income.** -/
theorem holder_gap_wage (α A b w : ℝ) (hα : 0 < α) (hA : 0 < A) (hb : 0 < b) (hb1 : b < 1) :
    ((rstar α A b - 1) * kstar α A b + w) - w = mpk α A (kstar α A b) * kstar α A b ∧
      w < (rstar α A b - 1) * kstar α A b + w := by
  have hK := kstar_pos α A b hα hA hb hb1
  have hm := mpk_pos α A (kstar α A b) hα hA hK
  unfold rstar
  constructor
  · ring
  · nlinarith [mul_pos hm hK]

end UnequalLabour

#print axioms UnequalLabour.unequal_stationary
#print axioms UnequalLabour.resources_unequal
#print axioms UnequalLabour.holder_gap_wage
