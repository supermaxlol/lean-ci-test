/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ProductionHolder

/-!
# Grants paid as wages from production (Stage 921)

Stages 908 and 917 took each household's grant as given. Here the grant is the household's wage.
Output is `A K^α` with one unit of labour split equally among the `N` households. Capital earns its
marginal product and labour earns the rest, `w(K) = (1 - α) A K^α`.

* `euler_exhaust`: capital income plus wages is all of output, `mpk(K) K + w(K) = A K^α`.
* `wage_pos`: the wage is positive.
* `wage_stationary`: Stage 917 holds with each grant equal to the wage share `w(K*) / N`. The most
  patient household holds `K*`, and every other household's best plan is to live on its wage.
* `resources_clear`: in that state total consumption equals output. The holder consumes its
  capital income plus its wage, the others consume their wage, and nothing is left over.

So the grant is no longer a free parameter. It is paid out of production, and the stationary
state under no borrowing closes: prices, holdings, plans and resources all agree.

**Not claimed here.** Depreciation (Stage 922), unequal labour endowments, and the path to this
state from other starting wealth.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace WageGrant
open ConstrainedEuler StationaryHolder ModifiedGoldenRule ProductionHolder

def wage (α A K : ℝ) : ℝ := (1 - α) * A * K ^ α

/-- **Capital income plus wages is all of output.** -/
theorem euler_exhaust (α A K : ℝ) (hK : 0 < K) : mpk α A K * K + wage α A K = A * K ^ α := by
  unfold mpk wage
  rw [Real.rpow_sub_one hK.ne']
  field_simp
  ring

theorem wage_pos (α A K : ℝ) (hα1 : α < 1) (hA : 0 < A) (hK : 0 < K) : 0 < wage α A K := by
  unfold wage
  exact mul_pos (mul_pos (by linarith) hA) (Real.rpow_pos_of_pos hK _)

theorem share_pos {I : Type*} [Fintype I] [Nonempty I] (α A K : ℝ) (hα1 : α < 1) (hA : 0 < A)
    (hK : 0 < K) : 0 < wage α A K / (Fintype.card I : ℝ) :=
  div_pos (wage_pos α A K hα1 hA hK) (by exact_mod_cast Fintype.card_pos)

/-- **The stationary state with wage grants.** -/
theorem wage_stationary {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (α A : ℝ)
    (β : I → ℝ) (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : ∀ i, 0 < β i)
    (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0) :
    let K := kstar α A (β i0)
    let R := rstar α A (β i0)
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
  have hK : 0 < K := kstar_pos α A (β i0) hα hA (hβ i0) hβ1
  have hy : 0 < y := share_pos (I := I) α A K hα1 hA hK
  exact production_stationary α A β (fun _ => y) i0 hα hα1 hA hβ hβ1 htop (fun _ => hy)

/-- **Resources clear: total consumption equals output.** -/
theorem resources_clear {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (α A b : ℝ)
    (i0 : I) (hα : 0 < α) (hA : 0 < A) (hb : 0 < b) (hb1 : b < 1) :
    ∑ i, ((if i = i0 then (rstar α A b - 1) * kstar α A b else 0) +
        wage α A (kstar α A b) / (Fintype.card I : ℝ)) =
      A * kstar α A b ^ α := by
  have hK := kstar_pos α A b hα hA hb hb1
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [sum_add_distrib, sum_ite_eq' univ i0]
  simp only [mem_univ, ite_true]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN, ← euler_exhaust α A _ hK]
  unfold rstar
  ring

/-- Connect witness (Stage 921): `euler_exhaust` and `wage_pos` at
`α = 1 / 2`, `A = 2`, `K = 1`: the wage is positive and capital income plus
wages exhaust output. -/
theorem witness_euler_exhaust :
    0 < wage (1 / 2) 2 1 ∧
      mpk (1 / 2) 2 1 * 1 + wage (1 / 2) 2 1 = 2 * (1 : ℝ) ^ (1 / 2 : ℝ) := by
  exact ⟨wage_pos _ _ _ (by norm_num) (by norm_num) (by norm_num),
    euler_exhaust _ _ _ (by norm_num)⟩

/-- Connect NEGATIVE (Stage 921): dropping the named hypothesis `hα1`
(`α < 1`) in the same model breaks `wage_pos`: at `α = 2` the wage is `-1`. -/
theorem wage_pos_NEGATIVE : ¬ (0 : ℝ) < wage 2 1 1 := by
  norm_num [wage]

end WageGrant

#print axioms WageGrant.euler_exhaust
#print axioms WageGrant.wage_pos
#print axioms WageGrant.share_pos
#print axioms WageGrant.wage_stationary
#print axioms WageGrant.resources_clear
#print axioms WageGrant.witness_euler_exhaust
#print axioms WageGrant.wage_pos_NEGATIVE
