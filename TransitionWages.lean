/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TransitionEuler
import PathResources

/-!
# The transition with wages and one capital holder (Stage 949)

Stages 945 to 948 describe a planner. This stage splits income. With `δ = 1` the gross return is
the marginal product, `R(K) = α A K^(α-1)`. One household holds all capital and earns `R(K) K`.
Every household earns its wage `ℓ i (1 - α) A K^α`.

* `rgross_one`: with `δ = 1`, `R(K)` is the marginal product.
* `capital_income`: the holder's capital income is `α A K^α`.
* `holder_saves`: the path of Stage 945 is the holder saving the share `β` of capital income,
  `K_{t+1} = β R(K_t) K_t`. This is the log-utility saving rule.
* `holder_euler`: the holder's consumption `(1 - β) R(K_t) K_t` meets the Euler equation
  `c_{t+1} = β R(K_{t+1}) c_t` at every date.
* `cons_split`: holder consumption plus all wages equals the planner's consumption `c_t`.
* `decentralised`: with the budgets of Stage 943, total household consumption at every date is
  `c_t`. So the split economy and the planner use the same resources along the whole path.

**Not claimed here.** That the other households are right not to save along the path. Stage 950
shows this fails when capital starts low.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace TransitionWages
open DepreciationGolden ModifiedGoldenRule WageGrant TransitionPath TransitionEuler PathResources

theorem rgross_one (α A K : ℝ) : rgross α A 1 K = mpk α A K := by
  unfold rgross; ring

theorem capital_income (α A K : ℝ) (hK : 0 < K) : mpk α A K * K = α * A * K ^ α := by
  unfold mpk
  rw [Real.rpow_sub_one hK.ne']
  field_simp

theorem holder_saves (α A β K0 : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0)
    (t : ℕ) :
    kpath α A β K0 (t + 1) = β * (mpk α A (kpath α A β K0 t) * kpath α A β K0 t) := by
  rw [capital_income α A _ (path_pos α A β K0 hα hA hβ hK0 t)]
  show α * A * β * kpath α A β K0 t ^ α = _
  ring

theorem holder_euler (α A β K0 : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0)
    (t : ℕ) :
    (1 - β) * (mpk α A (kpath α A β K0 (t + 1)) * kpath α A β K0 (t + 1)) =
      β * mpk α A (kpath α A β K0 (t + 1)) *
        ((1 - β) * (mpk α A (kpath α A β K0 t) * kpath α A β K0 t)) := by
  rw [holder_saves α A β K0 hα hA hβ hK0 t]
  ring

theorem cons_split (α A β K0 : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0)
    (t : ℕ) :
    (1 - β) * (mpk α A (kpath α A β K0 t) * kpath α A β K0 t) + wage α A (kpath α A β K0 t) =
      cpath α A β K0 t := by
  rw [capital_income α A _ (path_pos α A β K0 hα hA hβ hK0 t)]
  unfold wage cpath
  ring

theorem decentralised {I : Type*} [Fintype I] [DecidableEq I] (α A β K0 : ℝ) (ℓ : I → ℝ)
    (i0 : I) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0) (hℓ : ∑ i, ℓ i = 1)
    (t : ℕ) :
    ∑ i, consumption α A 1 ℓ (fun i => if i = i0 then kpath α A β K0 t else 0)
      (fun i => if i = i0 then kpath α A β K0 (t + 1) else 0) i = cpath α A β K0 t := by
  have hs : ∀ s, ∑ i, (if i = i0 then kpath α A β K0 s else 0) = kpath α A β K0 s := fun s => by
    rw [sum_ite_eq' univ i0]; simp
  have hK : 0 < ∑ j, (if j = i0 then kpath α A β K0 t else 0) := by
    rw [hs t]; exact path_pos α A β K0 hα hA hβ hK0 t
  have h := accumulation α A 1 ℓ (fun i => if i = i0 then kpath α A β K0 t else 0)
    (fun i => if i = i0 then kpath α A β K0 (t + 1) else 0) hK hℓ
  rw [hs t, hs (t + 1)] at h
  have hr := TransitionEuler.resources α A β K0 t
  linarith

end TransitionWages

#print axioms TransitionWages.rgross_one
#print axioms TransitionWages.capital_income
#print axioms TransitionWages.holder_saves
#print axioms TransitionWages.holder_euler
#print axioms TransitionWages.cons_split
#print axioms TransitionWages.decentralised
