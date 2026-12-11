/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TransitionPath
import ModifiedGoldenRule

/-!
# Off the stationary state, workers want to save (Stage 950)

In the stationary state a less patient household is right to consume its wage, because
`β_i R ≤ 1` (Stage 907). Along a transition the return moves. This stage shows the condition can
fail.

* `mpk_large`: if `K^(1-α) < b α A`, then `b · α A K^(α-1) > 1`.
* `reach`: any positive stock `x` is reached at date one, from `K_0 = (x / (α A β))^(1/α)`.
* `workers_save`: for every patience `b > 0` there is a starting stock `K_0 > 0` with
  `b · R(K_1) > 1`, where `R` is the date-one marginal product on the path of Stage 945.

So when capital starts low enough, the return is high enough that even an impatient household
fails the no-saving condition `b R ≤ 1`. The hand-to-mouth worker of the stationary state is not
an equilibrium choice along every transition. Ownership would spread during the transition.

**Not claimed here.** The equilibrium transition with several saving households. That is open.
-/

noncomputable section
open Filter Topology

namespace TransitionWorkersSave
open DepreciationGolden ModifiedGoldenRule TransitionPath

theorem mpk_large (α A b K : ℝ) (hα : 0 < α) (hA : 0 < A) (hb : 0 < b) (hK : 0 < K)
    (hsmall : K ^ (1 - α) < b * α * A) : 1 < b * mpk α A K := by
  have hp := Real.rpow_pos_of_pos hK (1 - α)
  have e : K ^ (α - 1) = (K ^ (1 - α))⁻¹ := by
    rw [← Real.rpow_neg hK.le]; congr 1; ring
  unfold mpk
  rw [e]
  have : b * (α * A * (K ^ (1 - α))⁻¹) = b * α * A / K ^ (1 - α) := by
    field_simp
  rw [this, one_lt_div hp]
  exact hsmall

theorem reach (α A β x : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hx : 0 < x) :
    kpath α A β ((x / (α * A * β)) ^ α⁻¹) 1 = x := by
  have hc : 0 < α * A * β := mul_pos (mul_pos hα hA) hβ
  show α * A * β * ((x / (α * A * β)) ^ α⁻¹) ^ α = x
  rw [Real.rpow_inv_rpow (div_pos hx hc).le hα.ne']
  field_simp

theorem workers_save (α A β b : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hb : 0 < b) :
    ∃ K0 : ℝ, 0 < K0 ∧ 1 < b * mpk α A (kpath α A β K0 1) := by
  have hc : 0 < α * A * β := mul_pos (mul_pos hα hA) hβ
  have hq : 0 < b * α * A / 2 := by positivity
  set x := (b * α * A / 2) ^ (1 - α)⁻¹ with hxdef
  have hx : 0 < x := Real.rpow_pos_of_pos hq _
  refine ⟨(x / (α * A * β)) ^ α⁻¹, Real.rpow_pos_of_pos (div_pos hx hc) _, ?_⟩
  rw [reach α A β x hα hA hβ hx]
  apply mpk_large α A b x hα hA hb hx
  have h1 : (1 - α) ≠ 0 := by linarith
  rw [hxdef, Real.rpow_inv_rpow hq.le h1]
  linarith

end TransitionWorkersSave

#print axioms TransitionWorkersSave.mpk_large
#print axioms TransitionWorkersSave.reach
#print axioms TransitionWorkersSave.workers_save
