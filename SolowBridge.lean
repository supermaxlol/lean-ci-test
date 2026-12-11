/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import SolowConverge
import TransitionPath

/-!
# The optimal path is a fixed-share path (Stage 959)

Stage 945 solved the optimal path when capital wears out fully (`δ = 1`). Stages 951 and 952 studied
paths that invest a fixed share `s` of output. The two meet here.

* `step_eq`: with `δ = 1` and `s = αβ`, one step of the fixed-share rule is one step of the optimal
  path.
* `path_eq`: the two paths agree at every date.
* `rest_eq`: their rest stocks agree, `K_s = K*`.

So the optimal path of Stage 945 invests the share `αβ` of output at every date, and Stage 952's
convergence covers it as a special case.

**Not claimed here.** That a fixed share is optimal when `δ < 1`. It is not, in general.
-/

noncomputable section

namespace SolowBridge
open SolowStep SolowConverge TransitionPath DepreciationGolden

theorem step_eq (α A β K : ℝ) : fs α A 1 (α * β) K = α * A * β * K ^ α := by
  unfold fs
  ring

theorem path_eq (α A β K0 : ℝ) (t : ℕ) : sp α A 1 (α * β) K0 t = kpath α A β K0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show fs α A 1 (α * β) (sp α A 1 (α * β) K0 t) = α * A * β * kpath α A β K0 t ^ α
    rw [ih, step_eq]

theorem rest_eq (α A β : ℝ) : kss α A 1 (α * β) = kstar_d α A β 1 := by
  unfold kss kstar_d
  rw [one_div]
  congr 1
  ring

end SolowBridge

#print axioms SolowBridge.step_eq
#print axioms SolowBridge.path_eq
#print axioms SolowBridge.rest_eq
