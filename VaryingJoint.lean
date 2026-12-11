/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EqualPatienceN
import VaryingIssueConvergence

/-!
# Saving plus a changing issuance rule (Stage 905)

Stage 898 let `λ_k` change every date, but without saving. Stage 893 had saving with a fixed
`λ`. Here we combine them: the joint path with a changing rule.

* `jointPathV_simplex`: the path stays a share distribution.
* `equal_patience_plan`: with equal patience the joint path is exactly the Stage 898 path.
* `equal_patience_converges`: so with equal patience, any rule kept below `λ̄ < 1` reaches
  equal shares.
* `jointPathV_floor`: with any patience, each date's grant gives every household at least
  `(1 - λ_t)γ / n / (1 + γ)`.

**Not claimed.** Convergence with unequal patience.
-/

noncomputable section

open scoped BigOperators
open Finset Filter Topology

namespace VaryingJoint

open VotedOwnership GrantSaving ForwardVoting

variable {I : Type*} [Fintype I]

/-- The joint path when the pro-rata fraction is `lam t` at date `t`. -/
def jointPathV (γ : ℝ) (lam : ℕ → ℝ) (β s0 : I → ℝ) : ℕ → I → ℝ
  | 0 => s0
  | t + 1 => jointStep γ (lam t) β (jointPathV γ lam β s0 t)

theorem jointPathV_simplex [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (hβ : ∀ j, 0 < β j) (hs0 : Simplex s0)
    (t : ℕ) : Simplex (jointPathV γ lam β s0 t) := by
  induction t with
  | zero => exact hs0
  | succ t ih => exact jointStep_simplex γ (lam t) β _ hγ (hl0 t) (hl1 t) hβ ih

theorem equal_patience_plan [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (c : ℝ) (s0 : I → ℝ)
    (hγ : 0 ≤ γ) (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (hc : 0 < c) (hs0 : Simplex s0)
    (t : ℕ) : jointPathV γ lam (fun _ => c) s0 t = planPath γ lam s0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show jointStep γ (lam t) (fun _ => c) (jointPathV γ lam (fun _ => c) s0 t)
      = issue γ (lam t) (planPath γ lam s0 t)
    rw [EqualPatienceN.joint_equal γ (lam t) c hc _
      (jointPathV_simplex γ lam _ s0 hγ hl0 hl1 (fun _ => hc) hs0 t).2, ih]

theorem equal_patience_converges [Nonempty I] (γ hi : ℝ) (lam : ℕ → ℝ) (c : ℝ) (s0 : I → ℝ)
    (hγ : 0 < γ) (hl0 : ∀ k, 0 ≤ lam k) (hhi : ∀ k, lam k ≤ hi) (hhi1 : hi < 1) (hc : 0 < c)
    (hs0 : Simplex s0) (i : I) :
    Tendsto (fun t => jointPathV γ lam (fun _ => c) s0 t i) atTop
      (𝓝 (1 / (Fintype.card I : ℝ))) := by
  have hl1 : ∀ k, lam k ≤ 1 := fun k => le_trans (hhi k) hhi1.le
  have e : (fun t => jointPathV γ lam (fun _ => c) s0 t i) = fun t => planPath γ lam s0 t i :=
    funext fun t => by rw [equal_patience_plan γ lam c s0 hγ.le hl0 hl1 hc hs0 t]
  rw [e]
  exact VaryingIssueConvergence.varying_converges γ hi lam s0 hγ hl0 hhi hhi1 i

theorem jointPathV_floor [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (hβ : ∀ j, 0 < β j) (hs0 : Simplex s0)
    (t : ℕ) (i : I) :
    (1 - lam t) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ jointPathV γ lam β s0 (t + 1) i :=
  equal_part_floor γ (lam t) _ hγ (hl0 t)
    (patienceStep_simplex β _ hβ (jointPathV_simplex γ lam β s0 hγ hl0 hl1 hβ hs0 t)).1 i

end VaryingJoint

end

#print axioms VaryingJoint.jointPathV_simplex
#print axioms VaryingJoint.equal_patience_plan
#print axioms VaryingJoint.equal_patience_converges
#print axioms VaryingJoint.jointPathV_floor
