/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedJointState
import DepreciationWage

/-!
# Production, wages, saving, ownership and reinvestment in one stationary state (Stage 927)

This stage puts the stationary pieces on one statement, with nothing about prices or incomes
supplied from outside. Fix technology `Y = A K^α`, wear `δ ≥ 0` (economically `δ ≤ 1`; see Stage 922), patience `β_i`, and an issuance
rule `(γ, λ)`. Let `i0` be the most patient household.

`closed_loop`: at `K = K*_δ` (Stage 922), with gross return `R = 1 - δ + α A K^(α - 1)` and every
grant equal to the wage share `w(K) / n` (Stage 921),

* every household's plan is optimal under the no-borrowing limit, and the plans hold `K`
  (Stage 908);
* the ownership path built from these saving choices is stationary from date one, from any
  starting distribution in which `i0` holds a positive share; `i0` holds
  `((1 + λ γ) + (1 - λ) γ / n) / (1 + γ)` and every other household holds the floor
  `(1 - λ) γ / n / (1 + γ)` (Stages 909 and 910);
* total consumption is output less replacement, `A K^α - δ K` (Stage 923);
* what is not consumed replaces the worn capital exactly: next date's stock
  `(1 - δ) K + (Y - C)` equals `K`.

So production pays the wages, the wages are the grants, the grants and the return set saving,
saving sets ownership, and the output that is not consumed rebuilds the capital stock. Every
part of the loop is derived inside the model at the stationary state.

Wages and issuance are kept apart: wages are paid from output, issuance only allocates ownership
claims, and neither creates resources. The resource identities above hold at the stationary state.

**Not claimed here.** Resource accounting and convergence on paths that start away from this state, ties at the top patience (Stage 919
and Stage 930), and labour supply chosen by households.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ClosedLoop
open ConstrainedEuler StationaryHolder ConstrainedShares VotedOwnership ConstrainedJointState
  WageGrant DepreciationGolden DepreciationWage

theorem closed_loop {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (α A δ γ lam : ℝ)
    (β s0 : I → ℝ) (i0 : I) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hδ0 : 0 ≤ δ)
    (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (htop : ∀ i, β i ≤ β i0)
    (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hs0 : Simplex s0) (hi0 : 0 < s0 i0) :
    let K := kstar_d α A (β i0) δ
    let R := rgross α A δ K
    let y : I → ℝ := fun _ => wage α A K / (Fintype.card I : ℝ)
    -- households: optimal plans that hold the capital
    (((∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y i0))) ∧
    -- ownership from those choices
    (∀ t, pathK γ lam (fun _ => kappa R K y i0) s0 (t + 1) =
      issue γ lam (fun i => if i = i0 then 1 else 0)) ∧
    issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i0 =
      ((1 + lam * γ) + (1 - lam) * γ / (Fintype.card I : ℝ)) / (1 + γ) ∧
    (∀ i, i ≠ i0 → issue γ lam (fun i => if i = i0 then (1 : ℝ) else 0) i =
      (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ))) ∧
    -- goods: consumption is output less replacement
    (∑ i, ((if i = i0 then (R - 1) * K else 0) + y i) = A * K ^ α - δ * K) ∧
    -- reinvestment: the stock is rebuilt
    (1 - δ) * K + (A * K ^ α - ∑ i, ((if i = i0 then (R - 1) * K else 0) + y i)) = K := by
  intro K R y
  have hK : 0 < K := kstar_d_pos α A (β i0) δ hα hA (hβ i0) hβ1 hδ0
  have hy0 : 0 < wage α A K / (Fintype.card I : ℝ) := share_pos (I := I) α A K hα1 hA hK
  have h0 : β i0 * R = 1 := golden_rule_d α A (β i0) δ hα hα1 hA (hβ i0) hβ1 hδ0
  have hR1 : 1 < R := by
    have := hβ i0
    nlinarith
  have hc : 0 < (R - 1) * K + wage α A K / (Fintype.card I : ℝ) := by
    have := mul_pos (sub_pos.2 hR1) hK
    linarith
  have hres : ∑ i, ((if i = i0 then (R - 1) * K else 0) + y i) = A * K ^ α - δ * K :=
    resources_d α A δ K i0 hK
  refine ⟨constrained_joint_state β R y i0 K γ lam s0 hβ hβ1 h0
    (fun i => others_d α A (β i0) δ (β i) hα hα1 hA (hβ i0) hβ1 hδ0 (htop i))
    (fun _ => hy0) hK hc hγ hl0 hl1 hs0 hi0, hres, ?_⟩
  rw [hres]
  ring

end ClosedLoop

#print axioms ClosedLoop.closed_loop
