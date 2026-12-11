/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseySufficient

/-!
# Which way consumption moves along an Euler path (Stage 983)

Setting of Stage 980, with `0 ≤ δ` and `0 < β < 1`.

* `mpk_anti`: the marginal product `α A K^(α-1)` strictly falls as `K` rises.
* `beta_R_gt_iff`: for `K > 0`, `β R(K) > 1` exactly when `K < K*_δ`.
* `beta_R_lt_iff`: `β R(K) < 1` exactly when `K > K*_δ`.
* `cons_rises_iff`: along any path that satisfies the Euler equation with positive consumption,
  consumption rises from `t` to `t+1` exactly when `k_{t+1} < K*_δ`.
* `cons_falls_iff`: and falls exactly when `k_{t+1} > K*_δ`.

So below the patient stock the holder postpones consumption and builds capital; above it, it
consumes more now. This is the direction field of the Ramsey phase diagram.

**Not claimed here.** That an Euler path from a given `K_0` converges to `K*_δ` (the saddle path
is not constructed here).
-/

noncomputable section

namespace EulerDirection
open ModifiedGoldenRule DepreciationGolden RamseySufficient

theorem mpk_anti (α A K1 K2 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hK1 : 0 < K1)
    (h : K1 < K2) : mpk α A K2 < mpk α A K1 := by
  have hK2 : 0 < K2 := hK1.trans h
  have e : ∀ K : ℝ, 0 < K → K ^ (α - 1) = (K ^ (1 - α))⁻¹ := by
    intro K hK
    rw [← Real.rpow_neg hK.le, neg_sub]
  have hp := Real.rpow_lt_rpow hK1.le h (by linarith : (0 : ℝ) < 1 - α)
  have hinv : (K2 ^ (1 - α))⁻¹ < (K1 ^ (1 - α))⁻¹ :=
    (inv_lt_inv₀ (Real.rpow_pos_of_pos hK2 _) (Real.rpow_pos_of_pos hK1 _)).2 hp
  unfold mpk
  rw [e K1 hK1, e K2 hK2]
  exact mul_lt_mul_of_pos_left hinv (mul_pos hα hA)

theorem beta_R_gt_iff (α A β δ K : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hK : 0 < K) :
    1 < β * rgross α A δ K ↔ K < kstar_d α A β δ := by
  have hg := golden_rule_d α A β δ hα hα1 hA hβ hβ1 hδ0
  have hk := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  unfold rgross at hg ⊢
  constructor
  · intro h
    by_contra hge
    rcases (not_lt.1 hge).lt_or_eq with hlt | heq
    · have := mpk_anti α A _ _ hα hα1 hA hk hlt
      nlinarith
    · rw [← heq] at h; linarith
  · intro h
    have := mpk_anti α A _ _ hα hα1 hA hK h
    nlinarith

theorem beta_R_lt_iff (α A β δ K : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hK : 0 < K) :
    β * rgross α A δ K < 1 ↔ kstar_d α A β δ < K := by
  have hg := golden_rule_d α A β δ hα hα1 hA hβ hβ1 hδ0
  have hk := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  unfold rgross at hg ⊢
  constructor
  · intro h
    by_contra hge
    rcases (not_lt.1 hge).lt_or_eq with hlt | heq
    · have := mpk_anti α A _ _ hα hα1 hA hK hlt
      nlinarith
    · rw [← heq] at h; linarith
  · intro h
    have := mpk_anti α A _ _ hα hα1 hA hk h
    nlinarith

theorem cons_rises_iff (α A β δ : ℝ) (kp : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hkp : ∀ t, 0 < kp t)
    (hcp : ∀ t, 0 < cons α A δ kp t)
    (heu : ∀ t, cons α A δ kp (t + 1) = β * rgross α A δ (kp (t + 1)) * cons α A δ kp t)
    (t : ℕ) : cons α A δ kp t < cons α A δ kp (t + 1) ↔ kp (t + 1) < kstar_d α A β δ := by
  rw [heu t, lt_mul_iff_one_lt_left (hcp t)]
  exact beta_R_gt_iff α A β δ _ hα hα1 hA hβ hβ1 hδ0 (hkp _)

theorem cons_falls_iff (α A β δ : ℝ) (kp : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) (hkp : ∀ t, 0 < kp t)
    (hcp : ∀ t, 0 < cons α A δ kp t)
    (heu : ∀ t, cons α A δ kp (t + 1) = β * rgross α A δ (kp (t + 1)) * cons α A δ kp t)
    (t : ℕ) : cons α A δ kp (t + 1) < cons α A δ kp t ↔ kstar_d α A β δ < kp (t + 1) := by
  rw [heu t, mul_lt_iff_lt_one_left (hcp t)]
  exact beta_R_lt_iff α A β δ _ hα hα1 hA hβ hβ1 hδ0 (hkp _)

end EulerDirection

#print axioms EulerDirection.mpk_anti
#print axioms EulerDirection.beta_R_gt_iff
#print axioms EulerDirection.beta_R_lt_iff
#print axioms EulerDirection.cons_rises_iff
#print axioms EulerDirection.cons_falls_iff
