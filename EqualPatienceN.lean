/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import GrantSaving

/-!
# Any number of households with equal patience: one resting point, reached geometrically
(Stage 893)

Stage 885 proved a resting share distribution exists for any number of households. Stage 888
proved uniqueness and convergence for two. Here we prove both for any number of households
with equal patience, with the exact rate.

* `patience_equal`: with equal patience the saving step leaves shares unchanged.
* `jointPath_dev`: `s_t(i) - 1/n = ρ^t (s₀(i) - 1/n)`, exactly, with `ρ = (1 + λγ)/(1 + γ)`.
* `stationary_unique`: if `γ > 0` and `λ < 1`, the only resting distribution is equal shares.
* `uniform_stationary`: equal shares do rest.
* `jointPath_converges`: from every start every share converges to `1/n`.

**Not claimed.** Unequal patience with three or more households.
-/

noncomputable section

open scoped BigOperators
open Filter Topology Finset

namespace EqualPatienceN

open VotedOwnership GrantSaving

variable {I : Type*} [Fintype I]

theorem patience_equal (c : ℝ) (hc : 0 < c) (s : I → ℝ) (hs : ∑ j, s j = 1) :
    patienceStep (fun _ => c) s = s := by
  funext i
  unfold patienceStep
  rw [← mul_sum, hs, mul_one, mul_div_cancel_left₀ _ hc.ne']

theorem joint_equal (γ lam c : ℝ) (hc : 0 < c) (s : I → ℝ) (hs : ∑ j, s j = 1) :
    jointStep γ lam (fun _ => c) s = issue γ lam s := by
  unfold jointStep
  rw [patience_equal c hc s hs]

theorem rho_lt_one (γ lam : ℝ) (hγ : 0 < γ) (hl1 : lam < 1) : rho γ lam < 1 := by
  unfold rho
  rw [div_lt_one (by linarith)]
  nlinarith

/-- **Exact share path.** -/
theorem jointPath_dev [Nonempty I] (γ lam c : ℝ) (s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hc : 0 < c) (hs0 : Simplex s0) (i : I) (t : ℕ) :
    jointPath γ lam (fun _ => c) s0 t i - 1 / (Fintype.card I : ℝ)
      = rho γ lam ^ t * (s0 i - 1 / (Fintype.card I : ℝ)) := by
  induction t with
  | zero => simp [jointPath]
  | succ t ih =>
    have hs := jointPath_simplex γ lam (fun _ => c) s0 hγ hl0 hl1 (fun _ => hc) hs0 t
    show jointStep γ lam (fun _ => c) (jointPath γ lam (fun _ => c) s0 t) i - _ = _
    rw [joint_equal γ lam c hc _ hs.2, issue_dev γ lam _ i hγ, ih, pow_succ]
    ring

/-- **Equal shares are the only resting distribution.** -/
theorem stationary_unique [Nonempty I] (γ lam c : ℝ) (hγ : 0 < γ) (hl1 : lam < 1)
    (hc : 0 < c) (s : I → ℝ) (hs : Simplex s) (hfix : jointStep γ lam (fun _ => c) s = s)
    (i : I) : s i = 1 / (Fintype.card I : ℝ) := by
  have e := issue_dev γ lam s i hγ.le
  rw [← joint_equal γ lam c hc s hs.2, hfix] at e
  have hr := rho_lt_one γ lam hγ hl1
  have : (1 - rho γ lam) * (s i - 1 / (Fintype.card I : ℝ)) = 0 := by linear_combination e
  have := (mul_eq_zero.1 this).resolve_left (by linarith)
  linarith

theorem uniform_stationary [Nonempty I] (γ lam c : ℝ) (hγ : 0 ≤ γ) (hc : 0 < c) :
    jointStep γ lam (fun _ => c) (fun _ : I => 1 / (Fintype.card I : ℝ))
      = fun _ => 1 / (Fintype.card I : ℝ) := by
  have hn := card_pos_real (I := I)
  have hsum : ∑ _j : I, 1 / (Fintype.card I : ℝ) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [joint_equal γ lam c hc _ hsum]
  funext i
  have e := issue_dev γ lam (fun _ : I => 1 / (Fintype.card I : ℝ)) i hγ
  simp only [sub_self, mul_zero] at e
  linarith

/-- **Every share converges to the equal share.** -/
theorem jointPath_converges [Nonempty I] (γ lam c : ℝ) (s0 : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hc : 0 < c) (hs0 : Simplex s0) (i : I) :
    Tendsto (fun t => jointPath γ lam (fun _ => c) s0 t i) atTop
      (𝓝 (1 / (Fintype.card I : ℝ))) := by
  have hr0 := (rho_pos γ lam hγ.le hl0).le
  have hr1 := rho_lt_one γ lam hγ hl1
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const
    (s0 i - 1 / (Fintype.card I : ℝ))
  rw [zero_mul] at h
  have h2 := h.add_const (1 / (Fintype.card I : ℝ))
  rw [zero_add] at h2
  refine h2.congr fun t => ?_
  have := jointPath_dev γ lam c s0 hγ.le hl0 hl1.le hc hs0 i t
  linarith

end EqualPatienceN

end

#print axioms EqualPatienceN.patience_equal
#print axioms EqualPatienceN.joint_equal
#print axioms EqualPatienceN.rho_lt_one
#print axioms EqualPatienceN.jointPath_dev
#print axioms EqualPatienceN.stationary_unique
#print axioms EqualPatienceN.uniform_stationary
#print axioms EqualPatienceN.jointPath_converges
