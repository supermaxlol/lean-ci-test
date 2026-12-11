/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedShares

/-!
# Two savers, unequal fractions, an equal part of issuance: a stationary split (Stage 961)

Stage 956 left open the case of unequal saving fractions when part of new issuance is shared
equally (`λ < 1`). Here there are two households. Household 1 saves the fraction `κ₁`, household 2
saves `κ₂`, with `0 < κ₂ ≤ κ₁`. The share of household 1 moves by the map `g` below.

* `step_fin2`: `g` is exactly the share step of Stage 909 for two households.
* `exists_split`: if `γ > 0` and `λ < 1`, `g` has a fixed point `x` with `1/2 ≤ x < 1`.
* `exists_split_strict`: if also `κ₂ < κ₁`, the fixed point has `1/2 < x < 1`.

So the more frugal saver holds more than half but not everything. The equal part of issuance stops
the takeover that Stage 956 found for `λ = 1`.

**Not claimed here.** Uniqueness of the split (Stage 962) and convergence to it from any start.
-/

noncomputable section
open Set

namespace TwoSaverSplit
open VotedOwnership ConstrainedShares

def g (κ₁ κ₂ γ lam x : ℝ) : ℝ :=
  ((1 + lam * γ) * (κ₁ * x / (κ₁ * x + κ₂ * (1 - x))) + (1 - lam) * γ / 2) / (1 + γ)

theorem step_fin2 (γ lam : ℝ) (κ s : Fin 2 → ℝ) (hs : s 1 = 1 - s 0) :
    stepK γ lam κ s 0 = g (κ 0) (κ 1) γ lam (s 0) := by
  simp only [stepK, issue, saveStep, Fin.sum_univ_two, Fintype.card_fin, g]
  rw [hs]
  push_cast
  ring

theorem exists_split (κ₁ κ₂ γ lam : ℝ) (h2 : 0 < κ₂) (h21 : κ₂ ≤ κ₁) (hγ : 0 < γ)
    (hl1 : lam < 1) (hl0 : 0 ≤ lam) :
    ∃ x ∈ Icc (1 / 2 : ℝ) 1, x < 1 ∧ g κ₁ κ₂ γ lam x = x := by
  have h1 : 0 < κ₁ := lt_of_lt_of_le h2 h21
  have hD : ∀ x ∈ Icc (1 / 2 : ℝ) 1, 0 < κ₁ * x + κ₂ * (1 - x) := fun x hx => by
    nlinarith [hx.1, hx.2]
  have hr : ContinuousOn (fun x => κ₁ * x / (κ₁ * x + κ₂ * (1 - x))) (Icc (1 / 2 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => (hD x hx).ne')
  have hc : ContinuousOn (fun x => g κ₁ κ₂ γ lam x - x) (Icc (1 / 2 : ℝ) 1) := by
    unfold g
    exact ((((continuousOn_const.mul hr).add continuousOn_const).div_const _).sub continuousOn_id)
  have hγ1 : (0 : ℝ) < 1 + γ := by linarith
  have fa : 0 ≤ g κ₁ κ₂ γ lam (1 / 2) - 1 / 2 := by
    have hr2 : 1 / 2 ≤ κ₁ * (1 / 2) / (κ₁ * (1 / 2) + κ₂ * (1 - 1 / 2)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hm : (1 + lam * γ) * (1 / 2) ≤
        (1 + lam * γ) * (κ₁ * (1 / 2) / (κ₁ * (1 / 2) + κ₂ * (1 - 1 / 2))) :=
      mul_le_mul_of_nonneg_left hr2 (by positivity)
    unfold g
    rw [sub_nonneg, le_div_iff₀ hγ1]
    linarith
  have fb : g κ₁ κ₂ γ lam 1 - 1 < 0 := by
    have e : κ₁ * 1 / (κ₁ * 1 + κ₂ * (1 - 1)) = 1 := by
      rw [sub_self, mul_zero, add_zero, mul_one, div_self h1.ne']
    unfold g
    rw [e, sub_neg, div_lt_one hγ1]
    nlinarith
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (by norm_num) hc ⟨fb.le, fa⟩
  refine ⟨x, hx, lt_of_le_of_ne hx.2 ?_, by linarith [hfx]⟩
  rintro rfl
  linarith [hfx]

theorem exists_split_strict (κ₁ κ₂ γ lam : ℝ) (h2 : 0 < κ₂) (h21 : κ₂ < κ₁) (hγ : 0 < γ)
    (hl1 : lam < 1) (hl0 : 0 ≤ lam) :
    ∃ x, 1 / 2 < x ∧ x < 1 ∧ g κ₁ κ₂ γ lam x = x := by
  obtain ⟨x, hx, hx1, hfx⟩ := exists_split κ₁ κ₂ γ lam h2 h21.le hγ hl1 hl0
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hx1, hfx⟩
  intro hx2
  rw [← hx2] at hfx
  have hγ1 : (0 : ℝ) < 1 + γ := by linarith
  have hr2 : 1 / 2 < κ₁ * (1 / 2) / (κ₁ * (1 / 2) + κ₂ * (1 - 1 / 2)) := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have hm : (1 + lam * γ) * (1 / 2) <
      (1 + lam * γ) * (κ₁ * (1 / 2) / (κ₁ * (1 / 2) + κ₂ * (1 - 1 / 2))) :=
    mul_lt_mul_of_pos_left hr2 (by positivity)
  unfold g at hfx
  rw [div_eq_iff hγ1.ne'] at hfx
  linarith

end TwoSaverSplit

#print axioms TwoSaverSplit.step_fin2
#print axioms TwoSaverSplit.exists_split
#print axioms TwoSaverSplit.exists_split_strict
