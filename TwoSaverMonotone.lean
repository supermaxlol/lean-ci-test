/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TwoSaverSplit

/-!
# The two-saver share map is increasing and keeps shares in `[0, 1]` (Stage 963)

The share map `g` of Stage 961, with `κ₁, κ₂ > 0`, `γ ≥ 0` and `0 ≤ λ ≤ 1`.

* `ratio_mono`: the saving-weighted share `κ₁ x / (κ₁ x + κ₂ (1 - x))` is increasing on `[0, 1]`.
* `g_mono`: `g` is increasing on `[0, 1]`.
* `g_mem`: `g` maps `[0, 1]` into `[0, 1]`.
* `g_cont`: `g` is continuous at every point of `[0, 1]`.
* `path_mem`, `path_up`, `path_down`: the share path `x_{t+1} = g(x_t)` stays in `[0, 1]`. It is
  increasing if its first step goes up, and decreasing if its first step goes down.

**Not claimed here.** The limit. That is Stage 964.
-/

noncomputable section
open Set

namespace TwoSaverMonotone
open TwoSaverSplit

def gpath (κ₁ κ₂ γ lam x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | t + 1 => g κ₁ κ₂ γ lam (gpath κ₁ κ₂ γ lam x0 t)

variable {κ₁ κ₂ γ lam : ℝ}

theorem D_pos (h1 : 0 < κ₁) (h2 : 0 < κ₂) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < κ₁ * x + κ₂ * (1 - x) := by
  rcases hx.1.eq_or_lt with h0 | h0
  · rw [← h0]; ring_nf; exact h2
  · have := mul_nonneg h2.le (sub_nonneg.2 hx.2)
    nlinarith [mul_pos h1 h0]

theorem ratio_mono (h1 : 0 < κ₁) (h2 : 0 < κ₂) (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    κ₁ * x / (κ₁ * x + κ₂ * (1 - x)) ≤ κ₁ * y / (κ₁ * y + κ₂ * (1 - y)) := by
  rw [div_le_div_iff₀ (D_pos h1 h2 x hx) (D_pos h1 h2 y hy)]
  have e : κ₁ * y * (κ₁ * x + κ₂ * (1 - x)) - κ₁ * x * (κ₁ * y + κ₂ * (1 - y)) =
      κ₁ * κ₂ * (y - x) := by ring
  nlinarith [mul_nonneg (mul_pos h1 h2).le (sub_nonneg.2 hxy)]

theorem g_mono (h1 : 0 < κ₁) (h2 : 0 < κ₂) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (x y : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hxy : x ≤ y) :
    g κ₁ κ₂ γ lam x ≤ g κ₁ κ₂ γ lam y := by
  unfold g
  apply div_le_div_of_nonneg_right _ (by linarith)
  have := mul_le_mul_of_nonneg_left (ratio_mono h1 h2 x y hx hy hxy)
    (by positivity : (0 : ℝ) ≤ 1 + lam * γ)
  linarith

theorem g_mem (h1 : 0 < κ₁) (h2 : 0 < κ₂) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : g κ₁ κ₂ γ lam x ∈ Icc (0 : ℝ) 1 := by
  have hD := D_pos h1 h2 x hx
  have hr0 : 0 ≤ κ₁ * x / (κ₁ * x + κ₂ * (1 - x)) :=
    div_nonneg (mul_nonneg h1.le hx.1) hD.le
  have hr1 : κ₁ * x / (κ₁ * x + κ₂ * (1 - x)) ≤ 1 := by
    rw [div_le_one hD]
    nlinarith [mul_nonneg h2.le (sub_nonneg.2 hx.2)]
  have hlγ : 0 ≤ 1 + lam * γ := by positivity
  have hcγ : 0 ≤ (1 - lam) * γ / 2 := by
    have := mul_nonneg (sub_nonneg.2 hl1) hγ
    linarith
  have hγ1 : (0 : ℝ) < 1 + γ := by linarith
  unfold g
  refine ⟨div_nonneg (by positivity) hγ1.le, ?_⟩
  rw [div_le_one hγ1]
  have := mul_le_mul_of_nonneg_left hr1 hlγ
  nlinarith [mul_nonneg (sub_nonneg.2 hl1) hγ]

theorem g_cont (h1 : 0 < κ₁) (h2 : 0 < κ₂) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (g κ₁ κ₂ γ lam) x := by
  have hD := D_pos h1 h2 x hx
  have hr : ContinuousAt (fun y => κ₁ * y / (κ₁ * y + κ₂ * (1 - y))) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hD.ne'
  show ContinuousAt (fun y => ((1 + lam * γ) * (κ₁ * y / (κ₁ * y + κ₂ * (1 - y))) +
    (1 - lam) * γ / 2) / (1 + γ)) x
  exact ((continuousAt_const.mul hr).add continuousAt_const).div_const _

theorem path_mem (h1 : 0 < κ₁) (h2 : 0 < κ₂) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (x0 : ℝ) (hx0 : x0 ∈ Icc (0 : ℝ) 1) (t : ℕ) : gpath κ₁ κ₂ γ lam x0 t ∈ Icc (0 : ℝ) 1 := by
  induction t with
  | zero => exact hx0
  | succ t ih => exact g_mem h1 h2 hγ hl0 hl1 _ ih

theorem path_up (h1 : 0 < κ₁) (h2 : 0 < κ₂) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (x0 : ℝ) (hx0 : x0 ∈ Icc (0 : ℝ) 1) (hup : x0 ≤ g κ₁ κ₂ γ lam x0) :
    Monotone (gpath κ₁ κ₂ γ lam x0) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t with
  | zero => exact hup
  | succ t ih =>
    exact g_mono h1 h2 hγ hl0 _ _ (path_mem h1 h2 hγ hl0 hl1 x0 hx0 t)
      (path_mem h1 h2 hγ hl0 hl1 x0 hx0 (t + 1)) ih

theorem path_down (h1 : 0 < κ₁) (h2 : 0 < κ₂) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (x0 : ℝ) (hx0 : x0 ∈ Icc (0 : ℝ) 1) (hdn : g κ₁ κ₂ γ lam x0 ≤ x0) :
    Antitone (gpath κ₁ κ₂ γ lam x0) := by
  apply antitone_nat_of_succ_le
  intro t
  induction t with
  | zero => exact hdn
  | succ t ih =>
    exact g_mono h1 h2 hγ hl0 _ _ (path_mem h1 h2 hγ hl0 hl1 x0 hx0 (t + 1))
      (path_mem h1 h2 hγ hl0 hl1 x0 hx0 t) ih

end TwoSaverMonotone

#print axioms TwoSaverMonotone.D_pos
#print axioms TwoSaverMonotone.ratio_mono
#print axioms TwoSaverMonotone.g_mono
#print axioms TwoSaverMonotone.g_mem
#print axioms TwoSaverMonotone.g_cont
#print axioms TwoSaverMonotone.path_mem
#print axioms TwoSaverMonotone.path_up
#print axioms TwoSaverMonotone.path_down
