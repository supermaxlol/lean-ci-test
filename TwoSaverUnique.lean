/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import TwoSaverSplit

/-!
# The two-saver split is unique (Stage 962)

Continuing Stage 961. Write `D(x) = κ₁ x + κ₂ (1 - x)` and `c = (1 - λ) γ / 2`.

* `fixed_poly`: `g(x) = x` gives `h(x) = (1 + γ) x D(x) - (1 + λγ) κ₁ x - c D(x) = 0`.
* `unique`: if `κ₁, κ₂ > 0`, `γ > 0` and `λ < 1`, at most one share in `[0, 1]` is a fixed point.

The reason: `h` is a quadratic with `h(0) = -c κ₂ < 0` and `h(1) = c κ₁ > 0`, so it crosses zero
once on `[0, 1]`. Together with Stage 961, the stationary split of two savers exists and is
unique, and the more frugal saver holds more than half.

**Not claimed here.** Convergence of the share path to this split from any start. That is open.
-/

noncomputable section
open Set

namespace TwoSaverUnique
open TwoSaverSplit

theorem fixed_poly (κ₁ κ₂ γ lam x : ℝ) (hγ : 0 < γ) (hD : 0 < κ₁ * x + κ₂ * (1 - x))
    (h : g κ₁ κ₂ γ lam x = x) :
    (1 + γ) * x * (κ₁ * x + κ₂ * (1 - x)) - (1 + lam * γ) * κ₁ * x -
      (1 - lam) * γ / 2 * (κ₁ * x + κ₂ * (1 - x)) = 0 := by
  have hγ1 : (1 + γ) ≠ 0 := by linarith
  have e : g κ₁ κ₂ γ lam x * ((1 + γ) * (κ₁ * x + κ₂ * (1 - x))) =
      (1 + lam * γ) * κ₁ * x + (1 - lam) * γ / 2 * (κ₁ * x + κ₂ * (1 - x)) := by
    unfold g
    field_simp
  rw [h] at e
  linear_combination e

theorem unique (κ₁ κ₂ γ lam x y : ℝ) (h1 : 0 < κ₁) (h2 : 0 < κ₂) (hγ : 0 < γ) (hl1 : lam < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hfx : g κ₁ κ₂ γ lam x = x)
    (hfy : g κ₁ κ₂ γ lam y = y) : x = y := by
  have hDx : 0 < κ₁ * x + κ₂ * (1 - x) := by
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0]; ring_nf; exact h2
    · have := mul_nonneg h2.le (sub_nonneg.2 hx.2)
      nlinarith [mul_pos h1 h0]
  have hDy : 0 < κ₁ * y + κ₂ * (1 - y) := by
    rcases hy.1.eq_or_lt with h0 | h0
    · rw [← h0]; ring_nf; exact h2
    · have := mul_nonneg h2.le (sub_nonneg.2 hy.2)
      nlinarith [mul_pos h1 h0]
  have px := fixed_poly κ₁ κ₂ γ lam x hγ hDx hfx
  have py := fixed_poly κ₁ κ₂ γ lam y hγ hDy hfy
  set c := (1 - lam) * γ / 2 with hc
  have hc0 : 0 < c := by rw [hc]; nlinarith
  set a := (1 + γ) * (κ₁ - κ₂) with ha
  set b := (1 + γ) * κ₂ - (1 + lam * γ) * κ₁ - c * (κ₁ - κ₂) with hb
  have qx : a * x ^ 2 + b * x - c * κ₂ = 0 := by rw [ha, hb]; linear_combination px
  have qy : a * y ^ 2 + b * y - c * κ₂ = 0 := by rw [ha, hb]; linear_combination py
  have h1c : a + b - c * κ₂ = c * κ₁ := by rw [ha, hb, hc]; ring
  by_contra hne
  have hs : a * (x + y) + b = 0 := by
    have e : (x - y) * (a * (x + y) + b) = 0 := by linear_combination qx - qy
    rcases mul_eq_zero.1 e with h | h
    · exact absurd (sub_eq_zero.1 h) hne
    · exact h
  have he : a * x * y = -(c * κ₂) := by linear_combination x * hs - qx
  have hone : a * ((1 - x) * (1 - y)) = c * κ₁ := by linear_combination h1c - hs + he
  have hxy : 0 ≤ x * y := mul_nonneg hx.1 hy.1
  have hneg : a < 0 := by
    by_contra hnn'
    have hnn := not_lt.1 hnn'
    have : 0 ≤ a * x * y := by rw [mul_assoc]; exact mul_nonneg hnn hxy
    nlinarith [mul_pos hc0 h2]
  have hpp : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (by linarith [hx.2]) (by linarith [hy.2])
  have : a * ((1 - x) * (1 - y)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hpp
  nlinarith [mul_pos hc0 h1]

end TwoSaverUnique

#print axioms TwoSaverUnique.fixed_poly
#print axioms TwoSaverUnique.unique
