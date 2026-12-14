/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ControlInheritance

/-!
# Inheritance and intergenerational distribution (Stage 1086)

**Equal division.** An estate share `x` divided equally among `k` heirs each generation leaves
each heir of generation `n` the share `x / k ^ n`.

* `division_closed`, `division_vanishes`: with `k ≥ 2` a single line's share tends to zero.

**Estate levy.** A levy `τ ∈ (0, 1]` on each estate is shared equally among `N` households, so a
share moves by `x' = (1 - τ) x + τ / N`.

* `levy_closed`: the gap to `1 / N` shrinks by `1 - τ` each generation.
* `levy_converges`: every share converges to `1 / N`.
* `levy_total`: the levy keeps shares summing to one.
* `no_levy_persists` (NEGATIVE): with `τ = 0` shares never move.

**Built on earlier stages.** An estate split among heirs keeps the total (Stage 359,
`estate_split_359`), and a dynasty's share tracks its headcount under equal issuance
(`dynasty_359`).

**Not claimed here.** That a levy is chosen by voters, or its effect on saving.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace Inheritance

def divide (k x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => divide k x n / k

theorem division_closed (k x : ℝ) (n : ℕ) : divide k x n = x / k ^ n := by
  induction n with
  | zero => simp [divide]
  | succ m ih => rw [divide, ih, pow_succ, div_div]

theorem division_vanishes {k : ℝ} (hk : 2 ≤ k) (x : ℝ) :
    Tendsto (divide k x) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => x * (1 / k) ^ n) atTop (𝓝 (x * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by rw [div_lt_one] <;> linarith)).const_mul x
  rw [mul_zero] at h
  exact h.congr fun n => by rw [division_closed, one_div_pow, mul_one_div]

def levy (τ N x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => (1 - τ) * levy τ N x n + τ / N

theorem levy_closed (τ N x : ℝ) (n : ℕ) : levy τ N x n - 1 / N = (1 - τ) ^ n * (x - 1 / N) := by
  induction n with
  | zero => simp [levy]
  | succ m ih =>
    rw [levy, pow_succ]
    have : (1 - τ) * levy τ N x m + τ / N - 1 / N = (1 - τ) * (levy τ N x m - 1 / N) := by ring
    rw [this, ih]; ring

theorem levy_converges {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (N x : ℝ) :
    Tendsto (levy τ N x) atTop (𝓝 (1 / N)) := by
  have hp : Tendsto (fun n : ℕ => (1 - τ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have h2 : Tendsto (fun n : ℕ => (1 - τ) ^ n * (x - 1 / N) + 1 / N) atTop
      (𝓝 (0 * (x - 1 / N) + 1 / N)) := (hp.mul_const _).add_const _
  rw [zero_mul, zero_add] at h2
  exact h2.congr fun n => by have := levy_closed τ N x n; linarith

theorem levy_total {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∑ i, x i = 1) (τ : ℝ)
    (hN : (Fintype.card ι : ℝ) ≠ 0) :
    ∑ i, ((1 - τ) * x i + τ / Fintype.card ι) = 1 := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp; ring

/-- **NEGATIVE.** -/
theorem no_levy_persists (N x : ℝ) (n : ℕ) : levy 0 N x n = x := by
  induction n with
  | zero => rfl
  | succ m ih => rw [levy, ih]; ring

alias estate_split_359 := ControlInheritance.estate_split
alias dynasty_359 := ControlInheritance.dynasty_converges

end Inheritance

#print axioms Inheritance.division_closed
#print axioms Inheritance.division_vanishes
#print axioms Inheritance.levy_closed
#print axioms Inheritance.levy_converges
#print axioms Inheritance.levy_total
#print axioms Inheritance.no_levy_persists
