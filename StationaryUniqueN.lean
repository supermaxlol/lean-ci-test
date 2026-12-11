/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import GrantSaving

/-!
# One resting distribution for any number of households and any patience (Stage 911)

Stage 885 proved that the joint saving-and-issuance path has a resting distribution of shares
(Brouwer). Uniqueness was proved for two households (Stage 888) and for equal patience
(Stage 893). This stage proves it for any number of households with any patience levels, when
issuance has an equal part (`λ < 1`) and is positive (`γ > 0`).

Write `a = 1 + λ γ`, `c = (1 - λ) γ / n` and `B = Σ β_j s_j`.

* `fixed_eq`: a resting distribution satisfies `s_i ((1 + γ) B - a β_i) = c B` for every `i`.
* `fixed_pos`, `denom_pos`: every share is positive and `(1 + γ) B > a β_i`.
* `fixed_secular`: `Σ_i c β_i / ((1 + γ) B - a β_i) = 1`. The left side falls strictly in `B`,
  so this pins down `B`.
* `stationary_unique`: two resting distributions are equal.
* `stationary_formula`: `s_i = c B / ((1 + γ) B - a β_i)`.
* `stationary_patience_order`: a more patient household holds a larger resting share.

With Stage 885's existence, the joint path has exactly one resting distribution of shares, for
any number of households and any patience.

**Not claimed here.** Convergence to it (Stage 912). The unconstrained saving step is used, as in
Stage 885; Stage 909 treats the no-borrowing limit.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace StationaryUniqueN
open VotedOwnership GrantSaving

variable {I : Type*} [Fintype I]

theorem fixed_eq [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hs : Simplex s) (hfix : jointStep γ lam β s = s) (i : I) :
    s i * ((1 + γ) * ∑ j, β j * s j - (1 + lam * γ) * β i) =
      (1 - lam) * γ / (Fintype.card I : ℝ) * ∑ j, β j * s j := by
  have hB := weight_pos β s hβ hs
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have h := congrFun hfix i
  unfold jointStep issue patienceStep at h
  rw [div_eq_iff h1γ.ne'] at h
  have e : (1 + lam * γ) * (β i * s i / ∑ j, β j * s j) =
      (1 + lam * γ) * β i * s i / ∑ j, β j * s j := by ring
  rw [e] at h
  have h2 : (1 + lam * γ) * β i * s i =
      (s i * (1 + γ) - (1 - lam) * γ / (Fintype.card I : ℝ)) * ∑ j, β j * s j :=
    (div_eq_iff hB.ne').1 (by linarith)
  linear_combination (-1 : ℝ) * h2

theorem fixed_pos [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s) (hfix : jointStep γ lam β s = s)
    (i : I) : 0 < s i := by
  have := equal_part_positive γ lam (patienceStep β s) hγ hl0 hl1
    (patienceStep_simplex β s hβ hs).1 i
  rw [← hfix]
  exact this

theorem c_pos [Nonempty I] (γ lam : ℝ) (hγ : 0 < γ) (hl1 : lam < 1) :
    0 < (1 - lam) * γ / (Fintype.card I : ℝ) :=
  div_pos (mul_pos (by linarith) hγ) (card_pos_real (I := I))

theorem denom_pos [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s) (hfix : jointStep γ lam β s = s)
    (i : I) : 0 < (1 + γ) * ∑ j, β j * s j - (1 + lam * γ) * β i := by
  have h := fixed_eq γ lam β s hγ.le hβ hs hfix i
  have hsi := fixed_pos γ lam β s hγ hl0 hl1 hβ hs hfix i
  have hcB := mul_pos (c_pos (I := I) γ lam hγ hl1) (weight_pos β s hβ hs)
  by_contra hD
  have hD := not_lt.1 hD
  nlinarith

theorem stationary_formula [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s)
    (hfix : jointStep γ lam β s = s) (i : I) :
    s i = (1 - lam) * γ / (Fintype.card I : ℝ) * (∑ j, β j * s j) /
      ((1 + γ) * ∑ j, β j * s j - (1 + lam * γ) * β i) :=
  eq_div_of_mul_eq (denom_pos γ lam β s hγ hl0 hl1 hβ hs hfix i).ne'
    (fixed_eq γ lam β s hγ.le hβ hs hfix i)

theorem fixed_secular [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s) (hfix : jointStep γ lam β s = s) :
    ∑ i, (1 - lam) * γ / (Fintype.card I : ℝ) * β i /
      ((1 + γ) * ∑ j, β j * s j - (1 + lam * γ) * β i) = 1 := by
  have hB := weight_pos β s hβ hs
  have hsum : (∑ i, (1 - lam) * γ / (Fintype.card I : ℝ) * β i /
      ((1 + γ) * ∑ j, β j * s j - (1 + lam * γ) * β i)) * ∑ j, β j * s j =
      ∑ j, β j * s j := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [stationary_formula γ lam β s hγ hl0 hl1 hβ hs hfix i]
    ring
  calc _ = (∑ i, (1 - lam) * γ / (Fintype.card I : ℝ) * β i /
        ((1 + γ) * ∑ j, β j * s j - (1 + lam * γ) * β i)) * (∑ j, β j * s j) /
        ∑ j, β j * s j := (mul_div_cancel_right₀ _ hB.ne').symm
    _ = 1 := by rw [hsum, div_self hB.ne']

/-- **The resting distribution is unique, for any number of households and any patience.** -/
theorem stationary_unique [Nonempty I] (γ lam : ℝ) (β s s' : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s) (hs' : Simplex s')
    (hfix : jointStep γ lam β s = s) (hfix' : jointStep γ lam β s' = s') : s = s' := by
  set B := ∑ j, β j * s j with hBdef
  set B' := ∑ j, β j * s' j with hB'def
  have hc := c_pos (I := I) γ lam hγ hl1
  have key : ∀ x y : I → ℝ, Simplex x → Simplex y → jointStep γ lam β x = x →
      jointStep γ lam β y = y → ∑ j, β j * x j < ∑ j, β j * y j → False := by
    intro x y hx hy hfx hfy hlt
    have h1γ : (0 : ℝ) < 1 + γ := by linarith
    have hlt' : ∀ i ∈ (univ : Finset I),
        (1 - lam) * γ / (Fintype.card I : ℝ) * β i /
          ((1 + γ) * ∑ j, β j * y j - (1 + lam * γ) * β i) <
        (1 - lam) * γ / (Fintype.card I : ℝ) * β i /
          ((1 + γ) * ∑ j, β j * x j - (1 + lam * γ) * β i) := fun i _ =>
      div_lt_div_of_pos_left (mul_pos hc (hβ i))
        (denom_pos γ lam β x hγ hl0 hl1 hβ hx hfx i) (by nlinarith)
    have := sum_lt_sum_of_nonempty univ_nonempty hlt'
    rw [fixed_secular γ lam β x hγ hl0 hl1 hβ hx hfx,
      fixed_secular γ lam β y hγ hl0 hl1 hβ hy hfy] at this
    exact lt_irrefl _ this
  have hBB : B = B' := by
    rcases lt_trichotomy B B' with h | h | h
    · exact (key s s' hs hs' hfix hfix' h).elim
    · exact h
    · exact (key s' s hs' hs hfix' hfix h).elim
  funext i
  rw [stationary_formula γ lam β s hγ hl0 hl1 hβ hs hfix i,
    stationary_formula γ lam β s' hγ hl0 hl1 hβ hs' hfix' i]
  rw [← hBdef, ← hB'def, hBB]

/-- **More patient households hold larger resting shares.** -/
theorem stationary_patience_order [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s)
    (hfix : jointStep γ lam β s = s) (i k : I) (hik : β i ≤ β k) : s i ≤ s k := by
  rw [stationary_formula γ lam β s hγ hl0 hl1 hβ hs hfix i,
    stationary_formula γ lam β s hγ hl0 hl1 hβ hs hfix k]
  have ha : 0 ≤ 1 + lam * γ := by nlinarith
  exact div_le_div_of_nonneg_left
    (mul_pos (c_pos (I := I) γ lam hγ hl1) (weight_pos β s hβ hs)).le
    (denom_pos γ lam β s hγ hl0 hl1 hβ hs hfix k) (by nlinarith)

end StationaryUniqueN

#print axioms StationaryUniqueN.fixed_eq
#print axioms StationaryUniqueN.fixed_pos
#print axioms StationaryUniqueN.c_pos
#print axioms StationaryUniqueN.denom_pos
#print axioms StationaryUniqueN.stationary_formula
#print axioms StationaryUniqueN.fixed_secular
#print axioms StationaryUniqueN.stationary_unique
#print axioms StationaryUniqueN.stationary_patience_order
