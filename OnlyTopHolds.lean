/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryHolder

/-!
# Only the most patient hold capital (Stage 924)

Stage 908 showed that the most patient household holding all capital is a stationary state.
Here the converse: in any stationary state where every plan passes Stage 907's test, a household
that is strictly less patient than `1 / R` holds no capital.

* `impatient_saves_nothing`: let a plan `b` pass the test (Euler inequality everywhere, equality
  where it saves). If consumption is the same at `t` and `t + 1` and `β R < 1`, then `b t = 0`.
* `holders_are_top`: in a stationary allocation where each household's plan passes the test with
  constant consumption, every household with positive holdings has `β_i R = 1`.
* `several_savers_tied`: two households holding capital in such a state have the same patience.

So several savers can coexist in a stationary state only when they tie at the top (Stage 919).

**Not claimed here.** States that are not stationary, and convergence to a stationary state.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace OnlyTopHolds
open ConstrainedEuler StationaryHolder

/-- **A strictly impatient household with flat consumption saves nothing.** -/
theorem impatient_saves_nothing (β R W0 : ℝ) (g b : ℕ → ℝ) (t : ℕ) (hb : 0 ≤ b t)
    (hc : 0 < cons R W0 g b t) (hflat : cons R W0 g b (t + 1) = cons R W0 g b t)
    (hslack : 0 < b t → β * R / cons R W0 g b (t + 1) = 1 / cons R W0 g b t)
    (hlt : β * R < 1) : b t = 0 := by
  rcases hb.lt_or_eq with h | h
  · have h1 := hslack h
    rw [hflat] at h1
    have := stationary_forces_rate β R _ hc h1
    linarith
  · exact h.symm

/-- **Holders of capital in a stationary state are exactly at `β R = 1`.** -/
theorem holders_are_top {I : Type*} (β : I → ℝ) (R : ℝ) (W0 : I → ℝ) (g b : I → ℕ → ℝ)
    (hle : ∀ i, β i * R ≤ 1) (hb : ∀ i t, 0 ≤ b i t)
    (hc : ∀ i t, 0 < cons R (W0 i) (g i) (b i) t)
    (hflat : ∀ i t, cons R (W0 i) (g i) (b i) (t + 1) = cons R (W0 i) (g i) (b i) t)
    (hslack : ∀ i t, 0 < b i t →
      β i * R / cons R (W0 i) (g i) (b i) (t + 1) = 1 / cons R (W0 i) (g i) (b i) t)
    (i : I) (t : ℕ) (hpos : 0 < b i t) : β i * R = 1 := by
  rcases (hle i).lt_or_eq with h | h
  · have := impatient_saves_nothing (β i) R (W0 i) (g i) (b i) t (hb i t) (hc i t) (hflat i t)
      (hslack i t) h
    linarith
  · exact h

/-- **Two holders of capital tie in patience.** -/
theorem several_savers_tied {I : Type*} (β : I → ℝ) (R : ℝ) (W0 : I → ℝ) (g b : I → ℕ → ℝ)
    (hle : ∀ i, β i * R ≤ 1) (hb : ∀ i t, 0 ≤ b i t)
    (hc : ∀ i t, 0 < cons R (W0 i) (g i) (b i) t)
    (hflat : ∀ i t, cons R (W0 i) (g i) (b i) (t + 1) = cons R (W0 i) (g i) (b i) t)
    (hslack : ∀ i t, 0 < b i t →
      β i * R / cons R (W0 i) (g i) (b i) (t + 1) = 1 / cons R (W0 i) (g i) (b i) t)
    (i j : I) (t s : ℕ) (hi : 0 < b i t) (hj : 0 < b j s) : β i = β j := by
  have h1 := holders_are_top β R W0 g b hle hb hc hflat hslack i t hi
  have h2 := holders_are_top β R W0 g b hle hb hc hflat hslack j s hj
  have hR : R ≠ 0 := by
    rintro rfl
    simp at h1
  have := h1.trans h2.symm
  exact mul_right_cancel₀ hR this

end OnlyTopHolds

#print axioms OnlyTopHolds.impatient_saves_nothing
#print axioms OnlyTopHolds.holders_are_top
#print axioms OnlyTopHolds.several_savers_tied
