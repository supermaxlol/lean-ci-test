/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# What the issuance rule controls (Stage 933)

In the single-saver state of Stages 909 and 910, each non-saver holds the floor
`f = (1 - λ) γ / n / (1 + γ)` and the saver holds the rest. This stage records how the two
levers of the rule, the pro-rata fraction `λ` and the issuance rate `γ`, move that split.

* `saver_eq`: the saver holds exactly `1 - (n - 1) f`.
* `floor_anti_lam`: a larger pro-rata fraction `λ` gives a strictly smaller floor (`γ > 0`).
* `floor_mono_gamma`: a larger issuance rate `γ` gives a strictly larger floor (`λ < 1`).
* `floor_zero_iff`: the floor is zero exactly when `λ = 1` or `γ = 0` (with `γ ≥ 0`).

So the distribution of ownership at rest is a policy choice inside the rule. The rule does not
change who holds the capital (Stage 908). It changes how much of the ownership the others keep.

**Not claimed here.** Which `(λ, γ)` an economy should choose, or how voting picks it (Stage 882).
-/

noncomputable section

namespace IssuanceLevers

def floor (n γ lam : ℝ) : ℝ := (1 - lam) * γ / n / (1 + γ)

theorem saver_eq (n γ lam : ℝ) (hn : 0 < n) (hγ : 0 ≤ γ) :
    ((1 + lam * γ) + (1 - lam) * γ / n) / (1 + γ) = 1 - (n - 1) * floor n γ lam := by
  have hn' : n ≠ 0 := hn.ne'
  have hg : 1 + γ ≠ 0 := by linarith
  unfold floor
  field_simp
  ring

theorem floor_anti_lam (n γ l1 l2 : ℝ) (hn : 0 < n) (hγ : 0 < γ) (h : l1 < l2) :
    floor n γ l2 < floor n γ l1 := by
  unfold floor
  apply (div_lt_div_iff_of_pos_right (by linarith : (0 : ℝ) < 1 + γ)).2
  apply (div_lt_div_iff_of_pos_right hn).2
  nlinarith

theorem floor_mono_gamma (n g1 g2 lam : ℝ) (hn : 0 < n) (hl : lam < 1) (h0 : 0 ≤ g1)
    (h : g1 < g2) : floor n g1 lam < floor n g2 lam := by
  have e : ∀ g, 0 ≤ g → floor n g lam = (1 - lam) / n * (1 - 1 / (1 + g)) := by
    intro g hg
    have hn' : n ≠ 0 := hn.ne'
    have hg' : 1 + g ≠ 0 := by linarith
    unfold floor
    field_simp
    ring
  rw [e g1 h0, e g2 (by linarith)]
  have hc : 0 < (1 - lam) / n := div_pos (by linarith) hn
  have := div_lt_div_of_pos_left one_pos (by linarith : (0 : ℝ) < 1 + g1)
    (by linarith : 1 + g1 < 1 + g2)
  exact mul_lt_mul_of_pos_left (by linarith) hc

theorem floor_zero_iff (n γ lam : ℝ) (hn : 0 < n) (hγ : 0 ≤ γ) :
    floor n γ lam = 0 ↔ lam = 1 ∨ γ = 0 := by
  have hg : (1 + γ) ≠ 0 := by linarith
  unfold floor
  rw [div_eq_zero_iff, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h.symm
    · exact Or.inr h
    · exact absurd h hn.ne'
    · exact absurd h hg
  · rintro (h | h)
    · exact Or.inl (Or.inl (Or.inl h.symm))
    · exact Or.inl (Or.inl (Or.inr h))

end IssuanceLevers

#print axioms IssuanceLevers.saver_eq
#print axioms IssuanceLevers.floor_anti_lam
#print axioms IssuanceLevers.floor_mono_gamma
#print axioms IssuanceLevers.floor_zero_iff
