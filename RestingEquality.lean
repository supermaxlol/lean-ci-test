/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryUniqueN

/-!
# Unequal shares at rest come only from unequal patience (Stage 912)

Stage 911 showed the joint path has one resting distribution for any patience levels. This
stage says what that distribution looks like.

* `equal_split_fixed`: with equal patience, the equal split `1/n` is the resting distribution.
* `resting_equal_iff`: the resting distribution is the equal split exactly when all households
  are equally patient.
* `strict_patience_order`: a strictly more patient household holds a strictly larger
  resting share.

So with issuance that has an equal part (`λ < 1`, `γ > 0`), any lasting inequality of shares
is caused by differences in patience, and its direction follows patience.

**Not claimed here.** Convergence to the resting distribution under unequal patience, and the
no-borrowing version (Stage 909 handles the single-saver case).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace RestingEquality
open VotedOwnership GrantSaving StationaryUniqueN

variable {I : Type*} [Fintype I]

theorem equal_simplex [Nonempty I] : Simplex (fun _ : I => 1 / (Fintype.card I : ℝ)) := by
  have hn := card_pos_real (I := I)
  refine ⟨fun _ => by positivity, ?_⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem equal_split_fixed [Nonempty I] (γ lam b : ℝ) (hγ : 0 ≤ γ) (hb : 0 < b) :
    jointStep γ lam (fun _ : I => b) (fun _ => 1 / (Fintype.card I : ℝ)) =
      fun _ => 1 / (Fintype.card I : ℝ) := by
  have hn := card_pos_real (I := I)
  have hB : ∑ _j : I, b * (1 / (Fintype.card I : ℝ)) = b := by
    rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  funext i
  unfold jointStep issue patienceStep
  rw [hB]
  have h1γ : (1 : ℝ) + γ ≠ 0 := by linarith
  field_simp
  ring

/-- **Equal split at rest if and only if equal patience.** -/
theorem resting_equal_iff [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s)
    (hfix : jointStep γ lam β s = s) :
    (∀ i, s i = 1 / (Fintype.card I : ℝ)) ↔ ∀ i k, β i = β k := by
  constructor
  · intro heq i k
    have hi := fixed_eq γ lam β s hγ.le hβ hs hfix i
    have hk := fixed_eq γ lam β s hγ.le hβ hs hfix k
    rw [heq i] at hi
    rw [heq k] at hk
    have hn := card_pos_real (I := I)
    have ha : 0 < 1 + lam * γ := by nlinarith
    have h2 : 1 / (Fintype.card I : ℝ) * ((1 + lam * γ) * (β k - β i)) = 0 := by
      linear_combination hi - hk
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (by positivity)
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' ha.ne'
      · linarith
  · intro hall i
    obtain ⟨i0⟩ := (inferInstance : Nonempty I)
    have hb : β = fun _ => β i0 := funext fun j => hall j i0
    have hfix2 : jointStep γ lam (fun _ : I => β i0) (fun _ => 1 / (Fintype.card I : ℝ)) =
        fun _ => 1 / (Fintype.card I : ℝ) := equal_split_fixed γ lam (β i0) hγ.le (hβ i0)
    have hu := stationary_unique γ lam (fun _ => β i0) s (fun _ => 1 / (Fintype.card I : ℝ))
      hγ hl0 hl1 (fun _ => hβ i0) hs equal_simplex (by rw [← hb]; exact hfix) hfix2
    rw [hu]

/-- **Strictly more patient, strictly larger share at rest.** -/
theorem strict_patience_order [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s)
    (hfix : jointStep γ lam β s = s) (i k : I) (hik : β i < β k) : s i < s k := by
  rw [stationary_formula γ lam β s hγ hl0 hl1 hβ hs hfix i,
    stationary_formula γ lam β s hγ hl0 hl1 hβ hs hfix k]
  have ha : 0 < 1 + lam * γ := by nlinarith
  exact div_lt_div_of_pos_left
    (mul_pos (c_pos (I := I) γ lam hγ hl1) (weight_pos β s hβ hs))
    (denom_pos γ lam β s hγ hl0 hl1 hβ hs hfix k) (by nlinarith)

end RestingEquality

#print axioms RestingEquality.equal_simplex
#print axioms RestingEquality.equal_split_fixed
#print axioms RestingEquality.resting_equal_iff
#print axioms RestingEquality.strict_patience_order
