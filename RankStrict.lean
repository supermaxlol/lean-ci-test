/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RankPreservation

/-!
# Strict rank order on the joint path (Stage 901)

Stage 897 showed weak rank order is kept. Here the strict version: a household that starts
strictly richer and is at least as patient stays strictly richer at every date. The grant pulls
shares together but never makes them cross or touch.

* `issue_strictMono`: issuance keeps strict order.
* `patience_strict`: saving keeps strict order when the richer household is at least as patient.
* `jointPath_strict`: strict order holds at every date.

**Not claimed.** Anything when the richer household is less patient.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace RankStrict

open VotedOwnership GrantSaving

variable {I : Type*} [Fintype I]

theorem issue_strictMono [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    {i j : I} (h : s i < s j) : issue γ lam s i < issue γ lam s j := by
  have ei := issue_dev γ lam s i hγ
  have ej := issue_dev γ lam s j hγ
  have hr := rho_pos γ lam hγ hl0
  nlinarith [mul_lt_mul_of_pos_left h hr]

theorem patience_strict (β s : I → ℝ) (hβ : ∀ k, 0 < β k) (hs : Simplex s) {i j : I}
    (hb : β i ≤ β j) (h : s i < s j) : patienceStep β s i < patienceStep β s j := by
  have h1 : β i * s i ≤ β j * s i := mul_le_mul_of_nonneg_right hb (hs.1 i)
  have h2 : β j * s i < β j * s j := mul_lt_mul_of_pos_left h (hβ j)
  exact div_lt_div_of_pos_right (lt_of_le_of_lt h1 h2) (weight_pos β s hβ hs)

theorem jointPath_strict [Nonempty I] (γ lam : ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0) {i j : I} (hb : β i ≤ β j)
    (h0 : s0 i < s0 j) (t : ℕ) : jointPath γ lam β s0 t i < jointPath γ lam β s0 t j := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact issue_strictMono γ lam _ hγ hl0
      (patience_strict β _ hβ (jointPath_simplex γ lam β s0 hγ hl0 hl1 hβ hs0 t) hb ih)

end RankStrict

end

#print axioms RankStrict.issue_strictMono
#print axioms RankStrict.patience_strict
#print axioms RankStrict.jointPath_strict
