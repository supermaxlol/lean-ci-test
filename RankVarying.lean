/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import VaryingJoint
import RankStrict

/-!
# Rank order under a changing issuance rule (Stage 906)

Stages 897 and 901 proved rank order is kept when `λ` is fixed. Here `λ_t` may change every date,
for example by vote.

* `jointPathV_rank`: a household at least as patient and at least as rich stays at least as rich.
* `jointPathV_strict`: if it starts strictly richer, it stays strictly richer.
* `jointPathV_tie`: equal patience and equal start stay equal.

No choice of rules over time can reorder households of equal-or-greater patience.

**Not claimed.** Anything when the richer household is less patient.
-/

noncomputable section

namespace RankVarying

open VotedOwnership GrantSaving VaryingJoint

variable {I : Type*} [Fintype I]

theorem jointPathV_rank [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0)
    {i j : I} (hb : β i ≤ β j) (h0 : s0 i ≤ s0 j) (t : ℕ) :
    jointPathV γ lam β s0 t i ≤ jointPathV γ lam β s0 t j := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact RankPreservation.jointStep_mono γ (lam t) β _ hγ (hl0 t) hβ
      (jointPathV_simplex γ lam β s0 hγ hl0 hl1 hβ hs0 t) hb ih

theorem jointPathV_strict [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0)
    {i j : I} (hb : β i ≤ β j) (h0 : s0 i < s0 j) (t : ℕ) :
    jointPathV γ lam β s0 t i < jointPathV γ lam β s0 t j := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact RankStrict.issue_strictMono γ (lam t) _ hγ (hl0 t)
      (RankStrict.patience_strict β _ hβ (jointPathV_simplex γ lam β s0 hγ hl0 hl1 hβ hs0 t)
        hb ih)

theorem jointPathV_tie [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0)
    {i j : I} (hb : β i = β j) (h0 : s0 i = s0 j) (t : ℕ) :
    jointPathV γ lam β s0 t i = jointPathV γ lam β s0 t j :=
  le_antisymm (jointPathV_rank γ lam β s0 hγ hl0 hl1 hβ hs0 hb.le h0.le t)
    (jointPathV_rank γ lam β s0 hγ hl0 hl1 hβ hs0 hb.ge h0.ge t)

end RankVarying

end

#print axioms RankVarying.jointPathV_rank
#print axioms RankVarying.jointPathV_strict
#print axioms RankVarying.jointPathV_tie
