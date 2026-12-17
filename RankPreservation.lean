/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import GrantSaving

/-!
# The joint path keeps rank order (Stage 897)

Stage 893 settled equal patience. With unequal patience and three or more households,
uniqueness is still open. Here is one thing that does hold for any number of households with any
patience weights.

* `issue_mono`: issuance keeps the order of shares.
* `patience_mono`: if household `j` is at least as patient and at least as rich as `i`, saving
  keeps `j` ahead.
* `jointPath_rank`: then `j` stays at least as rich as `i` at every date.
* `jointPath_tie`: two households with equal patience and equal starting shares stay equal forever.

**Not claimed.** Any statement when the richer household is less patient; uniqueness of the
resting point with unequal patience.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace RankPreservation

open VotedOwnership GrantSaving

variable {I : Type*} [Fintype I]

theorem issue_mono [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    {i j : I} (h : s i ≤ s j) : issue γ lam s i ≤ issue γ lam s j := by
  have ei := issue_dev γ lam s i hγ
  have ej := issue_dev γ lam s j hγ
  have hr := (rho_pos γ lam hγ hl0).le
  nlinarith [mul_le_mul_of_nonneg_left h hr]

theorem patience_mono (β s : I → ℝ) (hβ : ∀ k, 0 < β k) (hs : Simplex s) {i j : I}
    (hb : β i ≤ β j) (h : s i ≤ s j) : patienceStep β s i ≤ patienceStep β s j :=
  div_le_div_of_nonneg_right (mul_le_mul hb h (hs.1 i) (hβ j).le) (weight_pos β s hβ hs).le

theorem jointStep_mono [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hβ : ∀ k, 0 < β k) (hs : Simplex s) {i j : I} (hb : β i ≤ β j) (h : s i ≤ s j) :
    jointStep γ lam β s i ≤ jointStep γ lam β s j :=
  issue_mono γ lam _ hγ hl0 (patience_mono β s hβ hs hb h)

/-- **More patient and at least as rich stays at least as rich.** -/
theorem jointPath_rank [Nonempty I] (γ lam : ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0) {i j : I} (hb : β i ≤ β j)
    (h0 : s0 i ≤ s0 j) (t : ℕ) : jointPath γ lam β s0 t i ≤ jointPath γ lam β s0 t j := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact jointStep_mono γ lam β _ hγ hl0 hβ
      (jointPath_simplex γ lam β s0 hγ hl0 hl1 hβ hs0 t) hb ih

theorem jointPath_tie [Nonempty I] (γ lam : ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0) {i j : I} (hb : β i = β j)
    (h0 : s0 i = s0 j) (t : ℕ) : jointPath γ lam β s0 t i = jointPath γ lam β s0 t j :=
  le_antisymm (jointPath_rank γ lam β s0 hγ hl0 hl1 hβ hs0 hb.le h0.le t)
    (jointPath_rank γ lam β s0 hγ hl0 hl1 hβ hs0 hb.ge h0.ge t)


/-- Batch H witness and composition: two households with patience
weights `1` and `2` and starting shares `1 / 4` and `3 / 4`.
`jointPath_rank` keeps the more patient richer household ahead at
every date. With equal patience and equal shares, `jointPath_tie`
keeps the tie at every date. -/
theorem rank_witness_composition :
    (∀ t, jointPath 1 (1 / 2) (fun b : Bool => if b then (2 : ℝ) else 1)
        (fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) t false ≤
      jointPath 1 (1 / 2) (fun b : Bool => if b then (2 : ℝ) else 1)
        (fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) t true) ∧
    (∀ t, jointPath 1 (1 / 2) (fun _ : Bool => 1)
        (fun _ : Bool => (1 / 2 : ℝ)) t false =
      jointPath 1 (1 / 2) (fun _ : Bool => 1)
        (fun _ : Bool => (1 / 2 : ℝ)) t true) := by
  have hs0 : VotedOwnership.Simplex
      (fun b : Bool => if b then (3 / 4 : ℝ) else 1 / 4) := by
    constructor
    · intro b
      cases b <;> norm_num
    · simp [Finset.sum_bool]
      norm_num
  have hs1 : VotedOwnership.Simplex (fun _ : Bool => (1 / 2 : ℝ)) := by
    constructor
    · intro b
      norm_num
    · simp [Finset.sum_bool]
      norm_num
  constructor
  · intro t
    exact jointPath_rank 1 (1 / 2) _ _ (by norm_num) (by norm_num)
      (by norm_num) (fun b => by cases b <;> norm_num) hs0
      (by norm_num) (by norm_num) t
  · intro t
    exact jointPath_tie 1 (1 / 2) _ _ (by norm_num) (by norm_num)
      (by norm_num) (fun b => by norm_num) hs1 rfl rfl t

/-- Batch H NEGATIVE: dropping the simplex hypothesis in the same
patience-step model, shares `(-10, 0)` with patience weights `(1, 2)`
reverse the patience-step order. -/
theorem patience_order_without_simplex_NEGATIVE :
    ¬ GrantSaving.patienceStep (fun b : Bool => if b then (2 : ℝ) else 1)
        (fun b : Bool => if b then (0 : ℝ) else -10) false ≤
      GrantSaving.patienceStep (fun b : Bool => if b then (2 : ℝ) else 1)
        (fun b : Bool => if b then (0 : ℝ) else -10) true := by
  unfold GrantSaving.patienceStep
  simp only [Finset.sum_bool]
  norm_num

#print axioms RankPreservation.rank_witness_composition
#print axioms RankPreservation.patience_order_without_simplex_NEGATIVE

end RankPreservation

end

#print axioms RankPreservation.issue_mono
#print axioms RankPreservation.patience_mono
#print axioms RankPreservation.jointStep_mono
#print axioms RankPreservation.jointPath_rank
#print axioms RankPreservation.jointPath_tie
