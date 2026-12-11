/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverOrder

/-!
# Many savers: equal saving gives equal shares, unequal saving does not (Stage 971)

Setting of Stages 967 and 970, with a stationary split `s` on the simplex.

* `uniform`: if every household saves the same fraction, every share is `1/n`.
* `exists_above`: if two households save different fractions, some household holds strictly
  more than `1/n`.
* `exists_below`: and some household holds strictly less than `1/n`.

So under these rules ownership stays unequal exactly when saving behaviour differs. The equal
part of new issuance keeps every share above the floor of Stage 970, but does not erase the gap.

**Not claimed here.** How large the gap is as a function of the `κ_i`.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverUnequal
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverOrder

variable {I : Type*} [Fintype I] [Nonempty I]

theorem uniform (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s)
    (hκc : ∀ i j, κ i = κ j) (i : I) : s i = 1 / (Fintype.card I : ℝ) := by
  have hn := card_pos_real (I := I)
  have h : ∑ j, s j = ∑ _j : I, s i :=
    sum_congr rfl (fun j _ => equal_save γ lam κ s hγ hl0 hl1 hκ hs hfix j i (hκc j i))
  rw [hs.2, sum_const, card_univ, nsmul_eq_mul] at h
  rw [eq_div_iff hn.ne']
  linarith

theorem exists_above (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i j : I)
    (hij : κ i < κ j) : ∃ k, 1 / (Fintype.card I : ℝ) < s k := by
  have hn := card_pos_real (I := I)
  by_contra hne
  have hall : ∀ k, s k ≤ 1 / (Fintype.card I : ℝ) := fun k => not_lt.1 (fun h => hne ⟨k, h⟩)
  have hlt := order γ lam κ s hγ hl0 hl1 hκ hs hfix i j hij
  have hsum : ∑ k, s k < ∑ _k : I, 1 / (Fintype.card I : ℝ) :=
    sum_lt_sum (fun k _ => hall k) ⟨i, mem_univ i, lt_of_lt_of_le hlt (hall j)⟩
  rw [hs.2, sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hn.ne'] at hsum
  exact lt_irrefl _ hsum

theorem exists_below (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i j : I)
    (hij : κ i < κ j) : ∃ k, s k < 1 / (Fintype.card I : ℝ) := by
  have hn := card_pos_real (I := I)
  by_contra hne
  have hall : ∀ k, 1 / (Fintype.card I : ℝ) ≤ s k := fun k => not_lt.1 (fun h => hne ⟨k, h⟩)
  have hlt := order γ lam κ s hγ hl0 hl1 hκ hs hfix i j hij
  have hsum : ∑ _k : I, 1 / (Fintype.card I : ℝ) < ∑ k, s k :=
    sum_lt_sum (fun k _ => hall k) ⟨j, mem_univ j, lt_of_le_of_lt (hall i) hlt⟩
  rw [hs.2, sum_const, card_univ, nsmul_eq_mul, mul_one_div_cancel hn.ne'] at hsum
  exact lt_irrefl _ hsum

end ManySaverUnequal

#print axioms ManySaverUnequal.uniform
#print axioms ManySaverUnequal.exists_above
#print axioms ManySaverUnequal.exists_below
