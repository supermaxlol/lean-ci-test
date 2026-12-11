/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedShares

/-!
# Many savers: the stationary split reduces to one number (Stage 967)

There are `n` households. Household `i` saves the fixed fraction `κ_i > 0`. New issuance grows the
share base by `γ > 0`, and the part `1 - λ > 0` of it is shared equally (Stage 909). Write
`a = 1 + λγ`, `b = 1 + γ`, `c = (1 - λ)γ / n`, and for a number `M > 0`

  `den_i(M) = b - a κ_i / M`,  `share_i(M) = c / den_i(M)`,  `F(M) = ∑ share_i(M)`.

* `mass_pos`: on the simplex, the saving mass `M = ∑ κ_j s_j` is positive.
* `fixed_form`: at a stationary split `s`, with `M = ∑ κ_j s_j`, every `den_i(M)` is positive and
  `s_i = share_i(M)`.
* `of_form`: conversely, if `M > 0`, every `den_i(M) > 0` and `F(M) = 1`, then `share(M)` is on the
  simplex, has saving mass `M`, and is a stationary split.

So finding the stationary split of `n` savers comes down to solving `F(M) = 1` for one number.

**Not claimed here.** That a solution exists (Stage 968) or is unique (Stage 969).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverReduce
open VotedOwnership ConstrainedShares

variable {I : Type*} [Fintype I]

def cc (I : Type*) [Fintype I] (γ lam : ℝ) : ℝ := (1 - lam) * γ / (Fintype.card I : ℝ)

def den (γ lam : ℝ) (κ : I → ℝ) (M : ℝ) (i : I) : ℝ := 1 + γ - (1 + lam * γ) * κ i / M

def share (γ lam : ℝ) (κ : I → ℝ) (M : ℝ) (i : I) : ℝ := cc I γ lam / den γ lam κ M i

def F (γ lam : ℝ) (κ : I → ℝ) (M : ℝ) : ℝ := ∑ i, share γ lam κ M i

theorem cc_pos [Nonempty I] (γ lam : ℝ) (hγ : 0 < γ) (hl1 : lam < 1) : 0 < cc I γ lam := by
  unfold cc
  have hn := card_pos_real (I := I)
  have h1 : 0 < 1 - lam := by linarith
  exact div_pos (mul_pos h1 hγ) hn

theorem step_eq (γ lam : ℝ) (κ s : I → ℝ) (i : I) :
    stepK γ lam κ s i =
      ((1 + lam * γ) * (κ i * s i / ∑ j, κ j * s j) + cc I γ lam) / (1 + γ) := rfl

theorem mass_pos [Nonempty I] (κ s : I → ℝ) (hκ : ∀ i, 0 < κ i) (hs : Simplex s) :
    0 < ∑ j, κ j * s j := by
  obtain ⟨i0, -, hmin⟩ := exists_min_image univ κ univ_nonempty
  have h : ∑ j, κ i0 * s j ≤ ∑ j, κ j * s j :=
    sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hmin j (mem_univ j)) (hs.1 j))
  rw [← mul_sum, hs.2, mul_one] at h
  linarith [hκ i0]

theorem fixed_form [Nonempty I] (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i : I) :
    0 < den γ lam κ (∑ j, κ j * s j) i ∧ s i = share γ lam κ (∑ j, κ j * s j) i := by
  have hM := mass_pos κ s hκ hs
  have hc := cc_pos (I := I) γ lam hγ hl1
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have e := congrFun hfix i
  rw [step_eq, div_eq_iff hb.ne'] at e
  have hmul : s i * den γ lam κ (∑ j, κ j * s j) i = cc I γ lam := by
    unfold den
    linear_combination -e
  have hd : 0 < den γ lam κ (∑ j, κ j * s j) i := by
    by_contra hneg
    nlinarith [hs.1 i, not_lt.1 hneg]
  refine ⟨hd, ?_⟩
  unfold share
  rw [eq_div_iff hd.ne']
  exact hmul

theorem of_form [Nonempty I] (γ lam : ℝ) (κ : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (M : ℝ) (hM : 0 < M) (hd : ∀ i, 0 < den γ lam κ M i)
    (hF : F γ lam κ M = 1) :
    Simplex (share γ lam κ M) ∧ ∑ j, κ j * share γ lam κ M j = M ∧
      stepK γ lam κ (share γ lam κ M) = share γ lam κ M := by
  have hc := cc_pos (I := I) γ lam hγ hl1
  have hn := card_pos_real (I := I)
  have key : ∀ i, (1 + γ) * share γ lam κ M i -
      (1 + lam * γ) * (κ i * share γ lam κ M i) / M = cc I γ lam := fun i => by
    have h := div_mul_cancel₀ (cc I γ lam) (hd i).ne'
    unfold share
    unfold den at h ⊢
    have := hM.ne'
    linear_combination h
  have hS : ∑ j, share γ lam κ M j = 1 := hF
  have hsum : ∑ i, ((1 + γ) * share γ lam κ M i -
      (1 + lam * γ) * (κ i * share γ lam κ M i) / M) = ∑ _i : I, cc I γ lam :=
    sum_congr rfl (fun i _ => key i)
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    hS] at hsum
  have hnc : (Fintype.card I : ℝ) * cc I γ lam = (1 - lam) * γ := by
    have := hn.ne'
    unfold cc; field_simp
  rw [hnc] at hsum
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  have hb : (0 : ℝ) < 1 + γ := by linarith
  have hmass : ∑ j, κ j * share γ lam κ M j = M := by
    have h2 : (1 + lam * γ) * (∑ j, κ j * share γ lam κ M j) / M = 1 + lam * γ := by
      linarith
    rw [div_eq_iff hM.ne'] at h2
    exact mul_left_cancel₀ ha.ne' h2
  refine ⟨⟨fun i => div_nonneg hc.le (hd i).le, hS⟩, hmass, ?_⟩
  funext i
  rw [step_eq, hmass, div_eq_iff hb.ne']
  linear_combination -(key i)

end ManySaverReduce

#print axioms ManySaverReduce.cc_pos
#print axioms ManySaverReduce.step_eq
#print axioms ManySaverReduce.mass_pos
#print axioms ManySaverReduce.fixed_form
#print axioms ManySaverReduce.of_form
