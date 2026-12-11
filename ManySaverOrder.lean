/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverReduce

/-!
# Many savers: who holds more at the stationary split (Stage 970)

Setting of Stage 967. Let `s` be a stationary split on the simplex and `M = ∑ κ_j s_j` its
saving mass (the share-weighted average saving fraction).

* `order`: a saver who saves a strictly larger fraction holds a strictly larger share.
* `order_le`, `equal_save`: weak order, and equal saving gives equal shares.
* `floor`: every share is at least `(1-λ)γ / (n(1+γ))`.
* `above_avg`: a saver with `κ_i ≥ M` holds at least `1/n`.
* `below_avg`: a saver with `κ_i ≤ M` holds at most `1/n`.

**Not claimed here.** A formula for the split in terms of the `κ_i` alone.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ManySaverOrder
open VotedOwnership ConstrainedShares ManySaverReduce

variable {I : Type*} [Fintype I] [Nonempty I]

theorem order (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i j : I)
    (hij : κ i < κ j) : s i < s j := by
  have hM := mass_pos κ s hκ hs
  have hc := cc_pos (I := I) γ lam hγ hl1
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  obtain ⟨hdi, ei⟩ := fixed_form γ lam κ s hγ hl1 hκ hs hfix i
  obtain ⟨hdj, ej⟩ := fixed_form γ lam κ s hγ hl1 hκ hs hfix j
  rw [ei, ej]
  have hd : den γ lam κ (∑ k, κ k * s k) j < den γ lam κ (∑ k, κ k * s k) i := by
    unfold den
    have : (1 + lam * γ) * κ i / (∑ k, κ k * s k) < (1 + lam * γ) * κ j / (∑ k, κ k * s k) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hij ha) hM
    linarith
  unfold share
  rw [div_lt_div_iff₀ hdi hdj]
  exact mul_lt_mul_of_pos_left hd hc

theorem order_le (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i j : I)
    (hij : κ i ≤ κ j) : s i ≤ s j := by
  rcases hij.lt_or_eq with h | h
  · exact (order γ lam κ s hγ hl0 hl1 hκ hs hfix i j h).le
  · rw [(fixed_form γ lam κ s hγ hl1 hκ hs hfix i).2, (fixed_form γ lam κ s hγ hl1 hκ hs hfix j).2]
    unfold share den
    rw [h]

theorem equal_save (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i j : I)
    (hij : κ i = κ j) : s i = s j :=
  le_antisymm (order_le γ lam κ s hγ hl0 hl1 hκ hs hfix i j hij.le)
    (order_le γ lam κ s hγ hl0 hl1 hκ hs hfix j i hij.ge)

theorem floor (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i : I) :
    (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) ≤ s i := by
  have hM := mass_pos κ s hκ hs
  have hc := cc_pos (I := I) γ lam hγ hl1
  have ha : 0 ≤ (1 + lam * γ) * κ i :=
    mul_nonneg (by have := mul_nonneg hl0 hγ.le; linarith) (hκ i).le
  obtain ⟨hd, e⟩ := fixed_form γ lam κ s hγ hl1 hκ hs hfix i
  rw [e]
  have hle : den γ lam κ (∑ k, κ k * s k) i ≤ 1 + γ := by
    unfold den; have := div_nonneg ha hM.le; linarith
  unfold share
  exact div_le_div_of_nonneg_left hc.le hd hle

theorem above_avg (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i : I)
    (hi : ∑ k, κ k * s k ≤ κ i) : 1 / (Fintype.card I : ℝ) ≤ s i := by
  have hM := mass_pos κ s hκ hs
  have hc := cc_pos (I := I) γ lam hγ hl1
  have hn := card_pos_real (I := I)
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  obtain ⟨hd, e⟩ := fixed_form γ lam κ s hγ hl1 hκ hs hfix i
  rw [e]
  have hq : 1 + lam * γ ≤ (1 + lam * γ) * κ i / (∑ k, κ k * s k) := by
    rw [le_div_iff₀ hM]; exact mul_le_mul_of_nonneg_left hi ha.le
  have hnc : cc I γ lam * (Fintype.card I : ℝ) = (1 - lam) * γ := by
    have := hn.ne'
    unfold cc; field_simp
  unfold share
  rw [div_le_div_iff₀ hn hd]
  unfold den
  linarith

theorem below_avg (γ lam : ℝ) (κ s : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hs : Simplex s) (hfix : stepK γ lam κ s = s) (i : I)
    (hi : κ i ≤ ∑ k, κ k * s k) : s i ≤ 1 / (Fintype.card I : ℝ) := by
  have hM := mass_pos κ s hκ hs
  have hc := cc_pos (I := I) γ lam hγ hl1
  have hn := card_pos_real (I := I)
  have ha : 0 < 1 + lam * γ := by have := mul_nonneg hl0 hγ.le; linarith
  obtain ⟨hd, e⟩ := fixed_form γ lam κ s hγ hl1 hκ hs hfix i
  rw [e]
  have hq : (1 + lam * γ) * κ i / (∑ k, κ k * s k) ≤ 1 + lam * γ := by
    rw [div_le_iff₀ hM]; exact mul_le_mul_of_nonneg_left hi ha.le
  have hnc : cc I γ lam * (Fintype.card I : ℝ) = (1 - lam) * γ := by
    have := hn.ne'
    unfold cc; field_simp
  unfold share
  rw [div_le_div_iff₀ hd hn]
  unfold den
  linarith

end ManySaverOrder

#print axioms ManySaverOrder.order
#print axioms ManySaverOrder.order_le
#print axioms ManySaverOrder.equal_save
#print axioms ManySaverOrder.floor
#print axioms ManySaverOrder.above_avg
#print axioms ManySaverOrder.below_avg
