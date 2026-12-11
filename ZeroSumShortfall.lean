/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import CashLimitedIssue

/-!
# A cash shortfall is a pure transfer (Stage 895)

Stage 894 showed that when bidders are short of cash, buyers gain and existing units lose value.
Here we show the two amounts are exactly equal. Nothing is created or destroyed. Value only moves.

Before the sale there are `1 + (1 - λ)γ` units in holders' hands: the old units plus the equal
grant. At any price `p`:

* `holders_loss_eq_buyer_gain`: `(1 + (1 - λ)γ) (p* - v(p)) = λγ (v(p) - p)`.
  The holders' total loss against the no-arbitrage value equals the buyers' total gain.
* `buyerGain_closed`: `buyerGain(p) = (1 + (1 - λ)γ) λγ (p* - p) / (1 + γ)`.
* `buyerGain_zero_iff`: when `λγ > 0`, the transfer is zero exactly at `p = p*`.
* `overpay_loss`: above `p*` the sign flips and buyers pay holders.

**Not claimed.** Any welfare ranking of transfers. The model has no output, so a transfer is
all a price can do here.
-/

noncomputable section

namespace ZeroSumShortfall

open NoArbitrageIssue CashLimitedIssue

theorem holders_loss_eq_buyer_gain (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) :
    (1 + (1 - lam) * γ) * (pstar V0 γ lam - unitValue V0 γ lam p) = buyerGain V0 γ lam p := by
  have hd := denom_pos γ lam hγ hl1
  have h1γ : (1 + γ) ≠ 0 := by positivity
  rw [buyerGain_eq V0 γ lam p hγ]
  set P := pstar V0 γ lam with hPdef
  have hV : V0 = (1 + (1 - lam) * γ) * P := by
    rw [hPdef]; unfold pstar; field_simp
  clear_value P
  subst hV
  unfold unitValue
  field_simp
  ring

theorem buyerGain_closed (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) :
    buyerGain V0 γ lam p
      = (1 + (1 - lam) * γ) * (lam * γ) * (pstar V0 γ lam - p) / (1 + γ) := by
  rw [← holders_loss_eq_buyer_gain V0 γ lam p hγ hl1]
  have e := unitValue_sub_unitValue V0 γ lam p (pstar V0 γ lam) hγ
  rw [unitValue_pstar V0 γ lam hγ hl1] at e
  rw [e]
  ring

theorem buyerGain_zero_iff (V0 γ lam p : ℝ) (hγ : 0 < γ) (hl : 0 < lam) (hl1 : lam ≤ 1) :
    buyerGain V0 γ lam p = 0 ↔ p = pstar V0 γ lam := by
  have hd := denom_pos γ lam hγ.le hl1
  have hc : 0 < (1 + (1 - lam) * γ) * (lam * γ) / (1 + γ) :=
    div_pos (mul_pos hd (mul_pos hl hγ)) (by linarith)
  rw [buyerGain_closed V0 γ lam p hγ.le hl1]
  have : (1 + (1 - lam) * γ) * (lam * γ) * (pstar V0 γ lam - p) / (1 + γ)
      = (1 + (1 - lam) * γ) * (lam * γ) / (1 + γ) * (pstar V0 γ lam - p) := by ring
  rw [this, mul_eq_zero, or_iff_right hc.ne', sub_eq_zero, eq_comm]

theorem overpay_loss (V0 γ lam p : ℝ) (hγ : 0 < γ) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hp : pstar V0 γ lam < p) : buyerGain V0 γ lam p < 0 := by
  have hd := denom_pos γ lam hγ.le hl1
  rw [buyerGain_closed V0 γ lam p hγ.le hl1]
  apply div_neg_of_neg_of_pos _ (by linarith)
  exact mul_neg_of_pos_of_neg (mul_pos hd (mul_pos hl hγ)) (by linarith)

end ZeroSumShortfall

end

#print axioms ZeroSumShortfall.holders_loss_eq_buyer_gain
#print axioms ZeroSumShortfall.buyerGain_closed
#print axioms ZeroSumShortfall.buyerGain_zero_iff
#print axioms ZeroSumShortfall.overpay_loss
