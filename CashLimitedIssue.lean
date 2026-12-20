/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import NoArbitrageIssue

/-!
# Bidders with limited cash (Stage 894)

Stage 887 assumed bidders can pay any amount. Here the bidders together hold cash `C ≥ 0`. Below
the no-arbitrage price `p*` they want unlimited units, so they bid all their cash. The price is
`p_C = min(p*, C / (λγ))`.

* `unitValue_sub_unitValue`: the post-sale unit value rises with the price,
  `v(p*) - v(p) = λγ (p* - p) / (1 + γ)`.
* `cash_enough`: if `C ≥ λγ p*`, the price is `p*` and buyers gain nothing.
* `cash_short_price`: if `C < λγ p*`, the price is `C / (λγ)`, strictly below `p*`.
* `cash_short_buyers_gain`: then buyers gain strictly,
  `λγ (v(p) - p) = λγ (V₀ - p (1 + (1 - λ) γ)) / (1 + γ) > 0`.
* `cash_short_holders_lose`: and each existing unit is worth strictly less than at `p*`.

A cash shortage moves value from existing holders to buyers. With enough cash the only transfer
is the equal grant (Stage 887).

**Not claimed.** Borrowing to bid; bidders who differ in cash or in value estimates.
-/

noncomputable section

namespace CashLimitedIssue

open NoArbitrageIssue

/-- Total gain to buyers of the `λγ` units sold at price `p`. -/
def buyerGain (V0 γ lam p : ℝ) : ℝ := lam * γ * (unitValue V0 γ lam p - p)

/-- The cash-limited issue price. -/
def cashPrice (V0 γ lam C : ℝ) : ℝ := min (pstar V0 γ lam) (C / (lam * γ))

theorem unitValue_sub_unitValue (V0 γ lam p p' : ℝ) (hγ : 0 ≤ γ) :
    unitValue V0 γ lam p' - unitValue V0 γ lam p = lam * γ * (p' - p) / (1 + γ) := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  unfold unitValue
  field_simp
  ring

theorem buyerGain_eq (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) :
    buyerGain V0 γ lam p = lam * γ * ((V0 - p * (1 + (1 - lam) * γ)) / (1 + γ)) := by
  unfold buyerGain
  rw [unitValue_sub V0 γ lam p hγ]

theorem cash_enough (V0 γ lam C : ℝ) (hγ : 0 < γ) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hC : lam * γ * pstar V0 γ lam ≤ C) :
    cashPrice V0 γ lam C = pstar V0 γ lam ∧ buyerGain V0 γ lam (cashPrice V0 γ lam C) = 0 := by
  have hlg : 0 < lam * γ := mul_pos hl hγ
  have hp : pstar V0 γ lam ≤ C / (lam * γ) := by
    rw [le_div_iff₀ hlg]; linarith
  have hc : cashPrice V0 γ lam C = pstar V0 γ lam := min_eq_left hp
  refine ⟨hc, ?_⟩
  rw [hc]
  unfold buyerGain
  rw [unitValue_pstar V0 γ lam hγ.le hl1, sub_self, mul_zero]

theorem cash_short_price (V0 γ lam C : ℝ) (hγ : 0 < γ) (hl : 0 < lam)
    (hC : C < lam * γ * pstar V0 γ lam) :
    cashPrice V0 γ lam C = C / (lam * γ) ∧ C / (lam * γ) < pstar V0 γ lam := by
  have hlg : 0 < lam * γ := mul_pos hl hγ
  have hp : C / (lam * γ) < pstar V0 γ lam := by
    rw [div_lt_iff₀ hlg]; linarith
  exact ⟨min_eq_right hp.le, hp⟩

/-- **Short of cash, buyers gain strictly.** -/
theorem cash_short_buyers_gain (V0 γ lam C : ℝ) (hγ : 0 < γ) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hC : C < lam * γ * pstar V0 γ lam) :
    0 < buyerGain V0 γ lam (cashPrice V0 γ lam C) := by
  obtain ⟨hc, hp⟩ := cash_short_price V0 γ lam C hγ hl hC
  rw [hc]
  unfold buyerGain
  have := below_profitable V0 γ lam _ hγ.le hl1 hp
  exact mul_pos (mul_pos hl hγ) (by linarith)

/-- **Short of cash, existing holders lose.** -/
theorem cash_short_holders_lose (V0 γ lam C : ℝ) (hγ : 0 < γ) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hC : C < lam * γ * pstar V0 γ lam) :
    unitValue V0 γ lam (cashPrice V0 γ lam C) < pstar V0 γ lam := by
  obtain ⟨hc, hp⟩ := cash_short_price V0 γ lam C hγ hl hC
  have e := unitValue_sub_unitValue V0 γ lam (cashPrice V0 γ lam C) (pstar V0 γ lam) hγ.le
  rw [unitValue_pstar V0 γ lam hγ.le hl1] at e
  have hpos : 0 < lam * γ * (pstar V0 γ lam - cashPrice V0 γ lam C) / (1 + γ) := by
    rw [hc]
    exact div_pos (mul_pos (mul_pos hl hγ) (by linarith)) (by linarith)
  linarith


/-- Batch H witness and composition: firm value `3`, issue size `1`,
sold fraction `1 / 2` and cash `1 / 2` are cash short, so
`cash_short_buyers_gain` and `cash_short_holders_lose` apply. Cash
`2` is enough, so `cash_enough` applies. -/
theorem cash_witness_composition :
    (0 : ℝ) < buyerGain 3 1 (1 / 2) (cashPrice 3 1 (1 / 2) (1 / 2)) ∧
      unitValue 3 1 (1 / 2) (cashPrice 3 1 (1 / 2) (1 / 2)) <
        pstar 3 1 (1 / 2) ∧
      cashPrice 3 1 (1 / 2) 2 = pstar 3 1 (1 / 2) ∧
      buyerGain 3 1 (1 / 2) (cashPrice 3 1 (1 / 2) 2) = 0 := by
  have hpstar : pstar 3 1 (1 / 2) = 2 := by
    unfold pstar
    norm_num
  have hshort : (1 / 2 : ℝ) < 1 / 2 * 1 * pstar 3 1 (1 / 2) := by
    rw [hpstar]
    norm_num
  have henough : 1 / 2 * 1 * pstar 3 1 (1 / 2) ≤ (2 : ℝ) := by
    rw [hpstar]
    norm_num
  exact ⟨cash_short_buyers_gain 3 1 (1 / 2) (1 / 2) one_pos
      (by norm_num) (by norm_num) hshort,
    cash_short_holders_lose 3 1 (1 / 2) (1 / 2) one_pos
      (by norm_num) (by norm_num) hshort,
    (cash_enough 3 1 (1 / 2) 2 one_pos (by norm_num) (by norm_num)
      henough).1,
    (cash_enough 3 1 (1 / 2) 2 one_pos (by norm_num) (by norm_num)
      henough).2⟩

/-- Batch H NEGATIVE: dropping positive sold fraction in the same
cash model, at `lam = 0` buyers gain exactly zero, not a strict gain. -/
theorem no_buyer_gain_without_sold_fraction_NEGATIVE :
    ¬ (0 : ℝ) < buyerGain 3 1 0 (cashPrice 3 1 0 (1 / 2)) := by
  unfold buyerGain
  norm_num

#print axioms CashLimitedIssue.cash_witness_composition
#print axioms CashLimitedIssue.no_buyer_gain_without_sold_fraction_NEGATIVE

end CashLimitedIssue

end

#print axioms CashLimitedIssue.unitValue_sub_unitValue
#print axioms CashLimitedIssue.buyerGain_eq
#print axioms CashLimitedIssue.cash_enough
#print axioms CashLimitedIssue.cash_short_price
#print axioms CashLimitedIssue.cash_short_buyers_gain
#print axioms CashLimitedIssue.cash_short_holders_lose
