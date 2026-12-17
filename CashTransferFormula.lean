/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ZeroSumShortfall

/-!
# The size of the cash-shortfall transfer (Stage 899)

Stage 895 showed a cash shortfall is a pure transfer from holders to buyers. Here we give its
size as a function of the bidders' cash `C`. Write `D = 1 + (1 - λ)γ`.

* `transfer_linear`: when cash is short, the transfer is `D (λγ p* - C) / (1 + γ)`.
  It falls linearly in `C` and reaches zero exactly where cash stops being short.
* `transfer_antitone`: more cash means a smaller transfer.
* `transfer_le_max`: the transfer never exceeds `D λγ p* / (1 + γ)`.
* `max_eq`: that ceiling equals `λγ V₀ / (1 + γ)`, the whole value of the sold units at a zero
  price.

**Not claimed.** Any account of where the cash comes from.
-/

noncomputable section

namespace CashTransferFormula

open NoArbitrageIssue CashLimitedIssue ZeroSumShortfall

theorem transfer_linear (V0 γ lam C : ℝ) (hγ : 0 < γ) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hC : C < lam * γ * pstar V0 γ lam) :
    buyerGain V0 γ lam (cashPrice V0 γ lam C)
      = (1 + (1 - lam) * γ) * (lam * γ * pstar V0 γ lam - C) / (1 + γ) := by
  obtain ⟨hc, -⟩ := cash_short_price V0 γ lam C hγ hl hC
  have hlg : lam * γ ≠ 0 := (mul_pos hl hγ).ne'
  have h1γ : (1 + γ) ≠ 0 := by positivity
  rw [hc, buyerGain_closed V0 γ lam _ hγ.le hl1]
  field_simp

theorem transfer_antitone (V0 γ lam C1 C2 : ℝ) (hγ : 0 < γ) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (h12 : C1 ≤ C2) (hC2 : C2 < lam * γ * pstar V0 γ lam) :
    buyerGain V0 γ lam (cashPrice V0 γ lam C2) ≤ buyerGain V0 γ lam (cashPrice V0 γ lam C1) := by
  have hd := denom_pos γ lam hγ.le hl1
  rw [transfer_linear V0 γ lam C1 hγ hl hl1 (lt_of_le_of_lt h12 hC2),
    transfer_linear V0 γ lam C2 hγ hl hl1 hC2]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hd.le) (by linarith)

theorem transfer_le_max (V0 γ lam C : ℝ) (hγ : 0 < γ) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hC0 : 0 ≤ C) (hC : C < lam * γ * pstar V0 γ lam) :
    buyerGain V0 γ lam (cashPrice V0 γ lam C)
      ≤ (1 + (1 - lam) * γ) * (lam * γ * pstar V0 γ lam) / (1 + γ) := by
  have hd := denom_pos γ lam hγ.le hl1
  rw [transfer_linear V0 γ lam C hγ hl hl1 hC]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hd.le) (by linarith)

theorem max_eq (V0 γ lam : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) :
    (1 + (1 - lam) * γ) * (lam * γ * pstar V0 γ lam) / (1 + γ) = lam * γ * V0 / (1 + γ) := by
  have hd := (denom_pos γ lam hγ hl1).ne'
  congr 1
  unfold pstar
  field_simp


/-- Batch H witness and composition: firm value `3`, issue size `1`,
sold fraction `1 / 2` and cash `1 / 2`. `transfer_linear`,
`transfer_antitone`, `transfer_le_max` and `max_eq` are applied, and
Stage 895 `holders_loss_eq_buyer_gain` is composed at the cash price. -/
theorem transfer_witness_composition :
    buyerGain 3 1 (1 / 2) (cashPrice 3 1 (1 / 2) (1 / 2)) =
        (1 + (1 - 1 / 2) * 1) * (1 / 2 * 1 * pstar 3 1 (1 / 2) - 1 / 2) /
          (1 + 1) ∧
      buyerGain 3 1 (1 / 2) (cashPrice 3 1 (1 / 2) (1 / 2)) ≤
        buyerGain 3 1 (1 / 2) (cashPrice 3 1 (1 / 2) 0) ∧
      (1 + (1 - 1 / 2) * 1) * (1 / 2 * 1 * pstar 3 1 (1 / 2)) / (1 + 1) =
        1 / 2 * 1 * 3 / (1 + 1) ∧
      (1 + (1 - 1 / 2) * 1) * (pstar 3 1 (1 / 2) -
          unitValue 3 1 (1 / 2) (cashPrice 3 1 (1 / 2) (1 / 2))) =
        buyerGain 3 1 (1 / 2) (cashPrice 3 1 (1 / 2) (1 / 2)) := by
  have hpstar : pstar 3 1 (1 / 2) = 2 := by
    unfold pstar
    norm_num
  have hshort : (1 / 2 : ℝ) < 1 / 2 * 1 * pstar 3 1 (1 / 2) := by
    rw [hpstar]
    norm_num
  exact ⟨transfer_linear 3 1 (1 / 2) (1 / 2) one_pos (by norm_num)
      (by norm_num) hshort,
    transfer_antitone 3 1 (1 / 2) 0 (1 / 2) one_pos (by norm_num)
      (by norm_num) (by norm_num) hshort,
    max_eq 3 1 (1 / 2) (by norm_num) (by norm_num),
    holders_loss_eq_buyer_gain 3 1 (1 / 2) _ (by norm_num) (by norm_num)⟩

/-- Batch H NEGATIVE: dropping cash shortness in the same transfer
model, with cash `2` the buyer gain is zero by Stage 894
`cash_enough`, while the short-cash linear formula would be negative. -/
theorem transfer_formula_without_shortness_NEGATIVE :
    buyerGain 3 1 (1 / 2) (cashPrice 3 1 (1 / 2) 2) = 0 ∧
      (1 + (1 - 1 / 2) * 1) * (1 / 2 * 1 * pstar 3 1 (1 / 2) - 2) /
        (1 + 1) < 0 := by
  have hpstar : pstar 3 1 (1 / 2) = 2 := by
    unfold pstar
    norm_num
  constructor
  · exact (cash_enough 3 1 (1 / 2) 2 one_pos (by norm_num)
      (by norm_num) (by rw [hpstar]; norm_num)).2
  · rw [hpstar]
    norm_num

#print axioms CashTransferFormula.transfer_witness_composition
#print axioms CashTransferFormula.transfer_formula_without_shortness_NEGATIVE

end CashTransferFormula

end

#print axioms CashTransferFormula.transfer_linear
#print axioms CashTransferFormula.transfer_antitone
#print axioms CashTransferFormula.transfer_le_max
#print axioms CashTransferFormula.max_eq
