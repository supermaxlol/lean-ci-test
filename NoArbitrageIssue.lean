/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib

/-!
# Bids chosen given the price: the no-arbitrage issue price (Stage 887)

Stage 884 sold the pro-rata part of issuance at a price. The bids were a fixed rule. Here bidders
choose how much to buy, taking the price as given.

A firm worth `V₀ > 0` has one unit outstanding. It issues `γ ≥ 0` new units. It sells `λ γ` of
them at price `p` and grants `(1 - λ) γ` equally. The cash raised stays in the firm. After the
sale each unit is worth `v(p) = (V₀ + p λ γ) / (1 + γ)`. Buying `u` units gains `u (v(p) - p)`.

* `unitValue_sub`: `v(p) - p = (V₀ - p (1 + (1 - λ) γ)) / (1 + γ)`.
* `noArb_iff`: `v(p) = p` exactly at `p* = V₀ / (1 + (1 - λ) γ)`.
* `below_profitable`, `above_unprofitable`: below `p*` buying gains, above it buying loses.
* `optimal_interior_price`: if some positive purchase is a best choice among all non-negative
  purchases, the price is `p*`. So `p*` is the only price at which price-taking bidders buy a
  positive, finite amount.
* `pstar_le`, `pstar_lt`: `p* ≤ V₀`, with equality only when `λ = 1` (or `γ = 0`). With an equal
  grant, new units sell at a discount.
* `dilution_equals_grant`: at `p*`, what existing holders lose in value, `V₀ - p*`, equals the
  value of the grant, `(1 - λ) γ p*`. Buyers neither gain nor lose. The grant is the whole
  transfer.

Stage 884's "fair price" `Σ b = λ γ V₀` is `p* = V₀` only when `λ = 1`. For `λ < 1` the
no-arbitrage price is lower.

**Not claimed.** Bidders with market power, borrowing limits on bidders, and uncertainty about
the firm's value.
-/

noncomputable section

namespace NoArbitrageIssue

/-- Value of one unit after the sale at price `p`. -/
def unitValue (V0 γ lam p : ℝ) : ℝ := (V0 + p * lam * γ) / (1 + γ)

/-- The no-arbitrage issue price. -/
def pstar (V0 γ lam : ℝ) : ℝ := V0 / (1 + (1 - lam) * γ)

/-- Gain from buying `u` units at price `p`. -/
def gain (V0 γ lam p u : ℝ) : ℝ := u * (unitValue V0 γ lam p - p)

theorem unitValue_sub (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) :
    unitValue V0 γ lam p - p = (V0 - p * (1 + (1 - lam) * γ)) / (1 + γ) := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  unfold unitValue
  field_simp
  ring

theorem denom_pos (γ lam : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) : 0 < 1 + (1 - lam) * γ := by
  nlinarith

theorem noArb_iff (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) :
    unitValue V0 γ lam p = p ↔ p = pstar V0 γ lam := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hd := denom_pos γ lam hγ hl1
  rw [← sub_eq_zero, unitValue_sub V0 γ lam p hγ, div_eq_zero_iff, pstar,
    eq_div_iff hd.ne']
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h h1γ.ne'
  · intro h
    left
    linarith

theorem below_profitable (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1)
    (hp : p < pstar V0 γ lam) : p < unitValue V0 γ lam p := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hd := denom_pos γ lam hγ hl1
  have h := sub_pos.2 ((lt_div_iff₀ hd).1 hp)
  have := unitValue_sub V0 γ lam p hγ
  have : 0 < unitValue V0 γ lam p - p := by rw [this]; exact div_pos h h1γ
  linarith

theorem above_unprofitable (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1)
    (hp : pstar V0 γ lam < p) : unitValue V0 γ lam p < p := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hd := denom_pos γ lam hγ hl1
  have h := sub_neg.2 ((div_lt_iff₀ hd).1 hp)
  have := unitValue_sub V0 γ lam p hγ
  have : unitValue V0 γ lam p - p < 0 := by rw [this]; exact div_neg_of_neg_of_pos h h1γ
  linarith

/-- **Only the no-arbitrage price supports a positive best purchase.** -/
theorem optimal_interior_price (V0 γ lam p u0 : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1)
    (hu0 : 0 < u0) (hbest : ∀ u, 0 ≤ u → gain V0 γ lam p u ≤ gain V0 γ lam p u0) :
    p = pstar V0 γ lam := by
  rcases lt_trichotomy p (pstar V0 γ lam) with h | h | h
  · have hv := below_profitable V0 γ lam p hγ hl1 h
    have := hbest (2 * u0) (by linarith)
    unfold gain at this
    nlinarith
  · exact h
  · have hv := above_unprofitable V0 γ lam p hγ hl1 h
    have := hbest 0 le_rfl
    unfold gain at this
    nlinarith

theorem pstar_le (V0 γ lam : ℝ) (hV : 0 < V0) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) :
    pstar V0 γ lam ≤ V0 := by
  unfold pstar
  rw [div_le_iff₀ (denom_pos γ lam hγ hl1)]
  nlinarith [mul_nonneg (mul_nonneg hV.le (sub_nonneg.2 hl1)) hγ]

theorem pstar_lt (V0 γ lam : ℝ) (hV : 0 < V0) (hγ : 0 < γ) (hl1 : lam < 1) :
    pstar V0 γ lam < V0 := by
  unfold pstar
  rw [div_lt_iff₀ (denom_pos γ lam hγ.le hl1.le)]
  have : 0 < (1 - lam) * γ := mul_pos (by linarith) hγ
  nlinarith

theorem pstar_one (V0 γ : ℝ) : pstar V0 γ 1 = V0 := by
  unfold pstar
  simp

/-- At the no-arbitrage price, holders' loss equals the value of the grant. -/
theorem dilution_equals_grant (V0 γ lam : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) :
    V0 - pstar V0 γ lam = (1 - lam) * γ * pstar V0 γ lam := by
  have hd := denom_pos γ lam hγ hl1
  unfold pstar
  field_simp
  ring

/-- At the no-arbitrage price the post-sale unit value equals the price. -/
theorem unitValue_pstar (V0 γ lam : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) :
    unitValue V0 γ lam (pstar V0 γ lam) = pstar V0 γ lam :=
  (noArb_iff V0 γ lam _ hγ hl1).2 rfl


/-- Batch H witness and composition: firm value `3`, issue size `1`
and sold fraction `1 / 2` give no-arbitrage price `2`. The headlines
`noArb_iff`, `below_profitable`, `above_unprofitable` and
`dilution_equals_grant` are applied at prices `1`, `2` and `3`. -/
theorem no_arbitrage_witness_composition :
    unitValue 3 1 (1 / 2) 2 = 2 ∧
      (1 : ℝ) < unitValue 3 1 (1 / 2) 1 ∧
      unitValue 3 1 (1 / 2) 3 < 3 ∧
      (3 : ℝ) - pstar 3 1 (1 / 2) = (1 - 1 / 2) * 1 * pstar 3 1 (1 / 2) := by
  have hpstar : pstar 3 1 (1 / 2) = 2 := by
    unfold pstar
    norm_num
  refine ⟨?_, ?_, ?_, dilution_equals_grant 3 1 (1 / 2)
    (by norm_num) (by norm_num)⟩
  · have h := (noArb_iff 3 1 (1 / 2) 2 (by norm_num) (by norm_num)).2
    rw [hpstar] at h
    exact h rfl
  · have h := below_profitable 3 1 (1 / 2) 1 (by norm_num)
      (by norm_num) (by rw [hpstar]; norm_num)
    exact h
  · have h := above_unprofitable 3 1 (1 / 2) 3 (by norm_num)
      (by norm_num) (by rw [hpstar]; norm_num)
    exact h

/-- Batch H NEGATIVE: dropping `lam <= 1` in the same issue model,
with sold fraction `3`, a price below the formula price is not
profitable. The sign conclusion of `below_profitable` fails. -/
theorem below_price_not_profitable_without_lam_bound_NEGATIVE :
    ¬ (-4 : ℝ) < unitValue 3 1 3 (-4) := by
  unfold unitValue
  norm_num

#print axioms NoArbitrageIssue.no_arbitrage_witness_composition
#print axioms NoArbitrageIssue.below_price_not_profitable_without_lam_bound_NEGATIVE

end NoArbitrageIssue

end

#print axioms NoArbitrageIssue.unitValue_sub
#print axioms NoArbitrageIssue.denom_pos
#print axioms NoArbitrageIssue.noArb_iff
#print axioms NoArbitrageIssue.below_profitable
#print axioms NoArbitrageIssue.above_unprofitable
#print axioms NoArbitrageIssue.optimal_interior_price
#print axioms NoArbitrageIssue.pstar_le
#print axioms NoArbitrageIssue.pstar_lt
#print axioms NoArbitrageIssue.pstar_one
#print axioms NoArbitrageIssue.dilution_equals_grant
#print axioms NoArbitrageIssue.unitValue_pstar
