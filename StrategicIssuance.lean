/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import SecondaryTrading

/-!
# An issuer that chooses the issue price (Stage 1031)

Stage 887 left bidders with market power out, and took the issue price as the one at which
price-taking buyers buy. Here the issuer chooses the price. The question is how much value a
price above the fair price moves away from buyers, and whether any other price is free of
transfers.

**Part A. The unit model of Stage 887.** A firm worth `V₀` has one unit outstanding, issues
`γ` new units, sells `λ γ` of them at price `p` and grants `(1 - λ) γ` equally. After the sale
a unit is worth `v(p) = (V₀ + p λ γ) / (1 + γ)`. Write `d = 1 + (1 - λ) γ` and
`p* = V₀ / d`.

* `buyerGain`, `holderGain`, `grantValue`: what the buyers of the sold units, the holder of
  the old unit and the grant recipients gain. `gains_sum_zero`: the three add up to zero.
* `buyerGain_eq`: `buyerGain = -λ γ d (p - p*) / (1 + γ)`. Every unit of price above `p*`
  moves `λ γ d / (1 + γ)` of value away from buyers.
* `transfer_free_iff`: for `λ γ > 0` the buyers' gain is zero exactly at `p = p*`.
  `above_transfers`: above `p*` buyers lose, and the holder and the grant recipients gain
  exactly that amount.
* `holderGain_strictMono`: the holder's gain rises strictly with the price.
* `no_monopoly_optimum` (**NEGATIVE**): against captive buyers, who buy `λ γ` units at any
  price, the issuer has no best price. Every price is beaten by a higher one.
* `budget_monopoly`: against captive buyers with total budget `B`, the issuer's unique best
  price is Stage 884's clearing price `B / (λ γ)`. `budget_extraction`: the value it moves from
  buyers is `(B d - λ γ V₀) / (1 + γ)`, positive exactly when `B > λ γ p*`.
* `price_taking_no_power`: against price-taking buyers (Stage 887), any price at which a
  positive purchase is optimal is `p*`, and there the buyers' gain is zero. Market power moves
  value only from buyers who do not optimise against the price.
* `buyers_cannot_resell`: above `p*`, buyers of new units are poorer than if they had not
  bought, valuing units at the post-issue secondary price (Stage 1030's `issue_dominated`).

**Part B. Households of Stage 884, all new units sold (`λ = 1`).** Bids `b` with total
`B = γ p > 0`, so `p` is the clearing price. Household `h` holds share `s_h` and buys the
fraction `u_h = b_h / B` of the new units.

* `transfer_one_formula`: its value transfer is `T_h = γ (V₀ - p) (u_h - s_h) / (1 + γ)`.
* `fair_unique_one`: if some household buys a fraction of the new units other than its share,
  every transfer is zero exactly at `p = V₀`. So the fair price is the unique transfer-free
  price. At `p = V₀` this is Stage 884's `fair_sale_neutral`.
* `outsider_loses`, `insider_gains`: above `V₀`, an outside buyer (`s_h = 0`, `b_h > 0`) loses
  and a holder that does not buy (`s_h > 0`, `b_h = 0`) gains.
* `models_agree`: an outsider that buys all new units has the Part A buyers' gain as its
  transfer.
* `grant_no_free_price` (**NEGATIVE**): with an equal grant (`λ < 1`) and `γ > 0`, a household
  that holds nothing and bids nothing receives a positive transfer at every price. No price
  makes every transfer zero. Stage 1013's `grant_transfer` gives the size at the fair price.

Status: **PROVED** for the claims above, with the two **NEGATIVE** results as labelled.

**Not claimed here.** An equilibrium of a game between an issuer and strategic buyers, buyers
with downward-sloping demand from heterogeneous values, and repeated issues where the issuer's
reputation matters. Here buyers are either captive or price takers.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace StrategicIssuance
open NoArbitrageIssue

/-! ## Part A. The unit model -/

/-- What the buyers of the `λ γ` sold units gain. -/
def buyerGain (V0 γ lam p : ℝ) : ℝ := lam * γ * (unitValue V0 γ lam p - p)

/-- What the holder of the one old unit gains. -/
def holderGain (V0 γ lam p : ℝ) : ℝ := unitValue V0 γ lam p - V0

/-- The value of the granted units. -/
def grantValue (V0 γ lam p : ℝ) : ℝ := (1 - lam) * γ * unitValue V0 γ lam p

/-- **Issuance moves value, it does not create it.** -/
theorem gains_sum_zero (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) :
    buyerGain V0 γ lam p + holderGain V0 γ lam p + grantValue V0 γ lam p = 0 := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  unfold buyerGain holderGain grantValue unitValue
  field_simp
  ring

/-- **The buyers' gain, exactly.** -/
theorem buyerGain_eq (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) :
    buyerGain V0 γ lam p =
      -(lam * γ * (1 + (1 - lam) * γ) * (p - pstar V0 γ lam) / (1 + γ)) := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hd := denom_pos γ lam hγ hl1
  unfold buyerGain
  rw [unitValue_sub V0 γ lam p hγ, pstar]
  field_simp
  ring

/-- **The no-arbitrage price is the unique price free of transfers to or from buyers.** -/
theorem transfer_free_iff (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1)
    (hlg : 0 < lam * γ) : buyerGain V0 γ lam p = 0 ↔ p = pstar V0 γ lam := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hd := denom_pos γ lam hγ hl1
  rw [buyerGain_eq V0 γ lam p hγ hl1, neg_eq_zero, div_eq_zero_iff]
  have hc : 0 < lam * γ * (1 + (1 - lam) * γ) := mul_pos hlg hd
  constructor
  · rintro (h | h)
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hc.ne'
      · linarith
    · exact absurd h h1γ.ne'
  · intro h
    left
    rw [h, sub_self, mul_zero]

/-- **Above the no-arbitrage price, value moves from buyers to the holder and grantees.** -/
theorem above_transfers (V0 γ lam p : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) (hlg : 0 < lam * γ)
    (hp : pstar V0 γ lam < p) :
    buyerGain V0 γ lam p < 0 ∧
      holderGain V0 γ lam p + grantValue V0 γ lam p = -buyerGain V0 γ lam p := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hd := denom_pos γ lam hγ hl1
  refine ⟨?_, by linarith [gains_sum_zero V0 γ lam p hγ]⟩
  rw [buyerGain_eq V0 γ lam p hγ hl1, neg_lt_zero]
  apply div_pos _ h1γ
  exact mul_pos (mul_pos hlg hd) (by linarith)

/-- The holder's gain rises strictly with the price. -/
theorem holderGain_strictMono (V0 γ lam : ℝ) (hγ : 0 ≤ γ) (hlg : 0 < lam * γ) :
    StrictMono (holderGain V0 γ lam) := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  intro p q hpq
  unfold holderGain unitValue
  have : (V0 + p * lam * γ) / (1 + γ) < (V0 + q * lam * γ) / (1 + γ) := by
    rw [div_lt_div_iff_of_pos_right h1γ]
    nlinarith
  linarith

/-- **NEGATIVE: against captive buyers there is no best price.** -/
theorem no_monopoly_optimum (V0 γ lam : ℝ) (hγ : 0 ≤ γ) (hlg : 0 < lam * γ) :
    ¬ ∃ p, ∀ q, holderGain V0 γ lam q ≤ holderGain V0 γ lam p := by
  rintro ⟨p, hp⟩
  have := holderGain_strictMono V0 γ lam hγ hlg (lt_add_one p)
  linarith [hp (p + 1)]

/-- **Against a budget, the best price is the clearing price of Stage 884.** -/
theorem budget_monopoly {I : Type*} [Fintype I] (V0 γ lam : ℝ) (b : I → ℝ) (hγ : 0 ≤ γ)
    (hlg : 0 < lam * γ) :
    PricedVote.clearPrice γ lam b * (lam * γ) = ∑ j, b j ∧
      ∀ p, 0 ≤ p → p * (lam * γ) ≤ ∑ j, b j → p ≠ PricedVote.clearPrice γ lam b →
        holderGain V0 γ lam p < holderGain V0 γ lam (PricedVote.clearPrice γ lam b) := by
  have hc : PricedVote.clearPrice γ lam b * (lam * γ) = ∑ j, b j := by
    unfold PricedVote.clearPrice
    rw [div_mul_cancel₀ _ hlg.ne']
  refine ⟨hc, fun p _ hp hne => ?_⟩
  apply holderGain_strictMono V0 γ lam hγ hlg
  have hle : p ≤ PricedVote.clearPrice γ lam b := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.mp h) hlg
    linarith
  exact lt_of_le_of_ne hle hne

/-- **The value moved from buyers by the budget-exhausting price.** -/
theorem budget_extraction {I : Type*} [Fintype I] (V0 γ lam : ℝ) (b : I → ℝ) (hγ : 0 ≤ γ)
    (hl1 : lam ≤ 1) (hlg : 0 < lam * γ) :
    -buyerGain V0 γ lam (PricedVote.clearPrice γ lam b) =
        ((∑ j, b j) * (1 + (1 - lam) * γ) - lam * γ * V0) / (1 + γ) ∧
      (0 < -buyerGain V0 γ lam (PricedVote.clearPrice γ lam b) ↔
        lam * γ * pstar V0 γ lam < ∑ j, b j) := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hd := denom_pos γ lam hγ hl1
  have e : -buyerGain V0 γ lam (PricedVote.clearPrice γ lam b) =
      ((∑ j, b j) * (1 + (1 - lam) * γ) - lam * γ * V0) / (1 + γ) := by
    have hl0 : lam ≠ 0 := by rintro rfl; simp at hlg
    have hγ0 : γ ≠ 0 := by rintro rfl; simp at hlg
    rw [buyerGain_eq V0 γ lam _ hγ hl1, neg_neg, pstar, PricedVote.clearPrice]
    field_simp
  refine ⟨e, ?_⟩
  rw [e, div_pos_iff_of_pos_right h1γ, sub_pos, pstar]
  constructor
  · intro h
    rw [mul_div_assoc', div_lt_iff₀ hd]
    linarith
  · intro h
    rw [mul_div_assoc', div_lt_iff₀ hd] at h
    linarith

/-- **Price-taking buyers leave the issuer no power over value.** -/
theorem price_taking_no_power (V0 γ lam p u0 : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) (hu0 : 0 < u0)
    (hbest : ∀ u, 0 ≤ u → gain V0 γ lam p u ≤ gain V0 γ lam p u0) :
    p = pstar V0 γ lam ∧ buyerGain V0 γ lam p = 0 := by
  have h := optimal_interior_price V0 γ lam p u0 hγ hl1 hu0 hbest
  refine ⟨h, ?_⟩
  unfold buyerGain
  rw [h, unitValue_pstar V0 γ lam hγ hl1, sub_self, mul_zero]

/-- **Above the no-arbitrage price, buyers of new units cannot recover by reselling.** -/
theorem buyers_cannot_resell (V0 γ lam p m s u : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1)
    (hp : pstar V0 γ lam < p) (hu : 0 < u) :
    SecondaryTrading.wealth (unitValue V0 γ lam p) p m s u < m + s * unitValue V0 γ lam p :=
  SecondaryTrading.issue_dominated V0 γ lam p m s u hγ hl1 hp hu

/-! ## Part B. Households of Stage 884 -/

variable {I : Type*} [Fintype I]

/-- **The value transfer with all new units sold.** -/
theorem transfer_one_formula (γ V0 p : ℝ) (s b : I → ℝ) (hγ : 0 ≤ γ)
    (hB : ∑ j, b j = γ * p) (hBpos : 0 < ∑ j, b j) (h : I) :
    PricedVote.transfer γ 1 V0 s b h =
      γ * (V0 - p) * (b h / ∑ j, b j - s h) / (1 + γ) := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  unfold PricedVote.transfer PricedVote.pricedIssue
  set u := b h / ∑ j, b j with hu
  have hbh : b h = u * ∑ j, b j := by rw [hu, div_mul_cancel₀ _ hBpos.ne']
  rw [hbh, hB]
  field_simp
  ring

/-- **The fair price is the unique transfer-free price.** -/
theorem fair_unique_one (γ V0 p : ℝ) (s b : I → ℝ) (hγ : 0 < γ) (hB : ∑ j, b j = γ * p)
    (hBpos : 0 < ∑ j, b j) (h0 : I) (hh0 : b h0 / ∑ j, b j ≠ s h0) :
    (∀ h, PricedVote.transfer γ 1 V0 s b h = 0) ↔ p = V0 := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  constructor
  · intro hall
    have e := hall h0
    rw [transfer_one_formula γ V0 p s b hγ.le hB hBpos h0, div_eq_zero_iff] at e
    rcases e with e | e
    · rcases mul_eq_zero.1 e with e | e
      · rcases mul_eq_zero.1 e with e | e
        · exact absurd e hγ.ne'
        · linarith
      · exact absurd (sub_eq_zero.1 e) hh0
    · exact absurd e h1γ.ne'
  · intro hp h
    rw [transfer_one_formula γ V0 p s b hγ.le hB hBpos h, hp]
    ring

/-- Above the fair price an outside buyer loses. -/
theorem outsider_loses (γ V0 p : ℝ) (s b : I → ℝ) (hγ : 0 < γ) (hB : ∑ j, b j = γ * p)
    (hBpos : 0 < ∑ j, b j) (h : I) (hs : s h = 0) (hb : 0 < b h) (hp : V0 < p) :
    PricedVote.transfer γ 1 V0 s b h < 0 := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  rw [transfer_one_formula γ V0 p s b hγ.le hB hBpos h, hs, sub_zero]
  apply div_neg_of_neg_of_pos _ h1γ
  have hu : 0 < b h / ∑ j, b j := div_pos hb hBpos
  have : γ * (V0 - p) < 0 := mul_neg_of_pos_of_neg hγ (by linarith)
  exact mul_neg_of_neg_of_pos this hu

/-- Above the fair price a holder that does not buy gains. -/
theorem insider_gains (γ V0 p : ℝ) (s b : I → ℝ) (hγ : 0 < γ) (hB : ∑ j, b j = γ * p)
    (hBpos : 0 < ∑ j, b j) (h : I) (hs : 0 < s h) (hb : b h = 0) (hp : V0 < p) :
    0 < PricedVote.transfer γ 1 V0 s b h := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  rw [transfer_one_formula γ V0 p s b hγ.le hB hBpos h, hb, zero_div, zero_sub]
  apply div_pos _ h1γ
  have : γ * (V0 - p) < 0 := mul_neg_of_pos_of_neg hγ (by linarith)
  nlinarith

/-- **The two models agree.** -/
theorem models_agree (γ V0 p : ℝ) (s b : I → ℝ) (hγ : 0 ≤ γ) (hB : ∑ j, b j = γ * p)
    (hBpos : 0 < ∑ j, b j) (h : I) (hs : s h = 0) (hall : b h = ∑ j, b j) :
    PricedVote.transfer γ 1 V0 s b h = buyerGain V0 γ 1 p := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  rw [transfer_one_formula γ V0 p s b hγ hB hBpos h, hs, hall, div_self hBpos.ne']
  unfold buyerGain unitValue
  field_simp
  ring

/-- **NEGATIVE: with an equal grant no price is free of transfers.** -/
theorem grant_no_free_price [Nonempty I] (γ lam V0 : ℝ) (s b : I → ℝ) (hγ : 0 < γ)
    (hl1 : lam < 1) (hV : 0 < V0) (hb0 : ∀ j, 0 ≤ b j) (h : I) (hs : s h = 0)
    (hb : b h = 0) : 0 < PricedVote.transfer γ lam V0 s b h := by
  have hn := VotedOwnership.card_pos_real (I := I)
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hB : 0 ≤ ∑ j, b j := sum_nonneg (fun j _ => hb0 j)
  unfold PricedVote.transfer PricedVote.pricedIssue
  rw [hs, hb, zero_div, mul_zero, add_zero, zero_add, zero_mul, sub_zero, sub_zero]
  apply mul_pos _ (by linarith)
  apply div_pos _ h1γ
  exact div_pos (mul_pos (by linarith) hγ) hn

end StrategicIssuance

end

#print axioms StrategicIssuance.gains_sum_zero
#print axioms StrategicIssuance.buyerGain_eq
#print axioms StrategicIssuance.transfer_free_iff
#print axioms StrategicIssuance.above_transfers
#print axioms StrategicIssuance.holderGain_strictMono
#print axioms StrategicIssuance.no_monopoly_optimum
#print axioms StrategicIssuance.budget_monopoly
#print axioms StrategicIssuance.budget_extraction
#print axioms StrategicIssuance.price_taking_no_power
#print axioms StrategicIssuance.buyers_cannot_resell
#print axioms StrategicIssuance.transfer_one_formula
#print axioms StrategicIssuance.fair_unique_one
#print axioms StrategicIssuance.outsider_loses
#print axioms StrategicIssuance.insider_gains
#print axioms StrategicIssuance.models_agree
#print axioms StrategicIssuance.grant_no_free_price
