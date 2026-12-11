/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import VotedOwnership

/-!
# A price inside the issuance step (Stage 884)

In Stage 882 the pro-rata part of new issuance went to holders in proportion to their shares, at
no price. Here that part is sold. Each date the firm issues `γ` new units per unit outstanding.
The part `(1 - λ) γ` is granted equally. The part `λ γ` is sold for money. Household `h` bids
`b_h ≥ 0`, and total bids are positive.

**Part A. The price clears the sale.** `clearPrice = (Σ b) / (λ γ)`. `price_clears`: it is
positive and sells exactly `λ γ` units. `price_unique`: no other price does. `units_sum`: the
units bought add up to `λ γ`. `priced_simplex`: shares stay a distribution.
`proportional_bids`: when bids are proportional to shares, the priced step is the Stage 882 step.

**Part B. Who gains in value.** Let the firm be worth `V₀` before the sale and `V₁ = V₀ + Σ b`
after it, since the cash raised stays in the firm. A household's value transfer is
`T_h = s'_h V₁ - s_h V₀ - b_h`.
* `transfer_sum_zero`: transfers add up to zero. Issuance moves value, it does not create it.
* `fair_transfer`: at the fair price (price per unit equals value per unit, `Σ b = λ γ V₀`) the
  transfer is `V₀ (1 - λ) γ / (1 + γ) ((1 + λ γ) / n - (s_h + u_h))`, with `u_h` the units bought.
* `fair_sale_neutral`: with `λ = 1` and a fair price, every transfer is zero. Buying at a fair
  price makes no one richer or poorer. All redistribution comes from the equal grant.

**Part C. Patience with a price.** Suppose each household bids the part `β_h` of its dividend,
so bids are `β_h s_h` times a common amount, and all new units are sold (`λ = 1`).
`priced_impatient_vanishes`: if `β_k < β_h`, the share of `k` tends to zero. The ratio of the two
shares falls by at least the fixed factor `(M + γ β_k) / (M + γ β_h) < 1` each date, where
`M = Σ β`. This is the Stage 882 patience result with the price inside the step.

**Not claimed.** Bids chosen optimally given the price (here bids are a fixed rule of patience
and shares), and a price that also clears a secondary market in existing units.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace PricedVote
open VotedOwnership

variable {I : Type*} [Fintype I]

/-! ## Part A. The clearing price -/

/-- The price that sells `λ γ` units for total bids `Σ b`. -/
def clearPrice (γ lam : ℝ) (b : I → ℝ) : ℝ := (∑ j, b j) / (lam * γ)

/-- Issuance with the pro-rata part sold at the clearing price. -/
def pricedIssue (γ lam : ℝ) (s b : I → ℝ) : I → ℝ :=
  fun i => (s i + (1 - lam) * γ / (Fintype.card I : ℝ) + lam * γ * (b i / ∑ j, b j)) / (1 + γ)

theorem price_clears (γ lam : ℝ) (b : I → ℝ) (hγ : 0 < γ) (hl : 0 < lam)
    (hb : 0 < ∑ j, b j) :
    0 < clearPrice γ lam b ∧ clearPrice γ lam b * (lam * γ) = ∑ j, b j := by
  have hlg : 0 < lam * γ := mul_pos hl hγ
  refine ⟨div_pos hb hlg, ?_⟩
  unfold clearPrice
  field_simp

theorem price_unique (γ lam p : ℝ) (b : I → ℝ) (hγ : 0 < γ) (hl : 0 < lam)
    (hp : p * (lam * γ) = ∑ j, b j) : p = clearPrice γ lam b := by
  have hlg : 0 < lam * γ := mul_pos hl hγ
  unfold clearPrice
  rw [← hp]
  field_simp

theorem units_sum (γ lam : ℝ) (b : I → ℝ) (hb : 0 < ∑ j, b j) :
    ∑ i, lam * γ * (b i / ∑ j, b j) = lam * γ := by
  rw [← mul_sum, ← sum_div, div_self hb.ne', mul_one]

theorem priced_simplex [Nonempty I] (γ lam : ℝ) (s b : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hs : Simplex s) (hb0 : ∀ j, 0 ≤ b j) (hb : 0 < ∑ j, b j) :
    Simplex (pricedIssue γ lam s b) := by
  have hn := card_pos_real (I := I)
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  refine ⟨fun i => ?_, ?_⟩
  · unfold pricedIssue
    apply div_nonneg _ h1γ.le
    have h1 : 0 ≤ (1 - lam) * γ / (Fintype.card I : ℝ) :=
      div_nonneg (mul_nonneg (by linarith) hγ) hn.le
    have h2 : 0 ≤ lam * γ * (b i / ∑ j, b j) :=
      mul_nonneg (mul_nonneg hl0 hγ) (div_nonneg (hb0 i) hb.le)
    linarith [hs.1 i]
  · unfold pricedIssue
    rw [← sum_div, sum_add_distrib, sum_add_distrib, units_sum γ lam b hb, hs.2, sum_const,
      card_univ, nsmul_eq_mul]
    field_simp
    ring

theorem proportional_bids [Nonempty I] (γ lam c : ℝ) (s : I → ℝ) (hc : 0 < c)
    (hs : Simplex s) : pricedIssue γ lam s (fun j => c * s j) = issue γ lam s := by
  funext i
  unfold pricedIssue issue
  have hsum : ∑ j, c * s j = c := by rw [← mul_sum, hs.2, mul_one]
  rw [hsum, mul_div_cancel_left₀ _ hc.ne']
  ring

/-! ## Part B. Value transfers -/

/-- Value transfer to `h`: its value after the sale, less its value before, less what it paid. -/
def transfer (γ lam V0 : ℝ) (s b : I → ℝ) (h : I) : ℝ :=
  pricedIssue γ lam s b h * (V0 + ∑ j, b j) - s h * V0 - b h

theorem transfer_sum_zero [Nonempty I] (γ lam V0 : ℝ) (s b : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hs : Simplex s) (hb0 : ∀ j, 0 ≤ b j)
    (hb : 0 < ∑ j, b j) : ∑ h, transfer γ lam V0 s b h = 0 := by
  unfold transfer
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
    (priced_simplex γ lam s b hγ hl0 hl1 hs hb0 hb).2, hs.2]
  ring

theorem fair_transfer [Nonempty I] (γ lam V0 : ℝ) (s b : I → ℝ) (hγ : 0 ≤ γ) (hl : 0 < lam)
    (hb : 0 < ∑ j, b j) (hfair : ∑ j, b j = lam * γ * V0) (h : I) :
    transfer γ lam V0 s b h
      = V0 * (1 - lam) * γ / (1 + γ)
          * ((1 + lam * γ) / (Fintype.card I : ℝ) - (s h + lam * γ * (b h / ∑ j, b j))) := by
  have hn := card_pos_real (I := I)
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  unfold transfer pricedIssue
  set x := b h / ∑ j, b j with hx
  have hbh : b h = x * (lam * γ * V0) := by
    rw [hx, ← hfair, div_mul_cancel₀ _ hb.ne']
  rw [hbh, hfair]
  field_simp
  ring

theorem fair_sale_neutral [Nonempty I] (γ V0 : ℝ) (s b : I → ℝ) (hγ : 0 ≤ γ)
    (hb : 0 < ∑ j, b j) (hfair : ∑ j, b j = 1 * γ * V0) (h : I) :
    transfer γ 1 V0 s b h = 0 := by
  rw [fair_transfer γ 1 V0 s b hγ one_pos hb hfair h]
  ring

/-! ## Part C. Patient bidders with a price -/

/-- All new units sold, each household bidding `β_h s_h` times a common amount. -/
def patienceIssue (γ : ℝ) (β s : I → ℝ) : I → ℝ :=
  fun i => (s i + γ * (β i * s i / ∑ j, β j * s j)) / (1 + γ)

theorem patienceIssue_eq (γ : ℝ) (β s : I → ℝ) :
    patienceIssue γ β s = pricedIssue γ 1 s (fun j => β j * s j) := by
  funext i
  unfold patienceIssue pricedIssue
  ring

def patiencePath (γ : ℝ) (β s0 : I → ℝ) : ℕ → I → ℝ
  | 0 => s0
  | t + 1 => patienceIssue γ β (patiencePath γ β s0 t)

theorem patience_form (γ : ℝ) (β s : I → ℝ) (hγ : 0 ≤ γ) (hB : 0 < ∑ j, β j * s j) (i : I) :
    patienceIssue γ β s i
      = s i * ((∑ j, β j * s j) + γ * β i) / ((∑ j, β j * s j) * (1 + γ)) := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  unfold patienceIssue
  field_simp

theorem patience_pos_sum [Nonempty I] (γ : ℝ) (β s : I → ℝ) (hγ : 0 ≤ γ) (hβ : ∀ j, 0 < β j)
    (hs : ∀ j, 0 < s j) (hsum : ∑ j, s j = 1) :
    (∀ j, 0 < patienceIssue γ β s j) ∧ ∑ j, patienceIssue γ β s j = 1 := by
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hB : 0 < ∑ j, β j * s j :=
    sum_pos (fun j _ => mul_pos (hβ j) (hs j)) univ_nonempty
  refine ⟨fun j => ?_, ?_⟩
  · unfold patienceIssue
    have : 0 ≤ γ * (β j * s j / ∑ j, β j * s j) :=
      mul_nonneg hγ (div_nonneg (mul_pos (hβ j) (hs j)).le hB.le)
    exact div_pos (by linarith [hs j]) h1γ
  · unfold patienceIssue
    rw [← sum_div, sum_add_distrib, ← mul_sum, ← sum_div, div_self hB.ne', hsum, mul_one,
      div_self h1γ.ne']

theorem patiencePath_pos_sum [Nonempty I] (γ : ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hβ : ∀ j, 0 < β j) (hs0 : ∀ j, 0 < s0 j) (hsum : ∑ j, s0 j = 1) (t : ℕ) :
    (∀ j, 0 < patiencePath γ β s0 t j) ∧ ∑ j, patiencePath γ β s0 t j = 1 := by
  induction t with
  | zero => exact ⟨hs0, hsum⟩
  | succ t ih => exact patience_pos_sum γ β _ hγ hβ ih.1 ih.2

/-- **Impatient bidders vanish under a priced sale.** -/
theorem priced_impatient_vanishes [Nonempty I] (γ : ℝ) (β s0 : I → ℝ) (hγ : 0 < γ)
    (hβ : ∀ j, 0 < β j) (hs0 : ∀ j, 0 < s0 j) (hsum : ∑ j, s0 j = 1) (h k : I)
    (hhk : β k < β h) :
    Tendsto (fun t : ℕ => patiencePath γ β s0 t k) atTop (𝓝 0) := by
  set M := ∑ j, β j with hM
  have hM0 : 0 < M := sum_pos (fun j _ => hβ j) univ_nonempty
  set q := (M + γ * β k) / (M + γ * β h) with hq
  have hqh : 0 < M + γ * β h := by nlinarith [hβ h]
  have hqk : 0 < M + γ * β k := by nlinarith [hβ k]
  have hq0 : 0 ≤ q := (div_pos hqk hqh).le
  have hq1 : q < 1 := (div_lt_one hqh).2 (by nlinarith)
  have inv := patiencePath_pos_sum γ β s0 hγ.le hβ hs0 hsum
  -- the ratio of the two shares falls by at least `q` each date
  have hstep : ∀ t, patiencePath γ β s0 (t + 1) k / patiencePath γ β s0 (t + 1) h
      ≤ q * (patiencePath γ β s0 t k / patiencePath γ β s0 t h) := by
    intro t
    set s := patiencePath γ β s0 t with hsdef
    have hspos := (inv t).1
    have hB : 0 < ∑ j, β j * s j := sum_pos (fun j _ => mul_pos (hβ j) (hspos j)) univ_nonempty
    have hBM : ∑ j, β j * s j ≤ M := by
      rw [hM]
      refine sum_le_sum fun j _ => ?_
      have hsj : s j ≤ 1 := by
        rw [← (inv t).2]
        exact single_le_sum (fun i _ => (hspos i).le) (mem_univ j)
      nlinarith [hβ j]
    show patienceIssue γ β s k / patienceIssue γ β s h ≤ q * (s k / s h)
    rw [patience_form γ β s hγ.le hB k, patience_form γ β s hγ.le hB h]
    have hsh := hspos h
    have hsk := hspos k
    have h1γ : (0 : ℝ) < 1 + γ := by linarith
    have e : s k * ((∑ j, β j * s j) + γ * β k) / ((∑ j, β j * s j) * (1 + γ))
        / (s h * ((∑ j, β j * s j) + γ * β h) / ((∑ j, β j * s j) * (1 + γ)))
        = (s k / s h) * (((∑ j, β j * s j) + γ * β k) / ((∑ j, β j * s j) + γ * β h)) := by
      have : 0 < (∑ j, β j * s j) + γ * β h := by nlinarith [hβ h]
      field_simp
    rw [e, mul_comm q]
    apply mul_le_mul_of_nonneg_left _ (div_pos hsk hsh).le
    rw [hq, div_le_div_iff₀ (by nlinarith [hβ h]) hqh]
    have hab : γ * β k ≤ γ * β h := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hBM)]
  have hratio : ∀ t, patiencePath γ β s0 t k / patiencePath γ β s0 t h
      ≤ q ^ t * (s0 k / s0 h) := by
    intro t
    induction t with
    | zero => simp [patiencePath]
    | succ t ih =>
      calc _ ≤ q * (patiencePath γ β s0 t k / patiencePath γ β s0 t h) := hstep t
        _ ≤ q * (q ^ t * (s0 k / s0 h)) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (t + 1) * (s0 k / s0 h) := by ring
  have hlim : Tendsto (fun t : ℕ => q ^ t * (s0 k / s0 h)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (s0 k / s0 h)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun t => ((inv t).1 k).le) (fun t => ?_)
  have hh1 : patiencePath γ β s0 t h ≤ 1 := by
    rw [← (inv t).2]
    exact single_le_sum (fun i _ => ((inv t).1 i).le) (mem_univ h)
  exact (le_div_self ((inv t).1 k).le ((inv t).1 h) hh1).trans (hratio t)

end PricedVote

end

#print axioms PricedVote.price_clears
#print axioms PricedVote.price_unique
#print axioms PricedVote.units_sum
#print axioms PricedVote.priced_simplex
#print axioms PricedVote.proportional_bids
#print axioms PricedVote.transfer_sum_zero
#print axioms PricedVote.fair_transfer
#print axioms PricedVote.fair_sale_neutral
#print axioms PricedVote.patienceIssue_eq
#print axioms PricedVote.patience_form
#print axioms PricedVote.patience_pos_sum
#print axioms PricedVote.patiencePath_pos_sum
#print axioms PricedVote.priced_impatient_vanishes
