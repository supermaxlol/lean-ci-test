/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import NoArbitrageIssue
import VotedPricedIssuance

/-!
# Secondary trading of ownership units from household choice (Stage 1030)

Stage 884 left open a price that also clears a secondary market in existing units. Stage 887
derived the issue price from price-taking bidders. This stage derives the secondary price of
existing units the same way, from each household's own choice of trade, and links it to the
issue price.

**Setting.** A unit is worth `v`. Household `i` has cash `m_i ≥ 0` and `s_i ≥ 0` units. It
buys `z_i` units at price `p > 0` (sells if `z_i < 0`). Its end wealth is
`m_i - p z_i + (s_i + z_i) v` (`wealth`). Trades are `Feasible` when there is no short sale
(`z_i ≥ -s_i`) and no borrowing (`p z_i ≤ m_i`). A trade is `Optimal` when it is feasible
and no feasible trade gives more wealth.

**One household.**

* `wealth_eq`: wealth is `m + s v + z (v - p)`. `wealth_gain`: the last term is Stage 887's
  `gain` with no new units (`γ = 0`), where `unitValue = pstar = v` (`unitValue_zero`,
  `pstar_zero`).
* `fair_no_gain`: at `p = v` every trade leaves wealth unchanged, and every feasible trade is
  optimal (`fair_all_optimal`).
* `below_unique`: for `p < v` the unique optimal trade is to spend all cash, `z = m / p`.
  `above_unique`: for `p > v` it is to sell every unit, `z = -s`.
* `buy_interior_price`: if a positive purchase is best among all purchases, then `p = v`
  (Stage 887's `optimal_interior_price` at `γ = 0`). `sell_interior_price`: the same for a
  positive sale.

**The market.** `Clears v p m s z`: every `z_i` is optimal and `Σ z = 0`.

* `trade_sum_zero`: at any clearing profile the gains `z_i (v - p)` add up to zero. Trade
  moves value, it does not create it.
* `clearing_iff`: with some cash (`Σ m > 0`) and some units (`Σ s > 0`), a clearing profile
  exists exactly at `p = v`. Below value every household buys and nobody sells. Above value
  every household sells and nobody buys.
* `clears_no_gain`: at any clearing profile no household gains or loses from trade.

**Secondary market and issue together.**

* `law_one_price`: after an issue at Stage 887's no-arbitrage price `p*`, the value of a unit,
  and so the clearing secondary price, is `p*`. Secondary trades at it are neutral.
* `fair_issue_keeps_price`: with every new unit sold (`λ = 1`), `p* = V₀`, so a fair issue
  leaves the secondary price at `V₀`.
* `round_trip`: if the issue price is below `p*`, buying `u > 0` new units and valuing them at
  the post-issue secondary price gains `u (v(p) - p) > 0`, an arbitrage. `issue_dominated`: if
  it is above `p*`, buying new units leaves the buyer poorer than not buying.
* `fair_issue_then_trade`: Stage 884's fair sale with `λ = 1` moves no value
  (`fair_sale_neutral`), and secondary trades of the resulting shares at the post-issue firm
  value move none either. The whole sequence is value-neutral for every household.

Status: **PROVED** for the claims above.

**Not claimed here.** Risk-neutral households who agree on `v`. With that, trade happens only
because households are indifferent at `v`. Trade driven by risk sharing or by different beliefs,
frictions (Stage 710 covers spreads), and borrowing to buy units are not covered.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace SecondaryTrading

/-- End wealth after buying `z` units at price `p`, each worth `v`. -/
def wealth (v p m s z : ℝ) : ℝ := m - p * z + (s + z) * v

/-- No short sale, no borrowing. -/
def Feasible (p m s z : ℝ) : Prop := -s ≤ z ∧ p * z ≤ m

/-- A feasible trade that no feasible trade beats. -/
def Optimal (v p m s z : ℝ) : Prop :=
  Feasible p m s z ∧ ∀ z', Feasible p m s z' → wealth v p m s z' ≤ wealth v p m s z

/-! ## One household -/

theorem wealth_eq (v p m s z : ℝ) : wealth v p m s z = m + s * v + z * (v - p) := by
  unfold wealth; ring

theorem unitValue_zero (v lam p : ℝ) : NoArbitrageIssue.unitValue v 0 lam p = v := by
  unfold NoArbitrageIssue.unitValue; simp

theorem pstar_zero (v lam : ℝ) : NoArbitrageIssue.pstar v 0 lam = v := by
  unfold NoArbitrageIssue.pstar; simp

/-- The gain from trade is Stage 887's gain with no new units. -/
theorem wealth_gain (v p m s z lam : ℝ) :
    wealth v p m s z = m + s * v + NoArbitrageIssue.gain v 0 lam p z := by
  rw [wealth_eq, NoArbitrageIssue.gain, unitValue_zero]

/-- **At the fair price no trade gains or loses.** -/
theorem fair_no_gain (v m s z : ℝ) : wealth v v m s z = m + s * v := by
  rw [wealth_eq]; ring

theorem fair_all_optimal (v m s z : ℝ) (hz : Feasible v m s z) : Optimal v v m s z :=
  ⟨hz, fun z' _ => by rw [fair_no_gain, fair_no_gain]⟩

/-- **Below value: spend all cash.** -/
theorem below_unique (v p m s z : ℝ) (hp : 0 < p) (hpv : p < v) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    Optimal v p m s z ↔ z = m / p := by
  have hfe : Feasible p m s (m / p) :=
    ⟨by have := div_nonneg hm hp.le; linarith, by rw [mul_div_cancel₀ _ hp.ne']⟩
  have hle : ∀ z', Feasible p m s z' → z' ≤ m / p := fun z' hz' =>
    (le_div_iff₀ hp).2 (by linarith [hz'.2])
  constructor
  · rintro ⟨hz, hbest⟩
    have h1 := hbest _ hfe
    rw [wealth_eq, wealth_eq] at h1
    have h2 : m / p ≤ z := by nlinarith
    linarith [hle z hz]
  · rintro rfl
    refine ⟨hfe, fun z' hz' => ?_⟩
    rw [wealth_eq, wealth_eq]
    nlinarith [hle z' hz']

/-- **Above value: sell every unit.** -/
theorem above_unique (v p m s z : ℝ) (hp : 0 < p) (hvp : v < p) (hm : 0 ≤ m) (hs : 0 ≤ s) :
    Optimal v p m s z ↔ z = -s := by
  have hfe : Feasible p m s (-s) := ⟨le_rfl, by nlinarith⟩
  constructor
  · rintro ⟨hz, hbest⟩
    have h1 := hbest _ hfe
    rw [wealth_eq, wealth_eq] at h1
    have h2 : z ≤ -s := by nlinarith
    linarith [hz.1]
  · rintro rfl
    refine ⟨hfe, fun z' hz' => ?_⟩
    rw [wealth_eq, wealth_eq]
    nlinarith [hz'.1]

/-- **A positive best purchase forces the fair price** (Stage 887 at `γ = 0`). -/
theorem buy_interior_price (v p m s u0 : ℝ) (hu0 : 0 < u0)
    (hbest : ∀ u, 0 ≤ u → wealth v p m s u ≤ wealth v p m s u0) : p = v := by
  have h := NoArbitrageIssue.optimal_interior_price v 0 1 p u0 le_rfl le_rfl hu0
    (fun u hu => by
      have := hbest u hu
      rw [wealth_gain v p m s u 1, wealth_gain v p m s u0 1] at this
      linarith)
  rwa [pstar_zero] at h

/-- **A positive best sale forces the fair price.** -/
theorem sell_interior_price (v p m s w0 : ℝ) (hw0 : 0 < w0)
    (hbest : ∀ w, 0 ≤ w → wealth v p m s (-w) ≤ wealth v p m s (-w0)) : p = v := by
  rcases lt_trichotomy p v with h | h | h
  · have := hbest 0 le_rfl
    rw [wealth_eq, wealth_eq] at this
    nlinarith
  · exact h
  · have := hbest (2 * w0) (by linarith)
    rw [wealth_eq, wealth_eq] at this
    nlinarith

/-! ## The market -/

variable {I : Type*} [Fintype I]

/-- Every household trades optimally and trades add up to zero. -/
def Clears (v p : ℝ) (m s z : I → ℝ) : Prop :=
  (∀ i, Optimal v p (m i) (s i) (z i)) ∧ ∑ i, z i = 0

omit [Fintype I] in
theorem feasible_zero (p : ℝ) (m s : I → ℝ) (hm : ∀ i, 0 ≤ m i) (hs : ∀ i, 0 ≤ s i) (i : I) :
    Feasible p (m i) (s i) 0 :=
  ⟨by linarith [hs i], by rw [mul_zero]; exact hm i⟩

/-- **Trade moves value, it does not create it.** -/
theorem trade_sum_zero (v p : ℝ) (z : I → ℝ) (hz : ∑ i, z i = 0) :
    ∑ i, z i * (v - p) = 0 := by
  rw [← sum_mul, hz, zero_mul]

/-- **The secondary market clears exactly at the fair price.** -/
theorem clearing_iff (v p : ℝ) (m s : I → ℝ) (hp : 0 < p) (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, 0 ≤ s i) (hM : 0 < ∑ i, m i) (hS : 0 < ∑ i, s i) :
    (∃ z, Clears v p m s z) ↔ p = v := by
  constructor
  · rintro ⟨z, hz, hsum⟩
    rcases lt_trichotomy p v with h | h | h
    · have e : ∀ i, z i = m i / p := fun i =>
        (below_unique v p (m i) (s i) (z i) hp h (hm i) (hs i)).1 (hz i)
      have : ∑ i, z i = (∑ i, m i) / p := by
        rw [sum_div]; exact sum_congr rfl (fun i _ => e i)
      rw [this] at hsum
      exact absurd hsum (div_pos hM hp).ne'
    · exact h
    · have e : ∀ i, z i = -s i := fun i =>
        (above_unique v p (m i) (s i) (z i) hp h (hm i) (hs i)).1 (hz i)
      have : ∑ i, z i = -∑ i, s i := by
        rw [← sum_neg_distrib]; exact sum_congr rfl (fun i _ => e i)
      rw [this] at hsum
      linarith
  · rintro rfl
    exact ⟨fun _ => 0, fun i => fair_all_optimal p (m i) (s i) 0 (feasible_zero p m s hm hs i),
      by simp⟩

/-- **At a clearing profile no household gains or loses.** -/
theorem clears_no_gain (v p : ℝ) (m s z : I → ℝ) (hp : 0 < p) (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i, 0 ≤ s i) (hM : 0 < ∑ i, m i) (hS : 0 < ∑ i, s i) (hc : Clears v p m s z)
    (i : I) : wealth v p (m i) (s i) (z i) = m i + s i * v := by
  have h := (clearing_iff v p m s hp hm hs hM hS).1 ⟨z, hc⟩
  rw [h, fair_no_gain]

/-! ## Secondary market and issue together -/

/-- **After a no-arbitrage issue the secondary price is the issue price.** -/
theorem law_one_price (V0 γ lam m s z : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1) :
    NoArbitrageIssue.unitValue V0 γ lam (NoArbitrageIssue.pstar V0 γ lam) =
        NoArbitrageIssue.pstar V0 γ lam ∧
      wealth (NoArbitrageIssue.unitValue V0 γ lam (NoArbitrageIssue.pstar V0 γ lam))
          (NoArbitrageIssue.pstar V0 γ lam) m s z = m + s * NoArbitrageIssue.pstar V0 γ lam := by
  have h := NoArbitrageIssue.unitValue_pstar V0 γ lam hγ hl1
  refine ⟨h, ?_⟩
  rw [h, fair_no_gain]

/-- **A fair issue leaves the secondary price unchanged.** -/
theorem fair_issue_keeps_price (V0 γ : ℝ) (hγ : 0 ≤ γ) :
    NoArbitrageIssue.pstar V0 γ 1 = V0 ∧
      NoArbitrageIssue.unitValue V0 γ 1 (NoArbitrageIssue.pstar V0 γ 1) = V0 := by
  have h := NoArbitrageIssue.unitValue_pstar V0 γ 1 hγ le_rfl
  rw [NoArbitrageIssue.pstar_one] at h ⊢
  exact ⟨rfl, h⟩

/-- **An issue below the no-arbitrage price is an arbitrage against the secondary market.** -/
theorem round_trip (V0 γ lam p m s u : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1)
    (hp : p < NoArbitrageIssue.pstar V0 γ lam) (hu : 0 < u) :
    m + s * NoArbitrageIssue.unitValue V0 γ lam p <
      wealth (NoArbitrageIssue.unitValue V0 γ lam p) p m s u := by
  have h := NoArbitrageIssue.below_profitable V0 γ lam p hγ hl1 hp
  rw [wealth_eq]
  nlinarith

/-- **An issue above the no-arbitrage price makes its buyers poorer.** -/
theorem issue_dominated (V0 γ lam p m s u : ℝ) (hγ : 0 ≤ γ) (hl1 : lam ≤ 1)
    (hp : NoArbitrageIssue.pstar V0 γ lam < p) (hu : 0 < u) :
    wealth (NoArbitrageIssue.unitValue V0 γ lam p) p m s u <
      m + s * NoArbitrageIssue.unitValue V0 γ lam p := by
  have h := NoArbitrageIssue.above_unprofitable V0 γ lam p hγ hl1 hp
  rw [wealth_eq]
  nlinarith

/-- **A fair issue followed by fair secondary trading is value-neutral.** -/
theorem fair_issue_then_trade [Nonempty I] (γ V0 : ℝ) (s b : I → ℝ) (hγ : 0 ≤ γ)
    (hb : 0 < ∑ j, b j) (hfair : ∑ j, b j = 1 * γ * V0) (h : I) (m z : ℝ) :
    PricedVote.transfer γ 1 V0 s b h +
        (wealth (V0 + ∑ j, b j) (V0 + ∑ j, b j) m (PricedVote.pricedIssue γ 1 s b h) z -
          (m + PricedVote.pricedIssue γ 1 s b h * (V0 + ∑ j, b j))) = 0 := by
  rw [PricedVote.fair_sale_neutral γ V0 s b hγ hb hfair h, fair_no_gain]
  ring

end SecondaryTrading

end

#print axioms SecondaryTrading.wealth_eq
#print axioms SecondaryTrading.unitValue_zero
#print axioms SecondaryTrading.pstar_zero
#print axioms SecondaryTrading.wealth_gain
#print axioms SecondaryTrading.fair_no_gain
#print axioms SecondaryTrading.fair_all_optimal
#print axioms SecondaryTrading.below_unique
#print axioms SecondaryTrading.above_unique
#print axioms SecondaryTrading.buy_interior_price
#print axioms SecondaryTrading.sell_interior_price
#print axioms SecondaryTrading.feasible_zero
#print axioms SecondaryTrading.trade_sum_zero
#print axioms SecondaryTrading.clearing_iff
#print axioms SecondaryTrading.clears_no_gain
#print axioms SecondaryTrading.law_one_price
#print axioms SecondaryTrading.fair_issue_keeps_price
#print axioms SecondaryTrading.round_trip
#print axioms SecondaryTrading.issue_dominated
#print axioms SecondaryTrading.fair_issue_then_trade
