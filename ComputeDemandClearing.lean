/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputeClaims

/-!
# The price of compute set by demand (Stage 1133)

Stages 1125 and 1126 took the price of compute as given. Here buyers' demand and operators'
supply set it.

Setting: buyers spend a total `M > 0` on compute, so they buy `M / p` units at price `p` (the
demand of log or Cobb-Douglas buyers). A unit of compute needs a unit of hardware, held at the
cost `u = q (δh + ρ)` of Stage 1125, and other inputs costing `v ≥ 0` per unit at given input
prices. Operators face constant returns.

* `long_run_iff`: when operators also choose hardware, `(p, Q)` clears the market with every
  operator maximising profit exactly when `p = u + v` and `Q = M / (u + v)`. Cost sets the price,
  demand sets the quantity.
* `zero_profit`: at that price, Stage 1125's value of holding `h` units is zero for every
  `h ≤ B` and never positive, so owners hold what demand buys. `owners_earn_patience`: their return on hardware is
  exactly their patience rate `ρ` (Stage 1126's `owner_return`), with no pure profit and no
  interest.
* `short_run_full`, `short_run_idle`: with hardware fixed at `B`, the price is `M / B` when
  `v B ≤ M` and all hardware works, and the price is `v` with `M / v < B` units working when
  `M < v B`.
* `demand_fall_loss` (NEGATIVE): with hardware fixed at `B`, if spending falls below `(u + v) B`
  the hardware earns less than its holding cost, so owners' return falls below `ρ`. The loss
  lands on ownership claims (Stage 1126's `claim_bears_demand`).

**Built on.** Stage 1125 (`value`, `hardware_optimal`, `threshold_iff`), Stage 1126
(`cashFlow`, `owner_return`), Stage 205 (the compute enterprise).

**Status: PARTIAL.** The price of compute and its quantity are derived. The prices of energy,
cooling and network are still given (Stages 1134 to 1136).

**Not claimed.** Any number about real compute markets.
-/

namespace ComputeDemandClearing

/-- Market clearing with profit-maximising operators who choose capacity. -/
def LongRunEq (c M p Q : ℝ) : Prop :=
  0 < p ∧ 0 ≤ Q ∧ (∀ Q', 0 ≤ Q' → (p - c) * Q' ≤ (p - c) * Q) ∧ Q = M / p

/-- **Cost sets the price, demand the quantity.** -/
theorem long_run_iff {c M p Q : ℝ} (hc : 0 < c) (hM : 0 < M) :
    LongRunEq c M p Q ↔ p = c ∧ Q = M / c := by
  constructor
  · rintro ⟨hp, hQ, hmax, hd⟩
    have hpc : p = c := by
      rcases lt_trichotomy p c with h | h | h
      · have hQp : 0 < Q := by rw [hd]; positivity
        have := hmax 0 le_rfl
        nlinarith
      · exact h
      · have := hmax (Q + 1) (by linarith)
        nlinarith
    exact ⟨hpc, by rw [hd, hpc]⟩
  · rintro ⟨hp, hQ⟩
    subst hp
    exact ⟨hc, by rw [hQ]; positivity, fun Q' _ => by simp, by rw [hQ]⟩

/-- **No pure profit.** At `p = u + v` the net value of holding `h ≤ B` units is zero. -/
theorem zero_profit {u v B h : ℝ} (hu : 0 ≤ u) (hhB : h ≤ B) :
    ComputeInvestment.value (u + v - v) u B h = 0 ∧
      ∀ h', 0 ≤ h' → ComputeInvestment.value (u + v - v) u B h' ≤ 0 := by
  refine ⟨by unfold ComputeInvestment.value; rw [min_eq_left hhB]; ring, fun h' _ => ?_⟩
  unfold ComputeInvestment.value
  have := min_le_left h' B
  nlinarith

/-- **Owners earn exactly their patience rate.** -/
theorem owners_earn_patience {q δh ρ v B : ℝ} (hq : 0 < q) (hB : 0 < B) :
    ComputeClaims.cashFlow (q * (δh + ρ) + v - v) q δh 0 B / (q * B) = ρ := by
  rw [(ComputeClaims.owner_return (ρ := ρ) hq hB).1]
  field_simp; ring

/-- Market clearing with hardware fixed at `B`. -/
def ShortRunEq (v B M p Q : ℝ) : Prop :=
  0 < p ∧ 0 ≤ Q ∧ Q ≤ B ∧ (∀ Q', 0 ≤ Q' → Q' ≤ B → (p - v) * Q' ≤ (p - v) * Q) ∧ Q = M / p

/-- **Enough spending: all hardware works and the price is `M / B`.** -/
theorem short_run_full {v B M p Q : ℝ} (hv : 0 < v) (hB : 0 < B) (h : v * B ≤ M) :
    ShortRunEq v B M p Q ↔ p = M / B ∧ Q = B := by
  have hM : 0 < M := by nlinarith
  constructor
  · rintro ⟨hp, hQ, hQB, hmax, hd⟩
    have hQB' : Q = B := by
      rcases lt_trichotomy p v with h1 | h1 | h1
      · have hQp : 0 < Q := by rw [hd]; positivity
        have := hmax 0 le_rfl hB.le
        nlinarith
      · subst h1
        rw [hd] at hQB ⊢
        rw [div_le_iff₀ hp] at hQB
        rw [div_eq_iff hp.ne']
        linarith [mul_comm p B]
      · by_contra hne
        have hlt : Q < B := lt_of_le_of_ne hQB hne
        have := hmax B hB.le le_rfl
        nlinarith
    refine ⟨?_, hQB'⟩
    rw [hQB', eq_div_iff hp.ne'] at hd
    rw [eq_div_iff hB.ne']; linarith
  · rintro ⟨hp, hQ⟩
    have hp0 : 0 < p := by rw [hp]; positivity
    have hpv : v ≤ p := by rw [hp, le_div_iff₀ hB]; exact h
    refine ⟨hp0, hQ ▸ hB.le, hQ.le, fun Q' _ hQ' => ?_, ?_⟩
    · rw [hQ]; exact mul_le_mul_of_nonneg_left hQ' (by linarith)
    · rw [hQ, hp]; field_simp

/-- **Too little spending: the price falls to `v` and hardware sits idle.** -/
theorem short_run_idle {v B M p Q : ℝ} (hv : 0 < v) (hM : 0 < M) (h : M < v * B) :
    ShortRunEq v B M p Q ↔ p = v ∧ Q = M / v := by
  constructor
  · rintro ⟨hp, hQ, hQB, hmax, hd⟩
    have hpv : p = v := by
      rcases lt_trichotomy p v with h1 | h1 | h1
      · have hQp : 0 < Q := by rw [hd]; positivity
        have := hmax 0 le_rfl (hQ.trans hQB)
        nlinarith
      · exact h1
      · have hB : 0 ≤ B := hQ.trans hQB
        have hQB' : Q = B := by
          by_contra hne
          have hlt : Q < B := lt_of_le_of_ne hQB hne
          have := hmax B hB le_rfl
          nlinarith
        rw [hQB', eq_div_iff hp.ne'] at hd
        nlinarith
    exact ⟨hpv, by rw [hd, hpv]⟩
  · rintro ⟨hp, hQ⟩
    subst hp
    have hQB : M / p ≤ B := by rw [div_le_iff₀ hv]; linarith
    exact ⟨hv, by rw [hQ]; positivity, hQ ▸ hQB, fun Q' _ _ => by simp, hQ⟩

/-- **NEGATIVE: a demand fall pushes owners' return below their patience rate.** With
hardware fixed at `B` and spending below `(u + v) B`, the hardware earns less than `u` per
unit. -/
theorem demand_fall_loss {u v B M p Q : ℝ} (hv : 0 < v) (hB : 0 < B) (hu : 0 < u)
    (hM : 0 < M) (hlow : M < (u + v) * B) (heq : ShortRunEq v B M p Q) : p - v < u := by
  rcases le_or_gt (v * B) M with h | h
  · obtain ⟨hp, -⟩ := (short_run_full hv hB h).1 heq
    rw [hp, sub_lt_iff_lt_add, div_lt_iff₀ hB]; linarith
  · obtain ⟨hp, -⟩ := (short_run_idle hv hM h).1 heq
    rw [hp]; linarith

end ComputeDemandClearing

#print axioms ComputeDemandClearing.long_run_iff
#print axioms ComputeDemandClearing.zero_profit
#print axioms ComputeDemandClearing.owners_earn_patience
#print axioms ComputeDemandClearing.short_run_full
#print axioms ComputeDemandClearing.short_run_idle
#print axioms ComputeDemandClearing.demand_fall_loss
