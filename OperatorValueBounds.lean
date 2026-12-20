/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HardwareObsolescenceShocks
import ComputeAssetRegister
import HeterogeneousComputeOperators
import ComputeClaims

/-!
# Operator value bounds (Stage 1165)

Stage 1138 priced one obsolescence shock to one stock of hardware; Stage 1148's
register tracks serviceable units by operator but not their vintage composition;
Stage 1153 gave operators distinct unit costs but did not capitalise them. This
stage adds vintages. An operator's serviceable stock at date `t` is split by
technology vintage `v`, with vintage stock `KcV v t` and vintage running cost
`u v` (the Stage 1138 running cost of that vintage; for an operator of Stage
1153 it is read off its unit cost). At compute price `p` a unit of vintage `v`
is worth Stage 1138's `V (u v) δ ρ p = (p - u v) / (δ + ρ)`, so operator value
is the vintage-weighted sum

`Val t p = ∑ v, V (u v) δ ρ p * KcV v t`.

**Supplied:** the vintage composition `KcV`, vintage running costs `u`, the
decay and holding rates `δ`, `ρ`, and the prices before and after a wave.
**Derived:** the value bounds, the wave-loss decomposition, the scrapped-vintage
exit condition, and the book-value overstatement.

* `value_bounds`: value lies between the least and greatest vintage unit
  values times total serviceable stock. Composition moves value only inside
  those bounds.
* `value_eq_of_concentrated`: stock concentrated on one vintage attains that
  vintage's bound exactly; `value_recovers_single_vintage` recovers Stage
  1138's `value_before`, `Val = q * Kc`, at the pre-shock competitive price.
* `cheaper_vintage_worth_more`: unit value is antitone in running cost, and
  the scarcity gap between two vintages is the cost gap capitalised,
  `(u w - u v) / (δ + ρ)`. The new vintage earns the rent; the old bears it.
* `wave_loss_decomposition`: when a wave resets the price from `p` to `p'`,
  total capital loss is the sum of per-vintage losses, and because Stage
  1138's `V` is affine in price with the same slope for every vintage, it
  collapses to total stock times the capitalised price gap,
  `K * (p - p') / (δ + ρ)`. Vintage composition does not change the loss on
  units that keep running; it decides which units are negative_running_value_at_zero_scrap.
* `scrapped_vintage_exits`: a vintage with `p' < u v` (Stage 1138 `negative_running_value_at_zero_scrap`)
  has zero floored unit value, contributes nothing to floored value, and
  carried on the register at book price `q` overstates value by `q * KcV v t`
  (joining Stage 1148's `scrapped_units_must_retire`).
* `book_value_overstates_after_wave` (NEGATIVE): claims booked at pre-wave
  value overstate post-wave value by exactly the wave loss, and by Stage
  1126's `claims_conserve` the owners bear that overstatement in proportion
  to their shares and nobody else does. No reserve inside the funding
  identity restores book value (Stage 1138 `reserve_not_insurance`).
* `diversification_cannot_zero_loss` (NEGATIVE): while any serviceable stock
  is positive and the wave cuts the price, the loss is strictly positive for
  every vintage composition. Diversification bounds the loss share; it
  cannot make it zero.
* `price_rise_no_wave_loss_NEGATIVE` (NEGATIVE): dropping the
  price-cut hypothesis reverses the loss sign. A price rise gives
  a strictly negative value difference.
* `register_value_bounds`: when the vintage split refines Stage 1148's
  register, `∑ v, KcV v t = Kreg t`, the bounds are stated on the register's
  own serviceable stock.

**Built on.** Stage 1138 (`V`, `value_before`, `capital_loss`, `negative_running_value_at_zero_scrap`,
`loss_shared`, `reserve_not_insurance`), Stage 1148 (register, `Kreg`,
`scrapped_units_must_retire`), Stage 1153 (operator unit costs), Stage 1126
(`claims_conserve`).

**Status: PARTIAL.** Vintage aggregation, bounds, loss decomposition and exit
condition are proved for the stated stock, but vintage composition, costs and
wave prices are supplied, not derived from entry or dispatch; there is no
priced obsolescence risk before arrival.

**Not claimed.** Why a wave arrives when it does; replacement choice after a
wave (Stages 1150, 1161). Any number about a real economy.
-/

namespace OperatorValueBounds

open scoped BigOperators
open Finset

variable {ι H J : Type*} [Fintype ι] [Nonempty ι] [Fintype H] [Fintype J]
variable {KcV : ι → ℕ → ℝ} {u : ι → ℝ} {δ ρ p : ℝ} {t : ℕ}

/-- Total serviceable stock across vintages at date `t`. -/
def totalStock (KcV : ι → ℕ → ℝ) (t : ℕ) : ℝ := ∑ v, KcV v t

/-- Operator value at date `t` and compute price `p`: the vintage-weighted
sum of Stage 1138 unit values. -/
noncomputable def Val (KcV : ι → ℕ → ℝ) (u : ι → ℝ) (δ ρ : ℝ) (t : ℕ)
    (p : ℝ) : ℝ :=
  ∑ v, HardwareObsolescenceShocks.V (u v) δ ρ p * KcV v t

/-- Floored unit value of a vintage: running value with scrap value zero,
as in Stage 1138's `negative_running_value_at_zero_scrap`. -/
noncomputable def unitValue (u : ι → ℝ) (δ ρ p : ℝ) (v : ι) : ℝ :=
  max (HardwareObsolescenceShocks.V (u v) δ ρ p) 0

/-- Floored operator value: scrapped vintages contribute zero. -/
noncomputable def ValFloor (KcV : ι → ℕ → ℝ) (u : ι → ℝ) (δ ρ : ℝ) (t : ℕ)
    (p : ℝ) : ℝ :=
  ∑ v, unitValue u δ ρ p v * KcV v t

/-- **Value is bounded by the extremal vintage unit values.** Least vintage
value times total stock bounds value below, greatest bounds it above;
composition moves value only inside the bounds. -/
theorem value_bounds (hK : ∀ v, 0 ≤ KcV v t) :
    (Finset.univ.inf' Finset.univ_nonempty
        (fun v => HardwareObsolescenceShocks.V (u v) δ ρ p)) *
        totalStock KcV t ≤ Val KcV u δ ρ t p ∧
      Val KcV u δ ρ t p ≤
        (Finset.univ.sup' Finset.univ_nonempty
          (fun v => HardwareObsolescenceShocks.V (u v) δ ρ p)) *
          totalStock KcV t := by
  constructor
  · rw [totalStock, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_right
        (Finset.inf'_le
          (fun v => HardwareObsolescenceShocks.V (u v) δ ρ p)
          (Finset.mem_univ v)) (hK v)
  · rw [totalStock, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hle : HardwareObsolescenceShocks.V (u v) δ ρ p ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun v => HardwareObsolescenceShocks.V (u v) δ ρ p) :=
      Finset.le_sup'
        (fun v => HardwareObsolescenceShocks.V (u v) δ ρ p)
        (Finset.mem_univ v)
    exact mul_le_mul_of_nonneg_right hle (hK v)

omit [Nonempty ι] in
/-- **Concentrated stock attains its vintage's value exactly.** If all
serviceable stock is vintage `v₀`, value is that vintage's unit value times
total stock — the equality case of `value_bounds`. -/
theorem value_eq_of_concentrated {v₀ : ι}
    (hconc : ∀ v, v ≠ v₀ → KcV v t = 0) :
    Val KcV u δ ρ t p =
      HardwareObsolescenceShocks.V (u v₀) δ ρ p * totalStock KcV t := by
  rw [Val, totalStock, Finset.mul_sum,
    Finset.sum_eq_single v₀
      (fun v _ hv => by rw [hconc v hv, mul_zero])
      (fun h => absurd (Finset.mem_univ v₀) h),
    Finset.sum_eq_single v₀
      (fun v _ hv => by rw [hconc v hv, mul_zero])
      (fun h => absurd (Finset.mem_univ v₀) h)]

omit [Nonempty ι] in
/-- **One vintage at the pre-shock price recovers Stage 1138.** Concentrated
on vintage `v₀` at its competitive price `u v₀ + q (δ + ρ)`, operator value
is exactly book value `q` times stock (`value_before`). -/
theorem value_recovers_single_vintage (hr : 0 < δ + ρ) {v₀ : ι} {q : ℝ}
    (hconc : ∀ v, v ≠ v₀ → KcV v t = 0) :
    Val KcV u δ ρ t (u v₀ + q * (δ + ρ)) = q * totalStock KcV t := by
  rw [value_eq_of_concentrated hconc,
    HardwareObsolescenceShocks.value_before hr]

omit [Fintype ι] [Nonempty ι] in
/-- **Cheaper vintages are worth more, by the capitalised cost gap.** Unit
value is antitone in running cost; the scarcity rent of the cheaper vintage
over the dearer is `(u w - u v) / (δ + ρ)`. -/
theorem cheaper_vintage_worth_more (hr : 0 < δ + ρ) {v w : ι}
    (hvw : u v ≤ u w) :
    HardwareObsolescenceShocks.V (u w) δ ρ p ≤
        HardwareObsolescenceShocks.V (u v) δ ρ p ∧
      HardwareObsolescenceShocks.V (u v) δ ρ p -
          HardwareObsolescenceShocks.V (u w) δ ρ p =
        (u w - u v) / (δ + ρ) := by
  unfold HardwareObsolescenceShocks.V
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) hr.le
  · rw [← sub_div]; congr 1; ring

omit [Nonempty ι] in
/-- **Wave loss decomposes by vintage and collapses to stock times the
capitalised price gap.** A wave resetting price `p` to `p'` loses, per
vintage, `KcV v t` times that vintage's Stage 1138 capital loss; since `V`
has the same price slope for every vintage, the total is
`totalStock * (p - p') / (δ + ρ)`. -/
theorem wave_loss_decomposition {p' : ℝ} :
    Val KcV u δ ρ t p - Val KcV u δ ρ t p' =
      (∑ v, (HardwareObsolescenceShocks.V (u v) δ ρ p -
        HardwareObsolescenceShocks.V (u v) δ ρ p') * KcV v t) ∧
    Val KcV u δ ρ t p - Val KcV u δ ρ t p' =
      totalStock KcV t * ((p - p') / (δ + ρ)) := by
  have hdiff : ∀ v : ι,
      HardwareObsolescenceShocks.V (u v) δ ρ p -
          HardwareObsolescenceShocks.V (u v) δ ρ p' =
        (p - p') / (δ + ρ) := by
    intro v
    unfold HardwareObsolescenceShocks.V
    rw [← sub_div]; congr 1; ring
  constructor
  · rw [Val, Val, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  · rw [Val, Val, ← Finset.sum_sub_distrib, totalStock, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by rw [← sub_mul, hdiff v, mul_comm]

omit [Nonempty ι] in
/-- **A price-cutting wave loses strictly, in proportion to stock.** With
positive serviceable stock and `p' < p`, the wave loss is positive and
exactly total stock times the capitalised gap. -/
theorem wave_loss_pos (hr : 0 < δ + ρ) {p' : ℝ}
    (hK : 0 < totalStock KcV t) (hp : p' < p) :
    0 < Val KcV u δ ρ t p - Val KcV u δ ρ t p' ∧
      Val KcV u δ ρ t p - Val KcV u δ ρ t p' =
        totalStock KcV t * ((p - p') / (δ + ρ)) := by
  refine ⟨?_, (wave_loss_decomposition).2⟩
  rw [(wave_loss_decomposition).2]
  exact mul_pos hK (div_pos (by linarith) hr)

omit [Fintype ι] [Nonempty ι] in
/-- **Scrapped vintages exit.** When the post-wave price is below vintage
`v`'s running cost, its floored unit value is zero (Stage 1138 `negative_running_value_at_zero_scrap`),
it contributes nothing to floored value, and carrying it on the register at
book price `q` overstates value by `q * KcV v t`. -/
theorem scrapped_vintage_exits (hr : 0 < δ + ρ) {v : ι} {p' q : ℝ}
    (hc : p' < u v) :
    unitValue u δ ρ p' v = 0 ∧
      unitValue u δ ρ p' v * KcV v t = 0 ∧
      q * KcV v t - unitValue u δ ρ p' v * KcV v t = q * KcV v t := by
  have h : unitValue u δ ρ p' v = 0 :=
    (HardwareObsolescenceShocks.negative_running_value_at_zero_scrap (q := q) hr hc).2.2.1
  refine ⟨h, by rw [h, zero_mul], by rw [h, zero_mul, sub_zero]⟩

omit [Nonempty ι] in
/-- **NEGATIVE: book value overstates post-wave value by exactly the wave
loss, and owners bear it.** Claims booked at pre-wave value exceed post-wave
value by the loss; split by shares summing to one, the shares of the
overstatement sum to the overstatement (Stage 1126 `claims_conserve`), so
nobody outside the owners absorbs it. A physical reserve does not restore
book value (Stage 1138 `reserve_not_insurance`). -/
theorem book_value_overstates_after_wave (α : H → ℝ)
    (hαsum : ∑ i, α i = 1) {p' : ℝ} :
    Val KcV u δ ρ t p - Val KcV u δ ρ t p' =
        totalStock KcV t * ((p - p') / (δ + ρ)) ∧
      (∑ i, α i * (Val KcV u δ ρ t p - Val KcV u δ ρ t p')) =
        Val KcV u δ ρ t p - Val KcV u δ ρ t p' :=
  ⟨(wave_loss_decomposition).2, ComputeClaims.claims_conserve α hαsum _⟩

omit [Nonempty ι] in
/-- **NEGATIVE: diversification cannot zero the loss.** For every vintage
composition with positive total serviceable stock, a price-cutting wave
loses strictly. Spreading stock across vintages bounds the loss share
(`value_bounds`); while any old stock is serviceable it cannot make the
loss vanish. -/
theorem diversification_cannot_zero_loss (hr : 0 < δ + ρ) {p' : ℝ}
    (hK : ∀ v, 0 ≤ KcV v t) (hpos : ∃ v, 0 < KcV v t) (hp : p' < p) :
    0 < Val KcV u δ ρ t p - Val KcV u δ ρ t p' := by
  obtain ⟨v₀, hv₀⟩ := hpos
  have htotal : 0 < totalStock KcV t := by
    rw [totalStock]
    exact Finset.sum_pos' (fun v _ => hK v) ⟨v₀, Finset.mem_univ v₀, hv₀⟩
  exact (wave_loss_pos hr htotal hp).1

/-- **Bounds on the register's own stock.** When the vintage split refines
Stage 1148's register — vintage stocks sum to aggregate serviceable stock
`Kreg t` — the value bounds are stated directly on `Kreg t`. -/
theorem register_value_bounds (r : ComputeAssetRegister.Register J)
    (hK : ∀ v, 0 ≤ KcV v t)
    (hrefine : totalStock KcV t = r.Kreg t) :
    (Finset.univ.inf' Finset.univ_nonempty
        (fun v => HardwareObsolescenceShocks.V (u v) δ ρ p)) *
        r.Kreg t ≤ Val KcV u δ ρ t p ∧
      Val KcV u δ ρ t p ≤
        (Finset.univ.sup' Finset.univ_nonempty
          (fun v => HardwareObsolescenceShocks.V (u v) δ ρ p)) *
          r.Kreg t := by
  rw [← hrefine]
  exact value_bounds hK

omit [Nonempty ι] in
/-- **Floored value never exceeds raw value's scrap adjustment.** Floored
value equals raw value plus the scrapped vintages' negative running values
written back: the floor only ever adds back losses on units that exit. -/
theorem valFloor_ge_val (hK : ∀ v, 0 ≤ KcV v t) :
    Val KcV u δ ρ t p ≤ ValFloor KcV u δ ρ t p := by
  rw [Val, ValFloor]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (hK v)

omit [Nonempty ι] in
/-- **NEGATIVE: a price rise is not a wave loss.**
`wave_loss_pos` needs the price-cut hypothesis `hp : p' < p`.
The capitalisation rate and the positive stock are retained.
With `p < p'` the same value difference is strictly negative.
The positive-loss conclusion fails. -/
theorem price_rise_no_wave_loss_NEGATIVE (hr : 0 < δ + ρ) {p' : ℝ}
    (hK : 0 < totalStock KcV t) (hp : p < p') :
    Val KcV u δ ρ t p - Val KcV u δ ρ t p' < 0 ∧
    ¬ 0 < Val KcV u δ ρ t p - Val KcV u δ ρ t p' := by
  have hneg : Val KcV u δ ρ t p - Val KcV u δ ρ t p' < 0 := by
    rw [(wave_loss_decomposition (p' := p')).2]
    exact mul_neg_of_pos_of_neg hK
      (div_neg_of_neg_of_pos (by linarith) hr)
  exact ⟨hneg, not_lt_of_ge hneg.le⟩

end OperatorValueBounds

#print axioms OperatorValueBounds.value_bounds
#print axioms OperatorValueBounds.value_eq_of_concentrated
#print axioms OperatorValueBounds.value_recovers_single_vintage
#print axioms OperatorValueBounds.cheaper_vintage_worth_more
#print axioms OperatorValueBounds.wave_loss_decomposition
#print axioms OperatorValueBounds.wave_loss_pos
#print axioms OperatorValueBounds.scrapped_vintage_exits
#print axioms OperatorValueBounds.book_value_overstates_after_wave
#print axioms OperatorValueBounds.diversification_cannot_zero_loss
#print axioms OperatorValueBounds.register_value_bounds
#print axioms OperatorValueBounds.valFloor_ge_val
#print axioms OperatorValueBounds.price_rise_no_wave_loss_NEGATIVE
