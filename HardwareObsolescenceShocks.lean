/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL corollary bundle for a defined value, one known shock and constant parameters. No scrapping or resale equilibrium choice is derived.

-/
import ComputeInvestment
import ComputeDemandClearing

/-!
# Hardware obsolescence shocks (Stage 1138)

Stage 1125 priced a unit of hardware by its holding cost `q (δh + ρ)`. Here a cheaper technology
arrives, or demand falls, and we ask who loses, what used hardware is worth, and whether reserves
help.

Setting: a unit of old hardware costs `q > 0`, has running cost `u ≥ 0` per unit of compute,
decays at `δh` and is held at rate `ρ`, with `δh + ρ > 0`. While running at the price `p` it earns
`p - u` per period, so its value is `V p = (p - u) / (δh + ρ)`.

* `value_before`: at the competitive price `c = u + q (δh + ρ)` the value is exactly `q`.
* `price_after`: a new technology with unit cost `c'` moves the long-run price to `c'`
  (Stage 1133).
* `capital_loss`: when `c' < c` the old unit is worth `q - (c - c') / (δh + ρ)`. The loss is the
  cost gap capitalised at `δh + ρ`.
* `used_buyer_earns`: a buyer of the used unit at the price `V c'` earns exactly `ρ` net of decay.
  Resale moves the loss to the seller and none to the buyer.
* `keep_running_iff`: old hardware keeps a nonnegative cash flow exactly when `u ≤ c'`.
* `negative_running_value_at_zero_scrap` (NEGATIVE): when `c' < u` every period of running loses money, so the unit is
  negative_running_value_at_zero_scrap and its whole cost `q` is lost.
* `loss_shared`: owners bear the loss in proportion to their shares, and nobody else does.
* `reserve_not_insurance` (NEGATIVE): Stage 1125's replacement reserve keeps the quantity at `B`
  while the value of the stock still falls by `B (c - c') / (δh + ρ)`. A physical reserve does not
  cover obsolescence.
* `demand_shock`: a demand fall below capacity is a loss shared the same way (Stage 1125).

**Built on.** Stage 1125 (`threshold_iff`, `reserve_keeps`, `demand_loss_shared`), Stage 1133
(`long_run_iff`), the ownership allocation identity of `EnergyComputeOwnership`.

**Status: PARTIAL. Corollary bundle for a defined value, one known shock and constant parameters. No scrapping decision is proved.

**Not claimed.** Priced obsolescence risk before arrival. Any number about real hardware prices.
-/

namespace HardwareObsolescenceShocks

open scoped BigOperators
open Finset

/-- Value of a running unit at the price `p`. -/
noncomputable def V (u δh ρ p : ℝ) : ℝ := (p - u) / (δh + ρ)

variable {q u δh ρ : ℝ}

/-- **At the competitive price the unit is worth its cost.** -/
theorem value_before (hr : 0 < δh + ρ) : V u δh ρ (u + q * (δh + ρ)) = q := by
  unfold V; field_simp; ring

/-- **The new technology sets the long-run price.** -/
theorem price_after {c' M p Q : ℝ} (hc : 0 < c') (hM : 0 < M) :
    ComputeDemandClearing.LongRunEq c' M p Q ↔ p = c' ∧ Q = M / c' :=
  ComputeDemandClearing.long_run_iff hc hM

/-- **The capital loss is the cost gap capitalised.** -/
theorem capital_loss (hr : 0 < δh + ρ) (c' : ℝ) :
    V u δh ρ c' = q - ((u + q * (δh + ρ)) - c') / (δh + ρ) := by
  unfold V; field_simp; ring

/-- The loss is positive when the new cost is lower. -/
theorem loss_pos (hr : 0 < δh + ρ) {c' : ℝ} (hc : c' < u + q * (δh + ρ)) :
    V u δh ρ c' < q := by
  rw [capital_loss (q := q) hr]; have := div_pos (sub_pos.mpr hc) hr; linarith

/-- **A buyer of used hardware earns exactly `ρ`.** -/
theorem used_buyer_earns (hr : 0 < δh + ρ) (c' : ℝ) :
    c' - u - δh * V u δh ρ c' = ρ * V u δh ρ c' := by
  unfold V; field_simp; ring

/-- **Old hardware keeps a nonnegative cash flow exactly when `u ≤ c'`.** -/
theorem keep_running_iff (c' : ℝ) : 0 ≤ c' - u ↔ u ≤ c' := sub_nonneg

/-- **NEGATIVE: when running costs exceed the new price, the unit is scrapped.** Every period of
running loses money, the running value is negative, and with scrap value zero the whole cost `q`
is lost. -/
theorem negative_running_value_at_zero_scrap (hr : 0 < δh + ρ) {c' : ℝ} (hc : c' < u) :
    c' - u < 0 ∧ V u δh ρ c' < 0 ∧ max (V u δh ρ c') 0 = 0 ∧ q - max (V u δh ρ c') 0 = q := by
  have h1 : V u δh ρ c' < 0 := div_neg_of_neg_of_pos (by linarith) hr
  refine ⟨by linarith, h1, max_eq_right h1.le, ?_⟩
  rw [max_eq_right h1.le, sub_zero]

/-- **Owners bear the loss in proportion to their shares.** -/
theorem loss_shared {H : Type*} [Fintype H] (α : H → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) (hr : 0 < δh + ρ) {c' : ℝ} (hc : c' ≤ u + q * (δh + ρ)) :
    (∑ i, α i * (q - V u δh ρ c')) = q - V u δh ρ c' ∧ ∀ i, 0 ≤ α i * (q - V u δh ρ c') := by
  refine ⟨EnergyComputeOwnership.ownership_allocation_conservation _ α hsum, fun i => ?_⟩
  rw [capital_loss (q := q) hr]
  exact mul_nonneg (hα i) (by have := div_nonneg (sub_nonneg.mpr hc) hr.le; linarith)

/-- **NEGATIVE: a replacement reserve keeps the quantity, not the value.** -/
theorem reserve_not_insurance (hr : 0 < δh + ρ) (B c' : ℝ) (t : ℕ) :
    CapacityReplacement.K δh (δh * B) B t = B ∧
      B * q - B * V u δh ρ c' = B * ((u + q * (δh + ρ)) - c') / (δh + ρ) := by
  refine ⟨ComputeInvestment.reserve_keeps δh B t, ?_⟩
  rw [capital_loss (q := q) hr]; ring

/-- **A demand shortfall is shared the same way.** -/
theorem demand_shock {H : Type*} [Fintype H] (α : H → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) {p B D' : ℝ} (hp : 0 ≤ p) (hD : D' ≤ B) :
    p * min B B - p * min B D' = p * (B - D') ∧ (∑ i, α i * (p * (B - D'))) = p * (B - D') ∧
      ∀ i, 0 ≤ α i * (p * (B - D')) :=
  ComputeInvestment.demand_loss_shared α hα hsum hp hD

end HardwareObsolescenceShocks

#print axioms HardwareObsolescenceShocks.value_before
#print axioms HardwareObsolescenceShocks.price_after
#print axioms HardwareObsolescenceShocks.capital_loss
#print axioms HardwareObsolescenceShocks.loss_pos
#print axioms HardwareObsolescenceShocks.used_buyer_earns
#print axioms HardwareObsolescenceShocks.keep_running_iff
#print axioms HardwareObsolescenceShocks.negative_running_value_at_zero_scrap
#print axioms HardwareObsolescenceShocks.loss_shared
#print axioms HardwareObsolescenceShocks.reserve_not_insurance
#print axioms HardwareObsolescenceShocks.demand_shock
