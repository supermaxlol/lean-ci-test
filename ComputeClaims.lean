/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL corollary bundle. Cash flow and fixed credit are definitions unfolded. Owner return and claim conservation use supplied prices, capacity and shares. No claim market or settlement-unit equilibrium is derived.
 Credit fixed is rfl by definition. Cash flow is definition unfolding.

-/
import ComputeInvestment
import OLGMoney

/-!
# Compute cash flow, ownership claims and the settlement unit (Stage 1126)

Stage 1125 let owners choose hardware. This stage follows the cash flow to the owners and keeps
three objects apart: an energy credit, an ownership claim, and the unit in which payments settle.

Setting: hardware held at the binding capacity `B`, price of compute `p`, hardware price `q`,
wear and obsolescence `δh`, operating cost `c`, owners' shares `α`.

* `cash_flow`: cash flow after the replacement reserve is `(p - q δh) B - c`.
* `owner_return`: with no operating cost, the owners' return on the hardware they fund is
  `p / q - δh`. It exceeds their patience rate `ρ` exactly when investment pays (Stage 1125's
  threshold). The return is a share of cash flow, not interest.
* `claims_conserve`: shares of the cash flow add up to the cash flow.
* `claim_bears_demand`, `credit_fixed_by_definition`: when demand falls below capacity, an ownership claim's
  payout falls by its share of `p (B - D')`, while an energy credit, a claim to a fixed quantity
  of energy, pays the same. The two are different objects.
* `capped_unit_drifts` (NEGATIVE): a settlement unit with a fixed supply `M` used for real
  balances that grow at rate `G` has a price level that falls by the factor `G` each period
  (Stage 369). Its purchasing power is constant exactly when `G = 1`. A capped supply does not by
  itself give a stable unit.

**Built on.** Stage 1125 (`value`, `hardware_optimal`, `threshold_iff`), Stage 205
(`ownership_allocation_conservation`), Stage 369 (`OLGMoney.price`, `price_return`).

**Status: PARTIAL.** One enterprise with given prices. The energy credit is modelled only as a
fixed quantity claim. No market for the settlement unit is derived here.

**Not claimed.** That any currency, token or energy unit is or should be money, and any number
about real markets.
-/

namespace ComputeClaims

open scoped BigOperators
open EnergyComputeOwnership

/-- Cash flow after the replacement reserve. -/
def cashFlow (p q δh c B : ℝ) : ℝ := p * min B B - q * δh * B - c

theorem cash_flow (p q δh c B : ℝ) : cashFlow p q δh c B = (p - q * δh) * B - c := by
  unfold cashFlow; rw [min_self]; ring

/-- **The owners' return is `p / q - δh`, above `ρ` exactly when investment pays.** -/
theorem owner_return {p q δh ρ B : ℝ} (hq : 0 < q) (hB : 0 < B) :
    cashFlow p q δh 0 B / (q * B) = p / q - δh ∧
      (ρ < cashFlow p q δh 0 B / (q * B) ↔ q * (δh + ρ) < p) := by
  have h1 : cashFlow p q δh 0 B / (q * B) = p / q - δh := by
    rw [cash_flow]; field_simp; ring
  refine ⟨h1, ?_⟩
  rw [h1, ComputeInvestment.threshold_iff hq]
  constructor <;> intro h <;> linarith

/-- **Ownership claims add up to the cash flow.** -/
theorem claims_conserve {H : Type*} [Fintype H] (α : H → ℝ) (hsum : ∑ i, α i = 1) (z : ℝ) :
    ∑ i, α i * z = z :=
  ownership_allocation_conservation z α hsum

/-- **An ownership claim bears the demand shortfall.** -/
theorem claim_bears_demand {a p q δh c B D' : ℝ} (hD : D' ≤ B) :
    a * (p * min B D' - q * δh * B - c) = a * cashFlow p q δh c B - a * (p * (B - D')) := by
  unfold cashFlow; rw [min_self, min_eq_right hD]; ring

/-- An energy credit: a claim to a fixed quantity `x` of energy, whatever demand for compute. -/
def credit (x : ℝ) (_D : ℝ) : ℝ := x

theorem credit_fixed_by_definition (x D D' : ℝ) : credit x D = credit x D' := rfl

/-- **NEGATIVE.** A capped unit's price level moves with the growth of real balances. -/
theorem capped_unit_drifts {M N0 G m : ℝ} (hM : 0 < M) (hN : 0 < N0) (hG : 0 < G) (hm : 0 < m)
    (t : ℕ) :
    OLGMoney.price M N0 G m t / OLGMoney.price M N0 G m (t + 1) = G ∧
      (OLGMoney.price M N0 G m (t + 1) = OLGMoney.price M N0 G m t ↔ G = 1) := by
  have hr := OLGMoney.price_return M N0 G m hM hN hG hm t
  have hp : 0 < OLGMoney.price M N0 G m (t + 1) := by
    unfold OLGMoney.price; positivity
  refine ⟨hr, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← hr, ← h, div_self hp.ne']
  · subst h; rw [div_eq_iff hp.ne', one_mul] at hr; exact hr.symm

end ComputeClaims

#print axioms ComputeClaims.cash_flow
#print axioms ComputeClaims.owner_return
#print axioms ComputeClaims.claims_conserve
#print axioms ComputeClaims.claim_bears_demand
#print axioms ComputeClaims.credit_fixed_by_definition
#print axioms ComputeClaims.capped_unit_drifts
