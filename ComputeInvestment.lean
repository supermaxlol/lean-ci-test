/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EnergyComputeOwnership
import CapacityReplacement

/-!
# Owners choose compute hardware (Stage 1125)

The compute enterprise of `EnergyComputeOwnership` (Stage 205) produces
`min(hardware, energy / e, cooling, network, demand)` with every input given. This stage lets
owners choose the hardware, the input that wears out and goes obsolete fastest.

Setting: the other inputs fix a capacity `B = min(energy / e, cooling, network, demand)`. A unit
of hardware costs `q`. It loses `δh` of its value each period to wear and obsolescence. Owners
discount at the rate `ρ` of their patience (at the stationary state of Stage 1120,
`ρ = 1/β - 1`). The cost of holding a unit of hardware for a period is `u = q (δh + ρ)`, with no
interest rate in it. Compute sells at price `p`.

* `output_eq`: output is `min(hardware, B)`.
* `hardware_optimal`: if `0 ≤ u < p`, holding exactly `B` units maximises `p · min(h, B) - u h` over
  all `h ≥ 0`, and no other holding does as well when `u > 0`. Owners match hardware to the
  binding input and leave none idle.
* `no_investment` (NEGATIVE): if `p ≤ u`, no holding beats holding none.
* `threshold_iff`: investment pays exactly when `δh < p / q - ρ`. Faster obsolescence needs a
  higher price.
* `reserve_keeps`, `reserve_converges`: a replacement reserve of `δh B` units each period keeps
  hardware at `B`, and from any start brings it to `B` (Stage 1073).
* `demand_loss_shared`: if demand falls to `D' ≤ B`, receipts fall by `p (B - D')`, and owners
  with shares `α` bear the loss in proportion, with nothing left over (Stage 205's allocation).

**Built on.** Stage 205 (`Capacity`, `output`, `output_hardware_bound`,
`ownership_allocation_conservation`), Stage 1073 (`CapacityReplacement.K`, `replacement_holds`,
`converges`), Stage 1120 (`ρ = 1/β - 1` at the stationary state).

**Status: PARTIAL.** One enterprise, with the price, energy, cooling, network and demand given.
The price of compute is not set by a market here, and energy supply is not chosen.

**Not claimed.** Any number about real data centres, chips or energy, and nothing about energy
or compute as money.
-/

namespace ComputeInvestment

open scoped BigOperators
open Filter Topology EnergyComputeOwnership

/-- The capacity fixed by everything but hardware. -/
noncomputable def cap (k : Capacity) : ℝ :=
  min (k.energy / k.energyPerUnit) (min k.cooling (min k.network k.demand))

theorem output_eq (k : Capacity) : output k = min k.hardware (cap k) := rfl

theorem cap_nonneg (k : Capacity) : 0 ≤ cap k :=
  le_min (div_nonneg k.energy_nonneg k.energyPerUnit_pos.le)
    (le_min k.cooling_nonneg (le_min k.network_nonneg k.demand_nonneg))

/-- Owners' net value of holding `h` units. -/
def value (p u B h : ℝ) : ℝ := p * min h B - u * h

/-- **Owners hold exactly the binding capacity.** -/
theorem hardware_optimal {p u B : ℝ} (hu : 0 ≤ u) (hup : u < p) :
    (∀ h, 0 ≤ h → value p u B h ≤ value p u B B) ∧
      (0 < u → ∀ h, 0 ≤ h → value p u B h = value p u B B → h = B) := by
  have hp : 0 < p := hu.trans_lt hup
  refine ⟨fun h _ => ?_, fun hu' h _ heq => ?_⟩
  · unfold value
    rcases le_total h B with hhB | hhB
    · rw [min_eq_left hhB, min_self]; nlinarith
    · rw [min_eq_right hhB, min_self]; nlinarith
  · unfold value at heq
    rcases lt_trichotomy h B with hhB | hhB | hhB
    · rw [min_eq_left hhB.le, min_self] at heq; nlinarith
    · exact hhB
    · rw [min_eq_right hhB.le, min_self] at heq; nlinarith

/-- **NEGATIVE.** When the cost of holding hardware is at least the price, no holding pays. -/
theorem no_investment {p u B : ℝ} (hpu : p ≤ u) (hp : 0 ≤ p) :
    ∀ h, 0 ≤ h → value p u B h ≤ value p u B 0 := by
  intro h hh
  unfold value
  simp only [mul_zero, sub_zero]
  have hmin : min h B ≤ h := min_le_left _ _
  have hmin0 : min 0 B ≤ 0 := min_le_left _ _
  rcases le_total 0 B with h0 | h0
  · rw [min_eq_left h0]; nlinarith
  · rw [min_eq_right h0]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right h B) hp]

/-- **Investment pays exactly when obsolescence is below `p / q - ρ`.** -/
theorem threshold_iff {p q δh ρ : ℝ} (hq : 0 < q) :
    q * (δh + ρ) < p ↔ δh < p / q - ρ := by
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hq]; constructor <;> intro h <;> linarith

/-- **A replacement reserve keeps hardware at `B`.** -/
theorem reserve_keeps (δh B : ℝ) (t : ℕ) : CapacityReplacement.K δh (δh * B) B t = B :=
  CapacityReplacement.replacement_holds δh B t

/-- **From any start, the reserve brings hardware to `B`.** -/
theorem reserve_converges {δh : ℝ} (h0 : 0 < δh) (h1 : δh ≤ 1) (B K0 : ℝ) :
    Tendsto (fun t => CapacityReplacement.K δh (δh * B) K0 t) atTop (𝓝 B) := by
  have := CapacityReplacement.converges h0 h1 (δh * B) K0
  rwa [mul_div_cancel_left₀ B h0.ne'] at this

/-- **A demand shortfall is borne by owners in proportion to their shares.** -/
theorem demand_loss_shared {H : Type*} [Fintype H] (α : H → ℝ) (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, α i = 1) {p B D' : ℝ} (hp : 0 ≤ p) (hD : D' ≤ B) :
    p * min B B - p * min B D' = p * (B - D') ∧
      (∑ i, α i * (p * (B - D'))) = p * (B - D') ∧
      ∀ i, 0 ≤ α i * (p * (B - D')) := by
  refine ⟨by rw [min_self, min_eq_right hD]; ring,
    ownership_allocation_conservation _ α hsum,
    fun i => mul_nonneg (hα i) (mul_nonneg hp (by linarith))⟩

end ComputeInvestment

#print axioms ComputeInvestment.output_eq
#print axioms ComputeInvestment.cap_nonneg
#print axioms ComputeInvestment.hardware_optimal
#print axioms ComputeInvestment.no_investment
#print axioms ComputeInvestment.threshold_iff
#print axioms ComputeInvestment.reserve_keeps
#print axioms ComputeInvestment.reserve_converges
#print axioms ComputeInvestment.demand_loss_shared
