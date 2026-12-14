/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EventEconomy
import CapacityReplacement

/-!
# From contracts to funding, ownership, investment and production (Stage 1103)

The amount a book of contracts has paid, `F = payable cs h s.paid`, is spent each period on a
fixed bundle `b` of investment goods. Final demand is `c0 + F b`.

**Results.**
* `claims_keep_total`: turning the paid obligations into tradable claims, and selling any of
  them, keeps their total at `F`.
* `contracts_fund_production`: with `F` spent on investment,
  - ownership units issued at value `v > 0` are worth exactly `F`;
  - capacity with wear rate `δ ∈ (0, 1]` converges to `F / δ`;
  - the network has exactly one gross output for this demand, non-negative ownership prices, and
    the value of final demand is owners' residual plus wages. No interest is paid.

**Built on.** Stage 1067 (`claims_total`, `total_assign`, `units_value`), Stage 1073
(`converges`), Stage 1079 (`network_equilibrium`, `income_identity`), Stage 1100
(`payable`).

**Not claimed here.** That `F` is chosen optimally, or that the bundle `b` and the ownership
margin `π` come out of an equilibrium. Both are given.
-/

namespace ContractsToProduction

open EscPrimitives RightsObligations EventEconomy SelfReproduction Filter Topology

variable {P K : Type*} [DecidableEq K]

theorem claims_keep_total (cs : List (Contract P K)) (h : List (Event K)) (R : Finset ℕ)
    (sold : FinancingClaims.Claim P → Prop) [DecidablePred sold] (f : P) :
    FinancingClaims.total (((book cs h R).map FinancingClaims.ofOblig).map
      fun cl => if sold cl then FinancingClaims.assign cl f else cl) = payable cs h R := by
  rw [FinancingClaims.total_assign, FinancingClaims.claims_total]; rfl

theorem contracts_fund_production (F : ℕ) {v δ : ℝ} (hv : 0 < v) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (K0 : ℝ) {G : Type*} [Fintype G] {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {π : ℝ} (hπ : 0 ≤ π) (hPπ : Productive (fun j g => (1 + π) * A g j))
    {w : ℝ} (hw : 0 ≤ w) {l : G → ℝ} (hl : ∀ j, 0 ≤ l j) {c0 b : G → ℝ}
    (hc0 : ∀ g, 0 ≤ c0 g) (hb : ∀ g, 0 ≤ b g) :
    ((F : ℝ) / v) * v = F ∧
    Tendsto (fun t => CapacityReplacement.K δ F K0 t) atTop (𝓝 ((F : ℝ) / δ)) ∧
    ∃ x p : G → ℝ, (∀ g, 0 ≤ x g) ∧ (∀ g, x g = mulVec A x g + (c0 g + F * b g)) ∧
      (∀ y : G → ℝ, (∀ g, 0 ≤ y g) → (∀ g, y g = mulVec A y g + (c0 g + F * b g)) → y = x) ∧
      (∀ j, 0 ≤ p j) ∧ (∀ j, p j = (1 + π) * vecMul p A j + w * l j) ∧
      ∑ g, p g * (c0 g + F * b g) = π * ∑ j, vecMul p A j * x j + w * ∑ j, l j * x j := by
  have hc : ∀ g, 0 ≤ c0 g + F * b g := fun g =>
    add_nonneg (hc0 g) (mul_nonneg (Nat.cast_nonneg F) (hb g))
  obtain ⟨⟨x, ⟨hx0, hx⟩, hxu⟩, p, hp0, hp⟩ :=
    IntegratedNetwork.network_equilibrium hA hP hπ hPπ hw hl hc
  exact ⟨FinancingClaims.units_value hv, CapacityReplacement.converges hδ0 hδ1 _ _, x, p, hx0, hx,
    fun y hy0 hy => hxu y ⟨hy0, hy⟩, hp0, hp, IntegratedNetwork.income_identity hp hx⟩

end ContractsToProduction

#print axioms ContractsToProduction.claims_keep_total
#print axioms ContractsToProduction.contracts_fund_production
