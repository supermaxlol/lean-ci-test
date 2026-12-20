/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL bundle. Paid amount, investment bundle, margin and productive matrix are supplied. Units, capacity convergence and network legs are cited or derived from those supplied objects. Equilibrium choice of funding is OPEN.
 Exact severed link: funding amount is a free natural, not payable from contracts in the statement.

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
* `supplied_funding_network_bundle`: with `F` spent on investment,
  - ownership units issued at value `v > 0` are worth exactly `F`;
  - capacity with wear rate `δ ∈ (0, 1]` converges to `F / δ`;
  - the network has exactly one gross output for this demand, non-negative ownership prices, and
    the value of final demand is owners' residual plus wages. No interest is paid.
* `scaled_productivity_needed_NEGATIVE` (NEGATIVE): productivity of `A` alone is not enough.
  If `(1 + π) A` is not productive, ownership prices can have no non-negative solution.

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

theorem supplied_funding_network_bundle (F : ℕ) {v δ : ℝ} (hv : 0 < v) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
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

/-- NEGATIVE. Drop productivity of `(1 + π) A` in `supplied_funding_network_bundle`.
Here `A = 3 / 4` and `π = 1`. So `A` is productive.
The scaled matrix is `3 / 2`. It is not productive.
With wage and labour equal to one, the price equation forces a negative price. -/
theorem scaled_productivity_needed_NEGATIVE :
    Productive (fun _ _ : Unit => (3 : ℝ) / 4) ∧
      ¬ Productive (fun j g : Unit => (1 + (1 : ℝ)) *
        (fun _ _ : Unit => (3 : ℝ) / 4) g j) ∧
      ¬ ∃ x p : Unit → ℝ, (∀ g, 0 ≤ x g) ∧
        (∀ g, x g = mulVec (fun _ _ : Unit => (3 : ℝ) / 4) x g +
          ((0 : ℝ) + ((1 : ℕ) : ℝ) * 1)) ∧
        (∀ y : Unit → ℝ, (∀ g, 0 ≤ y g) →
          (∀ g, y g = mulVec (fun _ _ : Unit => (3 : ℝ) / 4) y g +
            ((0 : ℝ) + ((1 : ℕ) : ℝ) * 1)) → y = x) ∧
        (∀ j, 0 ≤ p j) ∧
        (∀ j, p j = (1 + (1 : ℝ)) *
          vecMul p (fun _ _ : Unit => (3 : ℝ) / 4) j + 1 * 1) ∧
        ∑ g, p g * ((0 : ℝ) + ((1 : ℕ) : ℝ) * 1) =
          (1 : ℝ) * ∑ j, vecMul p (fun _ _ : Unit => (3 : ℝ) / 4) j * x j +
            1 * ∑ j, (1 : ℝ) * x j := by
  refine ⟨⟨fun _ => 1, fun _ => one_pos, fun _ => by
    simp [mulVec]; norm_num⟩, ?_, ?_⟩
  · rintro ⟨xb, hxb, hlt⟩
    have h := hlt ()
    simp only [mulVec, Finset.univ_unique, Finset.sum_singleton] at h
    have hx := hxb ()
    norm_num at h
    linarith
  · rintro ⟨x, p, -, -, -, hp0, hp, -⟩
    have h := hp ()
    simp only [vecMul, Finset.univ_unique, Finset.sum_singleton] at h
    have hp00 := hp0 ()
    norm_num at h
    linarith

end ContractsToProduction

#print axioms ContractsToProduction.scaled_productivity_needed_NEGATIVE
#print axioms ContractsToProduction.claims_keep_total
#print axioms ContractsToProduction.supplied_funding_network_bundle
