/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

# The joining theorem: a closed, funded economy on a productive technology

This file puts four pieces together on one set of primitives.

* Step C (`ClosedProducedPath`): a closed economy with no outside endowments of produced goods
  has a perfect-foresight equilibrium with produced capital, given survival.
* Step B (`FundedProducedPath`): a pass-through fund pools endowments and founding stakes.
  Here it runs inside the closed economy. Funded wealth equals own wealth minus the
  contribution plus the payout, and the fund is balanced at every date.
* `HawkinsSimon`: the input-output matrix `A` is productive exactly when `(1 - A)` is
  invertible with a non-negative inverse. Then output and prices are unique.
* Step D (`SelfReproduction`): the same `A` supports a stationary reproduction path for every
  non-negative net demand.

All four use the same storage technology `A`. That is the whole content of the join.

What is NOT proved here, and stays OPEN:
* that the equilibrium capital path itself follows the stationary reproduction path;
* anything about an infinite horizon.
Enterprise capacity `Y` remains a primitive inflow. The economy does not start from nothing.
-/
import ClosedProducedPath
import FundedProducedPath
import HawkinsSimon
import SelfReproduction

open Set
open GEOverlap MaximumTheorem ArrowDebreu SequentialEconomy
open ProducedCapitalPath ProducedCapitalPath.PFHorizonEconomy
open ClosedProducedPath FundedProducedPath
open scoped Matrix

namespace ReproducibleFundedEconomy

variable {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]
  [Nonempty I] [Nonempty J] [Nonempty G]
  [DecidableEq G] [DecidableEq J]

variable {T : ℕ}

omit [Nonempty I] in
theorem pool_nonneg (F : Fund I) {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (i : I) :
    0 ≤ (1 - F.τ i) * x i + F.σ i * ∑ k, F.τ k * x k :=
  add_nonneg (mul_nonneg (sub_pos.mpr (F.τ_lt_one i)).le (hx i))
    (mul_nonneg (F.σ_nonneg i)
      (Finset.sum_nonneg fun k _ => mul_nonneg (F.τ_nonneg k) (hx k)))

/-- The closed economy after the fund pools and pays out endowments and founding stakes. -/
noncomputable def withFundC (E : PFClosedEconomy I J G T) (F : Fund I) : PFClosedEconomy I J G T :=
  { E with
    ω := fun i t g => (1 - F.τ i) * E.ω i t g + F.σ i * ∑ k, F.τ k * E.ω k t g
    ω_nonneg := fun i t g =>
      pool_nonneg F (x := fun k => E.ω k t g) (fun k => E.ω_nonneg k t g) i
    θ₀ := fun i j => (1 - F.τ i) * E.θ₀ i j + F.σ i * ∑ k, F.τ k * E.θ₀ k j
    θ₀_pos := fun i j => pool_pos F (x := fun k => E.θ₀ k j) (fun k => E.θ₀_pos k j) i
    θ₀_sum := fun j => by rw [pool_sum F (fun k => E.θ₀ k j), E.θ₀_sum j] }

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- Closed wealth is linear in the endowment and the founding stake. -/
theorem wealth_eq (E : PFClosedEconomy I J G T) (i : I) (pv : Fin (T + 1) × (G ⊕ J) → ℝ)
    (a : AggState T I J G) (t : Fin (T + 1)) :
    E.wealth i pv a t =
      ∑ g, pBlk (retrPPF T pv) t g * E.ω i t g + ∑ j, E.θ₀ i j * stakeW E.μ pv a t j := by
  simp only [PFClosedEconomy.wealth, PFClosedEconomy.coef, stakeW]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- **Funded wealth in the closed economy.** Own wealth minus contribution plus payout. -/
theorem fund_wealth (E : PFClosedEconomy I J G T) (F : Fund I) (i : I)
    (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (a : AggState T I J G) (t : Fin (T + 1)) :
    (withFundC E F).wealth i pv a t =
      (1 - F.τ i) * E.wealth i pv a t + F.σ i * ∑ k, F.τ k * E.wealth k pv a t := by
  simp only [wealth_eq]
  exact pool_algebra F (pBlk (retrPPF T pv) t) (stakeW E.μ pv a t)
    (fun k g => E.ω k t g) E.θ₀ i

omit [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq G] [DecidableEq J] in
/-- The fund is balanced at every date in the closed economy. -/
theorem fund_balancedC (E : PFClosedEconomy I J G T) (F : Fund I)
    (pv : Fin (T + 1) × (G ⊕ J) → ℝ) (a : AggState T I J G) (t : Fin (T + 1)) :
    ∑ i, (withFundC E F).wealth i pv a t = ∑ i, E.wealth i pv a t := by
  simp only [fund_wealth]
  exact pool_sum F (fun i => E.wealth i pv a t)

/-- Equilibrium of a closed economy, as one predicate. -/
def IsClosedEq (E : PFClosedEconomy I J G T) (pv : Fin (T + 1) × (G ⊕ J) → ℝ)
    (hh : I → HHPlan T G J) (y : Fin (T + 1) → J → G → ℝ) : Prop :=
  pv ∈ PPF T G J ∧
  (∀ t j, y t j ∈ E.Y t j ∧ ∀ y' ∈ E.Y t j, val (pBlk pv t) y' ≤ val (pBlk pv t) (y t j)) ∧
  (∀ i, (∀ t g, 0 ≤ (hh i).1 t g) ∧ (∀ t g, 0 ≤ (hh i).2.1 t g) ∧
    (∀ t j, 0 ≤ (hh i).2.2 t j) ∧
    (∀ t, E.cost pv y t (hh i) ≤ E.wealth i pv (hh, y) t) ∧
    (∀ x' : HHPlan T G J,
      (∀ t g, 0 ≤ x'.1 t g) → (∀ t g, 0 ≤ x'.2.1 t g) → (∀ t j, 0 ≤ x'.2.2 t j) →
      (∀ t, E.cost pv y t x' ≤ E.wealth i pv (hh, y) t) →
      E.U i x'.1 ≤ E.U i (hh i).1)) ∧
  (∀ t g, (∑ i, (hh i).1 t g) + (∑ i, kOut (hh i).2.1 t g)
    ≤ (∑ i, E.ω i t g) + (∑ i, E.kIn (hh i).2.1 t g) + ∑ j, y t j g) ∧
  (∀ (t : Fin T) j, ∑ i, (hh i).2.2 t j ≤ 1) ∧
  (∀ i t, 0 < E.wealth i pv (hh, y) t)

omit [Nonempty I] in
theorem closed_eq_exists (E : PFClosedEconomy I J G T)
    (hss : ∀ (i : I) (c c' : Fin (T + 1) → G → ℝ), E.U i c < E.U i c' →
      ∀ α : ℝ, 0 < α → α < 1 → E.U i c < E.U i ((1 - α) • c + α • c'))
    (hsurv : ∀ t, ∃ j, ∃ y' ∈ E.Y t j, ∀ g, 0 < y' g) :
    ∃ pv hh y, IsClosedEq E pv hh y := by
  obtain ⟨pv, hpv, hh, y, h1, h2, h3, h4, h5⟩ := E.closed_equilibrium_exists hss hsurv
  exact ⟨pv, hh, y, hpv, h1, h2, h3, h4, h5⟩

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Nonempty G] [DecidableEq J] [DecidableEq G] in
/-- The two notions of a productive matrix agree on non-negative matrices. -/
theorem productive_bridge {A : G → G → ℝ} (hA : HawkinsSimon.Productive (A : Matrix G G ℝ)) :
    (∀ g j, 0 ≤ A g j) ∧ SelfReproduction.Productive A := by
  obtain ⟨h0, r, hr, hlt⟩ := hA
  exact ⟨h0, r, hr, fun g => hlt g⟩

omit [Nonempty I] in
/-- **The joining theorem.** Take a closed economy (no outside endowments needed), a
pass-through fund, survival, and a productive storage technology `A`. Then:

* (I) the funded closed economy has an equilibrium with strictly positive wealth for every
  household at every date; funded wealth is own wealth minus contribution plus payout; the
  fund is balanced;
* (II) on the same `A`, `(1 - A)` is invertible with a non-negative inverse; every
  non-negative net demand has a unique non-negative gross output; every non-negative value
  added has unique non-negative prices;
* (III) on the same `A`, every non-negative net demand has a stationary reproduction stock.

OPEN, not claimed: that the equilibrium capital path is the reproduction path; any infinite
horizon result. -/
theorem joined_economy (E : PFClosedEconomy I J G T) (F : Fund I)
    (hss : ∀ (i : I) (c c' : Fin (T + 1) → G → ℝ), E.U i c < E.U i c' →
      ∀ α : ℝ, 0 < α → α < 1 → E.U i c < E.U i ((1 - α) • c + α • c'))
    (hsurv : ∀ t, ∃ j, ∃ y' ∈ E.Y t j, ∀ g, 0 < y' g)
    (hA : HawkinsSimon.Productive (E.A : Matrix G G ℝ)) :
    (∃ pv hh y, IsClosedEq (withFundC E F) pv hh y ∧
      (∀ i t, (withFundC E F).wealth i pv (hh, y) t =
        (1 - F.τ i) * E.wealth i pv (hh, y) t + F.σ i * ∑ k, F.τ k * E.wealth k pv (hh, y) t) ∧
      (∀ t, ∑ i, (withFundC E F).wealth i pv (hh, y) t = ∑ i, E.wealth i pv (hh, y) t)) ∧
    (IsUnit (@HSub.hSub (Matrix G G ℝ) (Matrix G G ℝ) (Matrix G G ℝ) _ 1 E.A) ∧ ∀ g j, 0 ≤ (@HSub.hSub (Matrix G G ℝ) (Matrix G G ℝ) (Matrix G G ℝ) _ 1 E.A)⁻¹ g j) ∧
    (∀ c : G → ℝ, (∀ g, 0 ≤ c g) →
      ∃! x : G → ℝ, (∀ g, 0 ≤ x g) ∧ x = (E.A : Matrix G G ℝ) *ᵥ x + c) ∧
    (∀ v : G → ℝ, (∀ g, 0 ≤ v g) →
      ∃! p : G → ℝ, (∀ g, 0 ≤ p g) ∧ p = p ᵥ* (E.A : Matrix G G ℝ) + v) ∧
    (∀ c : G → ℝ, (∀ g, 0 ≤ c g) →
      ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = SelfReproduction.mulVec E.A x g + c g) := by
  obtain ⟨pv, hh, y, hEq⟩ := closed_eq_exists (withFundC E F) hss hsurv
  obtain ⟨hA0, hP⟩ := productive_bridge hA
  exact ⟨⟨pv, hh, y, hEq, fun i t => fund_wealth E F i pv (hh, y) t,
      fun t => fund_balancedC E F pv (hh, y) t⟩,
    (HawkinsSimon.hawkins_simon hA0).mp hA,
    fun c hc => HawkinsSimon.leontief_unique hA hc,
    fun v hv => HawkinsSimon.price_unique hA hv,
    fun c hc => SelfReproduction.leontief_solution hA0 hP hc⟩

#print axioms ReproducibleFundedEconomy.fund_wealth
#print axioms ReproducibleFundedEconomy.fund_balancedC
#print axioms ReproducibleFundedEconomy.productive_bridge
#print axioms ReproducibleFundedEconomy.joined_economy

end ReproducibleFundedEconomy
