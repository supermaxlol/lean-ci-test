/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseySufficient
import RamseyOwnership
import LabourCapitalCRS

/-!
# Decentralising the optimal path through ownership, wages and returns (Stage 1002)

Resources `f(K) = A K^α + (1-δ)K` (Stage 979), log utility, `0 < β < 1`. A firm rents capital
and hires one unit of labour, with output `A K^α L^(1-α)` (Stage 966). A household owns the
capital stock and supplies the labour.

**Prices from the firm.** At capital `K` the firm pays the rent `r(K) = α A K^(α-1)` per unit
of capital and the wage `w(K) = (1-α) A K^α`.

* `rent_marginal`: the rent is the marginal product of capital.
* `wage_marginal`: the wage is the marginal product of labour at `L = 1`.
* `firm_exhaust`: rent plus wages is all of output, at any capital stock (Stage 966 with
  `L = 1`).

**The household's budget is the economy's resource constraint.** An owner of `a_t` units earns
the gross return `R_t = 1 - δ + r_t`, so `c_t + a_{t+1} = R_t a_t + w_t`.

* `budget_resources`: `R(K) K + w(K) = f(K)`.
* `household_cons_eq`: when the household holds the whole stock, `a = k`, its consumption is the
  planner's consumption `f(k_t) - k_{t+1}` at every date.

**The household's problem at given prices.** Take any price sequences `R_t`, `w_t`.

* `household_gain_bound`, `household_le_tail`, `household_optimal`: a plan that satisfies the
  household's Euler equation `c_{t+1} = β R_{t+1} c_t` and transversality
  `β^T a_{T+1} / c_T → 0` does at least as well as every plan with nonnegative holdings and
  positive consumption whose utility sum converges. This is Stage 980's argument with a linear
  budget in place of `f`.

**Planner and market agree.**

* `equilibrium_cons`, `equilibrium_euler`, `goods_clear`: along a planner path, with prices
  `R_t = R(k_t)` and `w_t = w(k_t)`, the household that holds `k` consumes the planner's
  consumption, meets its Euler equation, and the goods market clears.
* `planner_is_equilibrium`: so if the planner path meets Euler and transversality, holding the
  whole capital stock is the household's optimal plan at those prices: the optimum is a
  competitive equilibrium.
* `equilibrium_is_planner`: conversely, an aggregate path at which the household's Euler
  equation and transversality hold at the prices it generates is optimal for the planner
  (Stage 980): the competitive equilibrium is efficient.

**The Euler equation is the ownership return of Stage 358.**

* `euler_iff_ownership`, `euler_iff_ramsey_return`: with `c_t, c_{t+1} > 0`,
  `c_{t+1} = β R c_t` holds exactly when Stage 358's Ramsey rule holds with growth
  `1 + g = c_{t+1}/c_t`, that is exactly when `R = (1 + g)/β`.
* `path_return`: along a planner path the return on ownership `R(k_{t+1})` equals
  `(c_{t+1}/c_t)/β` at every date. No lending contract is involved.

Status: **PROVED** for one representative household that owns all capital and supplies all
labour.

**Not claimed here.** Several households. With full depreciation, Stage 949 splits income
between one capital holder and wage earners, and Stage 950 shows that along a transition
from low capital the wage earners would want to save, so the hand-to-mouth split is not an
equilibrium on every path. The equilibrium transition with several saving households is
open. Existence of a planner path meeting Euler and transversality for `δ < 1` is not proved
in this library (see Stage 999).
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace RamseyDecentral
open ModifiedGoldenRule DepreciationGolden WageGrant RamseyConcave RamseySufficient
  TransitionOptimal

/-! ## Prices from the firm -/

/-- **The rent is the marginal product of capital.** -/
theorem rent_marginal (α A K : ℝ) (hK : 0 < K) :
    HasDerivAt (fun x : ℝ => A * x ^ α) (mpk α A K) K := by
  have h := (Real.hasDerivAt_rpow_const (p := α) (Or.inl hK.ne')).const_mul A
  convert h using 1
  unfold mpk
  ring

/-- **The wage is the marginal product of labour.** -/
theorem wage_marginal (α A K : ℝ) :
    HasDerivAt (fun L : ℝ => LabourCapitalCRS.out α A K L) (wage α A K) 1 := by
  have h := (Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := 1 - α)
    (Or.inl one_ne_zero)).const_mul (A * K ^ α)
  unfold LabourCapitalCRS.out
  convert h using 1
  unfold wage
  rw [Real.one_rpow]
  ring

theorem out_one (α A K : ℝ) : LabourCapitalCRS.out α A K 1 = A * K ^ α := by
  unfold LabourCapitalCRS.out
  rw [Real.one_rpow, mul_one]

/-- **Rent plus wages is all of output, at any capital stock.** -/
theorem firm_exhaust (α A K : ℝ) (hK : 0 < K) :
    LabourCapitalCRS.out α A K 1 = mpk α A K * K + wage α A K := by
  have h := LabourCapitalCRS.exhaust α A K 1 hK one_pos
  rw [mul_one, mul_one] at h
  exact h

/-! ## The household's budget -/

/-- Household consumption with gross return `R t` on holdings `a t` and wage `w t`. -/
def hcons (R w a : ℕ → ℝ) (t : ℕ) : ℝ := R t * a t + w t - a (t + 1)

/-- **The owner's income is the economy's resources.** -/
theorem budget_resources (α A δ K : ℝ) (hK : 0 < K) :
    rgross α A δ K * K + wage α A K = fK α A δ K := by
  have h := euler_exhaust α A K hK
  unfold rgross fK
  linear_combination h

/-- **Holding the whole stock, the household consumes what the planner consumes.** -/
theorem household_cons_eq (α A δ : ℝ) (k : ℕ → ℝ) (hk : ∀ t, 0 < k t) (t : ℕ) :
    hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) k t = cons α A δ k t := by
  show rgross α A δ (k t) * k t + wage α A (k t) - k (t + 1) = fK α A δ (k t) - k (t + 1)
  rw [budget_resources α A δ (k t) (hk t)]

/-! ## The household's problem at given prices -/

theorem household_gain_bound (β : ℝ) (R w a a' : ℕ → ℝ) (hβ : 0 < β) (h0 : a' 0 = a 0)
    (hc : ∀ t, 0 < hcons R w a t) (hc' : ∀ t, 0 < hcons R w a' t)
    (heu : ∀ t, hcons R w a (t + 1) = β * R (t + 1) * hcons R w a t) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * (Real.log (hcons R w a' t) - Real.log (hcons R w a t)) ≤
      -(β ^ T * (a' (T + 1) - a (T + 1)) / hcons R w a T) := by
  induction T with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, one_mul]
    have hl := log_diff_le _ _ (hc' 0) (hc 0)
    have key : hcons R w a' 0 - hcons R w a 0 = -(a' 1 - a 1) := by
      show R 0 * a' 0 + w 0 - a' 1 - (R 0 * a 0 + w 0 - a 1) = -(a' 1 - a 1)
      rw [h0]
      ring
    rw [key, neg_div] at hl
    exact hl
  | succ T ih =>
    rw [sum_range_succ]
    have hx := hc T
    have hy := hc (T + 1)
    have hbp : 0 ≤ β ^ (T + 1) := pow_nonneg hβ.le _
    have hR : 0 < R (T + 1) := by
      by_contra hneg
      have h0' := not_lt.1 hneg
      have : β * R (T + 1) * hcons R w a T ≤ 0 := by nlinarith [mul_pos hβ hx]
      rw [← heu T] at this
      linarith
    have hdiff : hcons R w a' (T + 1) - hcons R w a (T + 1) =
        R (T + 1) * (a' (T + 1) - a (T + 1)) - (a' (T + 1 + 1) - a (T + 1 + 1)) := by
      unfold hcons
      ring
    have hl := log_diff_le _ _ (hc' (T + 1)) hy
    have h1 : β ^ (T + 1) *
        (Real.log (hcons R w a' (T + 1)) - Real.log (hcons R w a (T + 1))) ≤
        β ^ (T + 1) * ((R (T + 1) * (a' (T + 1) - a (T + 1)) -
          (a' (T + 1 + 1) - a (T + 1 + 1))) / hcons R w a (T + 1)) := by
      rw [← hdiff]
      exact mul_le_mul_of_nonneg_left hl hbp
    have h2 : β ^ (T + 1) * ((R (T + 1) * (a' (T + 1) - a (T + 1)) -
          (a' (T + 1 + 1) - a (T + 1 + 1))) / hcons R w a (T + 1)) =
        β ^ T * (a' (T + 1) - a (T + 1)) / hcons R w a T -
          β ^ (T + 1) * (a' (T + 1 + 1) - a (T + 1 + 1)) / hcons R w a (T + 1) := by
      have h3 := hR.ne'
      have h4 := hx.ne'
      have h5 := hβ.ne'
      rw [heu T]
      field_simp
      ring
    linarith

theorem household_le_tail (β : ℝ) (R w a a' : ℕ → ℝ) (hβ : 0 < β) (h0 : a' 0 = a 0)
    (ha' : ∀ t, 0 ≤ a' t) (hc : ∀ t, 0 < hcons R w a t) (hc' : ∀ t, 0 < hcons R w a' t)
    (heu : ∀ t, hcons R w a (t + 1) = β * R (t + 1) * hcons R w a t) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * (Real.log (hcons R w a' t) - Real.log (hcons R w a t)) ≤
      β ^ T * a (T + 1) / hcons R w a T := by
  have hg := household_gain_bound β R w a a' hβ h0 hc hc' heu T
  have hpos : 0 ≤ β ^ T * a' (T + 1) / hcons R w a T :=
    div_nonneg (mul_nonneg (pow_nonneg hβ.le _) (ha' _)) (hc T).le
  have e : -(β ^ T * (a' (T + 1) - a (T + 1)) / hcons R w a T) =
      β ^ T * a (T + 1) / hcons R w a T - β ^ T * a' (T + 1) / hcons R w a T := by ring
  linarith

/-- **At given prices, Euler plus transversality is optimal for the household.** -/
theorem household_optimal (β : ℝ) (R w a a' : ℕ → ℝ) (hβ : 0 < β) (h0 : a' 0 = a 0)
    (ha' : ∀ t, 0 ≤ a' t) (hc : ∀ t, 0 < hcons R w a t) (hc' : ∀ t, 0 < hcons R w a' t)
    (heu : ∀ t, hcons R w a (t + 1) = β * R (t + 1) * hcons R w a t)
    (htvc : Tendsto (fun T : ℕ => β ^ T * a (T + 1) / hcons R w a T) atTop (𝓝 0))
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (hcons R w a t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (hcons R w a' t)) atTop (𝓝 U')) :
    U' ≤ U := by
  have hD : Tendsto (fun T : ℕ => ∑ t ∈ range (T + 1), β ^ t *
      (Real.log (hcons R w a' t) - Real.log (hcons R w a t))) atTop (𝓝 (U' - U)) := by
    have h := (hU'.comp (tendsto_add_atTop_nat 1)).sub (hU.comp (tendsto_add_atTop_nat 1))
    refine h.congr (fun T => ?_)
    simp only [Function.comp, ← sum_sub_distrib, mul_sub]
  have := le_of_tendsto_of_tendsto' hD htvc
    (fun T => household_le_tail β R w a a' hβ h0 ha' hc hc' heu T)
  linarith

/-! ## Planner and market agree -/

theorem equilibrium_cons (α A δ : ℝ) (k : ℕ → ℝ) (hk : ∀ t, 0 < k t) (t : ℕ) :
    hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) k t = cons α A δ k t :=
  household_cons_eq α A δ k hk t

theorem equilibrium_euler (α A β δ : ℝ) (k : ℕ → ℝ) (hk : ∀ t, 0 < k t)
    (heu : ∀ t, cons α A δ k (t + 1) = β * rgross α A δ (k (t + 1)) * cons α A δ k t) (t : ℕ) :
    hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) k (t + 1) =
      β * (fun s => rgross α A δ (k s)) (t + 1) *
        hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) k t := by
  rw [household_cons_eq α A δ k hk, household_cons_eq α A δ k hk]
  exact heu t

/-- **Goods market clearing.** -/
theorem goods_clear (α A δ : ℝ) (k : ℕ → ℝ) (hk : ∀ t, 0 < k t) (t : ℕ) :
    hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) k t + k (t + 1) =
      fK α A δ (k t) := by
  rw [household_cons_eq α A δ k hk]
  unfold RamseySufficient.cons
  ring

/-- **The planner's optimum is a competitive equilibrium.** -/
theorem planner_is_equilibrium (α A β δ : ℝ) (k a' : ℕ → ℝ) (hβ : 0 < β)
    (hk : ∀ t, 0 < k t) (hc : ∀ t, 0 < cons α A δ k t)
    (heu : ∀ t, cons α A δ k (t + 1) = β * rgross α A δ (k (t + 1)) * cons α A δ k t)
    (htvc : Tendsto (fun T : ℕ => β ^ T * k (T + 1) / cons α A δ k T) atTop (𝓝 0))
    (h0 : a' 0 = k 0) (ha' : ∀ t, 0 ≤ a' t)
    (hc' : ∀ t, 0 < hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) a' t)
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (cons α A δ k t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      Real.log (hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) a' t)) atTop
      (𝓝 U')) :
    U' ≤ U := by
  have e := household_cons_eq α A δ k hk
  refine household_optimal β _ _ k a' hβ h0 ha' (fun t => by rw [e]; exact hc t) hc'
    (equilibrium_euler α A β δ k hk heu) (htvc.congr (fun T => by rw [e])) U U'
    (hU.congr (fun n => sum_congr rfl (fun t _ => by rw [e]))) hU'

/-- **A competitive equilibrium is optimal for the planner.** -/
theorem equilibrium_is_planner (α A β δ K0 : ℝ) (k kk : ℕ → ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hβ : 0 < β) (hk0 : k 0 = K0) (hkk0 : kk 0 = K0) (hk : ∀ t, 0 < k t)
    (hkk : ∀ t, 0 < kk t)
    (hc : ∀ t, 0 < hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) k t)
    (hcc : ∀ t, 0 < cons α A δ kk t)
    (heu : ∀ t, hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) k (t + 1) =
      β * rgross α A δ (k (t + 1)) *
        hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) k t)
    (htvc : Tendsto (fun T : ℕ => β ^ T * k (T + 1) /
      hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) k T) atTop (𝓝 0))
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      Real.log (hcons (fun s => rgross α A δ (k s)) (fun s => wage α A (k s)) k t)) atTop
      (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (cons α A δ kk t)) atTop
      (𝓝 U')) :
    U' ≤ U := by
  have e := household_cons_eq α A δ k hk
  refine RamseySufficient.optimal α A β δ K0 k kk hα hα1 hA hβ hk0 hkk0 hk hkk
    (fun t => by rw [← e]; exact hc t) hcc (fun t => by rw [← e, ← e]; exact heu t)
    (htvc.congr (fun T => by rw [e])) U U'
    (hU.congr (fun n => sum_congr rfl (fun t _ => by rw [e]))) hU'

/-! ## The Euler equation is the ownership return of Stage 358 -/

theorem euler_iff_ownership (β R c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') :
    c' = β * R * c ↔ 1 / c = β * R * (1 / ((1 + (c' / c - 1)) * c)) := by
  have e : (1 + (c' / c - 1)) * c = c' := by
    rw [add_sub_cancel, div_mul_cancel₀ _ hc.ne']
  rw [e, mul_one_div, div_eq_div_iff hc.ne' hc'.ne', one_mul]

/-- **The planner's Euler equation is Stage 358's Ramsey rule for ownership.** -/
theorem euler_iff_ramsey_return (β R c c' : ℝ) (hβ : 0 < β) (hc : 0 < c) (hc' : 0 < c') :
    c' = β * R * c ↔ R = (1 + (c' / c - 1)) / β := by
  have hg : 0 < 1 + (c' / c - 1) := by
    rw [add_sub_cancel]; exact div_pos hc' hc
  exact (euler_iff_ownership β R c c' hc hc').trans
    (RamseyOwnership.ramsey_log β R (c' / c - 1) c hβ hc hg)

/-- **Along a planner path the return on ownership is the Ramsey return.** -/
theorem path_return (α A β δ : ℝ) (k : ℕ → ℝ) (hβ : 0 < β) (hc : ∀ t, 0 < cons α A δ k t)
    (heu : ∀ t, cons α A δ k (t + 1) = β * rgross α A δ (k (t + 1)) * cons α A δ k t)
    (t : ℕ) :
    rgross α A δ (k (t + 1)) = (cons α A δ k (t + 1) / cons α A δ k t) / β := by
  have h := (euler_iff_ramsey_return β (rgross α A δ (k (t + 1))) _ _ hβ (hc t)
    (hc (t + 1))).1 (heu t)
  rw [add_sub_cancel] at h
  exact h

end RamseyDecentral

#print axioms RamseyDecentral.rent_marginal
#print axioms RamseyDecentral.wage_marginal
#print axioms RamseyDecentral.out_one
#print axioms RamseyDecentral.firm_exhaust
#print axioms RamseyDecentral.budget_resources
#print axioms RamseyDecentral.household_cons_eq
#print axioms RamseyDecentral.household_gain_bound
#print axioms RamseyDecentral.household_le_tail
#print axioms RamseyDecentral.household_optimal
#print axioms RamseyDecentral.equilibrium_cons
#print axioms RamseyDecentral.equilibrium_euler
#print axioms RamseyDecentral.goods_clear
#print axioms RamseyDecentral.planner_is_equilibrium
#print axioms RamseyDecentral.equilibrium_is_planner
#print axioms RamseyDecentral.euler_iff_ownership
#print axioms RamseyDecentral.euler_iff_ramsey_return
#print axioms RamseyDecentral.path_return
