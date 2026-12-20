/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import WorkerCapital
import StochasticProduction

/-!
# Owners and workers saving in one production economy (Stage 1130)

Stage 1129 took the output path as given. Here output comes from Cobb-Douglas production,
`Y t = A K t^α` with one unit of labour, prices are the marginal products of Stage 966's
`FactorPrices`, and every household is optimal at those prices.

Setting: households `i` with labour `ℓ i ≥ 0` adding up to 1 and capital `k0 i ≥ 0` adding up to
`K0 > 0`. Each has labour or capital. All have log utility and discount `β`; depreciation is full.
Capital follows `K (t + 1) = α β A K t^α`.

* `rent_eq`, `wage_eq`: the return and the wage used by Stage 1129 are the marginal products of
  capital and labour (`FactorPrices.rent`, `FactorPrices.wage`).
* `each_optimal`: every household's plan (Stage 1129's rule) is optimal among its no-borrowing
  plans at these prices.
* `capital_clears`: households' capital adds up to `K t` at every date.
* `goods_clear`: consumption plus next date's capital is output at every date.
* `incomes_exhaust`: households' incomes add up to output.
* `equilibrium`: all of these at once.
* `worker_owns_nothing` (NEGATIVE): a household that starts with labour and no capital owns no
  capital at any date. Ownership stays where it started.

**Built on.** Stage 1129 (`WorkerCapital`), Stage 1124 (`WorkerSaving`), Stage 1116
(`OwnerTransition`), Stage 966 (`FactorPrices`: output, rent, wage as derivatives), the
`EnterpriseInvest` identities `rent_mul` and `wage_mul`, Stages 1108 and 1118 (the saving share
`α β`).

**Status: PARTIAL. Log utility, one discount factor and full depreciation. Household structure is supplied. Capital path is defined by recursion.

**Not claimed.** Partial depreciation. Different discount factors. Labour choice.
-/

namespace JointHouseholdSaving

open scoped BigOperators
open Finset

variable (A α β K0 : ℝ)

/-- Aggregate capital. -/
noncomputable def Kp : ℕ → ℝ
  | 0 => K0
  | t + 1 => α * β * FactorPrices.output A α (Kp t) 1

/-- Output. -/
noncomputable def Yp (t : ℕ) : ℝ := FactorPrices.output A α (Kp A α β K0 t) 1

variable {A α β K0}

theorem output_one (k : ℝ) : FactorPrices.output A α k 1 = A * k ^ α := by
  simp [FactorPrices.output, Real.one_rpow]

theorem Kp_pos (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0) :
    ∀ t, 0 < Kp A α β K0 t
  | 0 => hK0
  | t + 1 => by
    rw [Kp, output_one]
    have := Real.rpow_pos_of_pos (Kp_pos hA hα hβ hK0 t) α
    positivity

theorem Yp_pos (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    0 < Yp A α β K0 t := by
  rw [Yp, output_one]
  have := Real.rpow_pos_of_pos (Kp_pos hA hα hβ hK0 t) α
  positivity

theorem law (t : ℕ) : Kp A α β K0 (t + 1) = α * β * Yp A α β K0 t := rfl

/-- **The return is the marginal product of capital.** -/
theorem rent_eq (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    WorkerCapital.R α (Yp A α β K0) (Kp A α β K0) t =
      FactorPrices.rent A α (Kp A α β K0 t) 1 := by
  have hK := Kp_pos hA hα hβ hK0 t
  have := EnterpriseInvest.rent_mul A α (Kp A α β K0 t) 1 hK
  unfold WorkerCapital.R Yp
  rw [div_eq_iff hK.ne', this]

/-- **The wage is the marginal product of labour.** -/
theorem wage_eq (ℓ : ℝ) (t : ℕ) :
    WorkerCapital.wage α (Yp A α β K0) ℓ t = ℓ * FactorPrices.wage A α (Kp A α β K0 t) 1 := by
  have := EnterpriseInvest.wage_mul A α (Kp A α β K0 t) 1 one_pos
  rw [mul_one] at this
  unfold WorkerCapital.wage Yp
  rw [this]

/-- The households. -/
structure Households (ι : Type*) [Fintype ι] (K0 : ℝ) where
  ℓ : ι → ℝ
  k0 : ι → ℝ
  ℓ_nonneg : ∀ i, 0 ≤ ℓ i
  k0_nonneg : ∀ i, 0 ≤ k0 i
  has : ∀ i, 0 < ℓ i ∨ 0 < k0 i
  ℓ_sum : ∑ i, ℓ i = 1
  k0_sum : ∑ i, k0 i = K0

variable {ι : Type*} [Fintype ι]

/-- Household `i`'s capital. -/
noncomputable def kap (A α β K0 : ℝ) (h : Households ι K0) (i : ι) (t : ℕ) : ℝ :=
  WorkerCapital.kpath α β (Yp A α β K0) (Kp A α β K0) (h.k0 i) t

/-- Household `i`'s consumption. -/
noncomputable def con (A α β K0 : ℝ) (h : Households ι K0) (i : ι) (t : ℕ) : ℝ :=
  WorkerCapital.cons α β (Yp A α β K0) (Kp A α β K0) (h.ℓ i) (h.k0 i) t

/-- Household `i`'s income. -/
noncomputable def inc (A α β K0 : ℝ) (h : Households ι K0) (i : ι) (t : ℕ) : ℝ :=
  WorkerCapital.assets α β (Yp A α β K0) (Kp A α β K0) (h.ℓ i) (h.k0 i) t

/-- **Every household is optimal among its no-borrowing plans.** -/
theorem each_optimal (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hK0 : 0 < K0) (h : Households ι K0) (i : ι) {a' c' : ℕ → ℝ}
    (ha0 : a' 0 = inc A α β K0 h i 0)
    (ha : ∀ t, a' (t + 1) = FactorPrices.rent A α (Kp A α β K0 (t + 1)) 1 * (a' t - c' t) +
      h.ℓ i * FactorPrices.wage A α (Kp A α β K0 (t + 1)) 1)
    (hc : ∀ t, 0 < c' t) (hnb : ∀ t, c' t ≤ a' t) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c' t) - Real.log (con A α β K0 h i t)) ≤
      β ^ n / (1 - β) := by
  refine WorkerCapital.worker_optimal hα hα1 hβ hβ1 (Yp_pos hA hα hβ hK0) (Kp_pos hA hα hβ hK0)
    law (h.ℓ_nonneg i) (h.k0_nonneg i) (h.has i) ha0 (fun t => ?_) hc hnb n
  rw [ha t, rent_eq hA hα hβ hK0, wage_eq]

/-- **The capital market clears.** -/
theorem capital_clears (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : Households ι K0) (t : ℕ) : ∑ i, kap A α β K0 h i t = Kp A α β K0 t :=
  WorkerCapital.market_clears (Kp_pos hA hα hβ hK0) law univ h.k0 h.k0_sum t

theorem RK (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    WorkerCapital.R α (Yp A α β K0) (Kp A α β K0) t * Kp A α β K0 t = α * Yp A α β K0 t := by
  unfold WorkerCapital.R
  field_simp [(Kp_pos hA hα hβ hK0 t).ne']

/-- **Incomes add up to output.** -/
theorem incomes_exhaust (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : Households ι K0) (t : ℕ) : ∑ i, inc A α β K0 h i t = Yp A α β K0 t := by
  have hk := capital_clears hA hα hβ hK0 h t
  unfold kap at hk
  unfold inc WorkerCapital.assets WorkerCapital.wage
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, hk, h.ℓ_sum, RK hA hα hβ hK0]
  ring

/-- **Goods clear: consumption plus next date's capital is output.** -/
theorem goods_clear (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : Households ι K0) (t : ℕ) :
    ∑ i, con A α β K0 h i t + Kp A α β K0 (t + 1) = Yp A α β K0 t := by
  have hk := capital_clears hA hα hβ hK0 h t
  unfold kap at hk
  unfold con WorkerCapital.cons WorkerCapital.wage
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, hk, h.ℓ_sum, RK hA hα hβ hK0, law]
  ring

/-- **The joint equilibrium.** Prices are marginal products, every household is optimal,
capital and goods clear, incomes exhaust output. -/
theorem equilibrium (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hK0 : 0 < K0) (h : Households ι K0) :
    (∀ t, WorkerCapital.R α (Yp A α β K0) (Kp A α β K0) t =
      FactorPrices.rent A α (Kp A α β K0 t) 1) ∧
    (∀ t, ∑ i, kap A α β K0 h i t = Kp A α β K0 t) ∧
    (∀ t, ∑ i, con A α β K0 h i t + Kp A α β K0 (t + 1) = Yp A α β K0 t) ∧
    (∀ t, ∑ i, inc A α β K0 h i t = Yp A α β K0 t) ∧
    (∀ i {a' c' : ℕ → ℝ}, a' 0 = inc A α β K0 h i 0 →
      (∀ t, a' (t + 1) = FactorPrices.rent A α (Kp A α β K0 (t + 1)) 1 * (a' t - c' t) +
        h.ℓ i * FactorPrices.wage A α (Kp A α β K0 (t + 1)) 1) →
      (∀ t, 0 < c' t) → (∀ t, c' t ≤ a' t) → ∀ n,
      ∑ t ∈ range n, β ^ t * (Real.log (c' t) - Real.log (con A α β K0 h i t)) ≤
        β ^ n / (1 - β)) :=
  ⟨rent_eq hA hα hβ hK0, capital_clears hA hα hβ hK0 h, goods_clear hA hα hβ hK0 h,
    incomes_exhaust hA hα hβ hK0 h,
    fun i _ _ ha0 ha hc hnb n => each_optimal hA hα hα1 hβ hβ1 hK0 h i ha0 ha hc hnb n⟩

/-- **NEGATIVE: a worker without capital never owns any.** -/
theorem worker_owns_nothing (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : Households ι K0) {i : ι} (hi : h.k0 i = 0) (t : ℕ) : kap A α β K0 h i t = 0 := by
  unfold kap; rw [hi]
  exact WorkerCapital.no_capital_stays (Kp_pos hA hα hβ hK0) law t

end JointHouseholdSaving

#print axioms JointHouseholdSaving.rent_eq
#print axioms JointHouseholdSaving.wage_eq
#print axioms JointHouseholdSaving.each_optimal
#print axioms JointHouseholdSaving.capital_clears
#print axioms JointHouseholdSaving.incomes_exhaust
#print axioms JointHouseholdSaving.goods_clear
#print axioms JointHouseholdSaving.equilibrium
#print axioms JointHouseholdSaving.worker_owns_nothing
