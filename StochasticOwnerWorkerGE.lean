/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EndogenousStationaryGE

/-!
# The owner and worker economy under productivity shocks (Stage 1132)

Stages 1130 and 1131 had no shocks. Here productivity `Z (h t)` follows any history `h` of a
shock state. Capital follows Stage 1108's path with the saving share `α β`:
`K (t + 1) = α β Z (h t) K t^α`, the path `StochasticProduction.path Z α (α β) h K0`.

* `rent_eq`, `wage_eq`: the return and the wage are the marginal products at the realised
  shock.
* `boundary`: along every history the worker's condition of Stage 1128 holds with equality,
  `β R (t + 1) w t = w (t + 1)`, whatever the next shock. So the worker's Euler equation holds
  state by state, not only on average.
* `each_optimal`: along every history, every household's plan is optimal among all no-borrowing
  plans, even plans that know the whole history in advance. So it is optimal in expectation
  under any probability on histories.
* `capital_clears`, `goods_clear`, `incomes_exhaust`: markets clear at every date of every
  history.
* `wage_risk` (NEGATIVE): a household with labour and no capital consumes exactly its wage,
  `ℓ (1 - α) Z (h t) K t^α`. Two histories that agree up to date `t` and differ in the shock at
  `t` give it different consumption. Ownership as given here shares no wage risk.

**Built on.** Stage 1129 (`WorkerCapital`: `worker_optimal`, `holding_eq`, `market_clears`,
`no_capital_stays`), Stage 1130 (`Households`, `output_one`), Stage 1108
(`StochasticProduction.path`, `path_pos`), Stage 1118 (the share `α β` is optimal for owners
under shocks), Stage 966 (`FactorPrices`), `EnterpriseInvest.rent_mul`, `wage_mul`.

**Status: PARTIAL.** PROVED for full depreciation and log utility along every history. Partial
depreciation with workers under shocks is OPEN (Stage 1123 covers owners alone).

**Not claimed.** Insurance between households. A stationary law for capital (it takes a
continuum of values).
-/

namespace StochasticOwnerWorkerGE

open scoped BigOperators
open Finset JointHouseholdSaving

variable {S : Type*} {Z : S → ℝ} {α β K0 : ℝ} (h : ℕ → S)

/-- Capital along history `h`. -/
noncomputable def Kh (Z : S → ℝ) (α β K0 : ℝ) (h : ℕ → S) : ℕ → ℝ :=
  StochasticProduction.path Z α (α * β) h K0

/-- Output along history `h`. -/
noncomputable def Yh (Z : S → ℝ) (α β K0 : ℝ) (h : ℕ → S) (t : ℕ) : ℝ :=
  FactorPrices.output (Z (h t)) α (Kh Z α β K0 h t) 1

theorem law (t : ℕ) : Kh Z α β K0 h (t + 1) = α * β * Yh Z α β K0 h t := rfl

theorem Kh_pos (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    0 < Kh Z α β K0 h t :=
  StochasticProduction.path_pos hZ (mul_pos hα hβ) hK0 h t

theorem Yh_pos (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    0 < Yh Z α β K0 h t := by
  rw [Yh, output_one]
  have := Real.rpow_pos_of_pos (Kh_pos h hZ hα hβ hK0 t) α
  have := hZ (h t)
  positivity

theorem rent_eq (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    WorkerCapital.R α (Yh Z α β K0 h) (Kh Z α β K0 h) t =
      FactorPrices.rent (Z (h t)) α (Kh Z α β K0 h t) 1 := by
  have hK := Kh_pos h hZ hα hβ hK0 t
  have := EnterpriseInvest.rent_mul (Z (h t)) α (Kh Z α β K0 h t) 1 hK
  unfold WorkerCapital.R Yh
  rw [div_eq_iff hK.ne', this]

theorem wage_eq (ℓ : ℝ) (t : ℕ) :
    WorkerCapital.wage α (Yh Z α β K0 h) ℓ t =
      ℓ * FactorPrices.wage (Z (h t)) α (Kh Z α β K0 h t) 1 := by
  have := EnterpriseInvest.wage_mul (Z (h t)) α (Kh Z α β K0 h t) 1 one_pos
  rw [mul_one] at this
  unfold WorkerCapital.wage Yh
  rw [this]

/-- **The worker's Euler condition holds state by state.** -/
theorem boundary (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0) (ℓ : ℝ)
    (t : ℕ) :
    β * WorkerCapital.R α (Yh Z α β K0 h) (Kh Z α β K0 h) (t + 1) *
      WorkerCapital.wage α (Yh Z α β K0 h) ℓ t = WorkerCapital.wage α (Yh Z α β K0 h) ℓ (t + 1) :=
  WorkerCapital.boundary hα hβ (Yh_pos h hZ hα hβ hK0) (law h) ℓ t

variable {ι : Type*} [Fintype ι]

/-- Household `i`'s capital along `h`. -/
noncomputable def kap (Z : S → ℝ) (α β K0 : ℝ) (h : ℕ → S) (H : Households ι K0) (i : ι)
    (t : ℕ) : ℝ :=
  WorkerCapital.kpath α β (Yh Z α β K0 h) (Kh Z α β K0 h) (H.k0 i) t

/-- Household `i`'s consumption along `h`. -/
noncomputable def con (Z : S → ℝ) (α β K0 : ℝ) (h : ℕ → S) (H : Households ι K0) (i : ι)
    (t : ℕ) : ℝ :=
  WorkerCapital.cons α β (Yh Z α β K0 h) (Kh Z α β K0 h) (H.ℓ i) (H.k0 i) t

/-- Household `i`'s income along `h`. -/
noncomputable def inc (Z : S → ℝ) (α β K0 : ℝ) (h : ℕ → S) (H : Households ι K0) (i : ι)
    (t : ℕ) : ℝ :=
  WorkerCapital.assets α β (Yh Z α β K0 h) (Kh Z α β K0 h) (H.ℓ i) (H.k0 i) t

/-- **Every household is optimal along every history**, against plans that may know it. -/
theorem each_optimal (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β)
    (hβ1 : β < 1) (hK0 : 0 < K0) (H : Households ι K0) (i : ι) {a' c' : ℕ → ℝ}
    (ha0 : a' 0 = inc Z α β K0 h H i 0)
    (ha : ∀ t, a' (t + 1) =
      FactorPrices.rent (Z (h (t + 1))) α (Kh Z α β K0 h (t + 1)) 1 * (a' t - c' t) +
        H.ℓ i * FactorPrices.wage (Z (h (t + 1))) α (Kh Z α β K0 h (t + 1)) 1)
    (hc : ∀ t, 0 < c' t) (hnb : ∀ t, c' t ≤ a' t) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c' t) - Real.log (con Z α β K0 h H i t)) ≤
      β ^ n / (1 - β) := by
  refine WorkerCapital.worker_optimal hα hα1 hβ hβ1 (Yh_pos h hZ hα hβ hK0)
    (Kh_pos h hZ hα hβ hK0) (law h) (H.ℓ_nonneg i) (H.k0_nonneg i) (H.has i) ha0
    (fun t => ?_) hc hnb n
  rw [ha t, rent_eq h hZ hα hβ hK0, wage_eq]

theorem capital_clears (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (H : Households ι K0) (t : ℕ) : ∑ i, kap Z α β K0 h H i t = Kh Z α β K0 h t :=
  WorkerCapital.market_clears (Kh_pos h hZ hα hβ hK0) (law h) univ H.k0 H.k0_sum t

theorem RK (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0) (t : ℕ) :
    WorkerCapital.R α (Yh Z α β K0 h) (Kh Z α β K0 h) t * Kh Z α β K0 h t =
      α * Yh Z α β K0 h t := by
  unfold WorkerCapital.R
  field_simp [(Kh_pos h hZ hα hβ hK0 t).ne']

theorem incomes_exhaust (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (H : Households ι K0) (t : ℕ) : ∑ i, inc Z α β K0 h H i t = Yh Z α β K0 h t := by
  have hk := capital_clears h hZ hα hβ hK0 H t
  unfold kap at hk
  unfold inc WorkerCapital.assets WorkerCapital.wage
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, hk, H.ℓ_sum, RK h hZ hα hβ hK0]
  ring

theorem goods_clear (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (H : Households ι K0) (t : ℕ) :
    ∑ i, con Z α β K0 h H i t + Kh Z α β K0 h (t + 1) = Yh Z α β K0 h t := by
  have hk := capital_clears h hZ hα hβ hK0 H t
  unfold kap at hk
  unfold con WorkerCapital.cons WorkerCapital.wage
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, hk, H.ℓ_sum, RK h hZ hα hβ hK0, law]
  ring

/-- **NEGATIVE: a worker without capital bears its wage risk in full.** -/
theorem wage_risk (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0)
    (H : Households ι K0) {i : ι} (hi : H.k0 i = 0) (hℓ : 0 < H.ℓ i) (h' : ℕ → S) (t : ℕ)
    (hagree : ∀ j < t, h j = h' j) (hdiff : Z (h t) ≠ Z (h' t)) :
    con Z α β K0 h H i t ≠ con Z α β K0 h' H i t := by
  have hK : Kh Z α β K0 h t = Kh Z α β K0 h' t := by
    unfold Kh
    have : ∀ j ≤ t, StochasticProduction.path Z α (α * β) h K0 j =
        StochasticProduction.path Z α (α * β) h' K0 j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        show StochasticProduction.next (Z (h j)) α (α * β) _ =
          StochasticProduction.next (Z (h' j)) α (α * β) _
        rw [ih (by omega), hagree j (by omega)]
    exact this t le_rfl
  have e : ∀ g : ℕ → S, con Z α β K0 g H i t =
      H.ℓ i * ((1 - α) * (Z (g t) * Kh Z α β K0 g t ^ α)) := by
    intro g
    unfold con WorkerCapital.cons WorkerCapital.wage
    rw [hi, WorkerCapital.no_capital_stays (Kh_pos g hZ hα hβ hK0) (law g)]
    unfold Yh
    rw [output_one]
    ring
  rw [e h, e h', hK]
  intro heq
  have hKa := Real.rpow_pos_of_pos (Kh_pos h' hZ hα hβ hK0 t) α
  have h1 : (0 : ℝ) < H.ℓ i * (1 - α) := mul_pos hℓ (by linarith)
  apply hdiff
  have h0 : (H.ℓ i * (1 - α) * Kh Z α β K0 h' t ^ α) * (Z (h t) - Z (h' t)) = 0 := by
    linear_combination heq
  rcases mul_eq_zero.1 h0 with h2 | h2
  · exact absurd h2 (mul_pos h1 hKa).ne'
  · linarith

end StochasticOwnerWorkerGE

#print axioms StochasticOwnerWorkerGE.rent_eq
#print axioms StochasticOwnerWorkerGE.wage_eq
#print axioms StochasticOwnerWorkerGE.boundary
#print axioms StochasticOwnerWorkerGE.each_optimal
#print axioms StochasticOwnerWorkerGE.capital_clears
#print axioms StochasticOwnerWorkerGE.incomes_exhaust
#print axioms StochasticOwnerWorkerGE.goods_clear
#print axioms StochasticOwnerWorkerGE.wage_risk
