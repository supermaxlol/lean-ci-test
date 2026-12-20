/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HandToMouth

/-!
# Workers' saving becomes capital (Stage 1129)

Stage 1124 derived workers' saving for given paths of wages and returns. Here the wages and
returns come from the capital that saving builds.

Setting: full depreciation, output `Y t > 0`, capital `K t > 0`, capital share `0 < α < 1`.
Competitive prices with Cobb-Douglas output: the gross return is `R t = α Y t / K t` and the wage
is `(1 - α) Y t` per unit of labour. Capital follows the log saving rule of Stages 1108 and 1118,
`K (t + 1) = α β Y t`. A household holds capital `k t` and `ℓ ≥ 0` units of labour, and earns `R t k t` plus `ℓ` wages.
Owners are the households with `ℓ = 0`.

* `value_of_wages`: along this path the value of future wages is `H t = β / (1 - β) ℓ (1 - α) Y t`,
  and it meets Stage 1124's recursion.
* `rule_eq`: Stage 1124's rule `(1 - β)(a + H)` is to consume the whole wage and `1 - β` of
  capital income. It carries `β R t k t`, never a negative amount.
* `worker_optimal`: so the rule is optimal among all no-borrowing plans (Stage 1124's
  `no_borrowing_optimal`), with Stage 1116's bound `β^n / (1 - β)`.
* `holding_eq`: whoever holds capital, the holding is `k 0 / K 0 · K t`. So worker and owner
  holdings that add up to `K 0` add up to `K t` at every date (`market_clears`): the saving rule
  that builds capital is the households' own choice.
* `boundary`: the path meets Stage 1128's condition `β R (t + 1) w t ≤ w (t + 1)` with equality, so
  a worker with no capital is optimally hand-to-mouth (`zero_capital_optimal`).
* `share_frozen` (NEGATIVE): each household's share of capital never moves. A worker who starts
  with no capital never gets any. Saving alone does not spread ownership.

**Built on.** Stage 1124 (`WorkerSaving`), Stage 1128 (`HandToMouth`), Stage 1116
(`OwnerTransition`: `Plan`, `polC`, `polW`, `D`), Stages 1108 and 1118 (`K (t + 1) = α β Y t`).

**Status: PARTIAL. Log utility, common patience and full depreciation. Output path is given. Capital law is assumed, not derived. Optimality is a gain bound.
output path with the stated prices.

**Not claimed.** Partial depreciation (Stage 1117 shows the owners' share then moves). Different
discounts. That `Y` is `A K^α L^(1-α)` is the reading of the prices, not used in the proofs.
-/

namespace WorkerCapital

open scoped BigOperators
open Finset

variable (α β : ℝ) (Y K : ℕ → ℝ)

/-- Gross return on capital. -/
noncomputable def R (t : ℕ) : ℝ := α * Y t / K t

/-- The wage income of `ℓ` units of labour. -/
def wage (ℓ : ℝ) (t : ℕ) : ℝ := ℓ * ((1 - α) * Y t)

/-- The value of future wages. -/
noncomputable def H (ℓ : ℝ) (t : ℕ) : ℝ := β / (1 - β) * wage α Y ℓ t

/-- A household's capital from holding `k0` at date 0 and saving `β` of capital income. -/
noncomputable def kpath (k0 : ℝ) : ℕ → ℝ
  | 0 => k0
  | t + 1 => β * R α Y K t * kpath k0 t

/-- Financial wealth: capital income plus the wage. -/
noncomputable def assets (ℓ k0 : ℝ) (t : ℕ) : ℝ := R α Y K t * kpath α β Y K k0 t + wage α Y ℓ t

/-- Consumption: the whole wage and `1 - β` of capital income. -/
noncomputable def cons (ℓ k0 : ℝ) (t : ℕ) : ℝ :=
  wage α Y ℓ t + (1 - β) * (R α Y K t * kpath α β Y K k0 t)

variable {α β Y K}

theorem R_pos (hα : 0 < α) (hY : ∀ t, 0 < Y t) (hK : ∀ t, 0 < K t) (t : ℕ) : 0 < R α Y K t :=
  div_pos (mul_pos hα (hY t)) (hK t)

/-- **The value of future wages meets Stage 1124's recursion.** -/
theorem value_of_wages (hβ1 : β < 1) (hα : 0 < α) (hY : ∀ t, 0 < Y t)
    (hlaw : ∀ t, K (t + 1) = α * β * Y t) (hβ : 0 < β) (ℓ : ℝ) (t : ℕ) :
    R α Y K (t + 1) * H α β Y ℓ t = wage α Y ℓ (t + 1) + H α β Y ℓ (t + 1) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  have hy := (hY t).ne'
  unfold R H wage
  rw [hlaw t]
  field_simp
  ring

/-- **Stage 1124's rule is: consume the wage and `1 - β` of capital income.** -/
theorem rule_eq (hβ1 : β < 1) (ℓ k0 : ℝ) (t : ℕ) :
    cons α β Y K ℓ k0 t = (1 - β) * (assets α β Y K ℓ k0 t + H α β Y ℓ t) := by
  have h1 : (1 - β) ≠ 0 := by linarith
  unfold cons assets H
  field_simp
  ring

/-- What the rule carries is next date's capital. -/
theorem carry (ℓ k0 : ℝ) (t : ℕ) :
    assets α β Y K ℓ k0 t - cons α β Y K ℓ k0 t = kpath α β Y K k0 (t + 1) := by
  simp only [assets, cons, kpath]; ring

theorem assets_law (ℓ k0 : ℝ) (t : ℕ) :
    assets α β Y K ℓ k0 (t + 1) =
      R α Y K (t + 1) * (assets α β Y K ℓ k0 t - cons α β Y K ℓ k0 t) + wage α Y ℓ (t + 1) := by
  rw [carry]; rfl

/-- **Holdings scale with aggregate capital.** -/
theorem holding_eq (hK : ∀ t, 0 < K t) (hlaw : ∀ t, K (t + 1) = α * β * Y t) (k0 : ℝ) :
    ∀ t, kpath α β Y K k0 t = k0 / K 0 * K t
  | 0 => by have := (hK 0).ne'; simp [kpath]; field_simp
  | t + 1 => by
    rw [kpath, holding_eq hK hlaw k0 t, hlaw t]
    unfold R
    have := (hK t).ne'
    field_simp

theorem kpath_nonneg (hK : ∀ t, 0 < K t) (hlaw : ∀ t, K (t + 1) = α * β * Y t) {k0 : ℝ}
    (hk : 0 ≤ k0) (t : ℕ) : 0 ≤ kpath α β Y K k0 t := by
  rw [holding_eq hK hlaw]; exact mul_nonneg (div_nonneg hk (hK 0).le) (hK t).le

/-- **Capital market clears**: holdings that add up to `K 0` add up to `K t` at every date. -/
theorem market_clears (hK : ∀ t, 0 < K t) (hlaw : ∀ t, K (t + 1) = α * β * Y t)
    {ι : Type*} (s : Finset ι) (k0 : ι → ℝ) (h0 : ∑ i ∈ s, k0 i = K 0) (t : ℕ) :
    ∑ i ∈ s, kpath α β Y K (k0 i) t = K t := by
  simp only [holding_eq hK hlaw, ← sum_mul, ← sum_div, h0, div_self (hK 0).ne', one_mul]

/-- **NEGATIVE: each share is frozen.** -/
theorem share_frozen (hK : ∀ t, 0 < K t) (hlaw : ∀ t, K (t + 1) = α * β * Y t) (k0 : ℝ)
    (t : ℕ) : kpath α β Y K k0 t / K t = k0 / K 0 := by
  rw [holding_eq hK hlaw]; field_simp [(hK t).ne']

theorem no_capital_stays (hK : ∀ t, 0 < K t) (hlaw : ∀ t, K (t + 1) = α * β * Y t) (t : ℕ) :
    kpath α β Y K 0 t = 0 := by
  rw [holding_eq hK hlaw]; simp

/-- Total wealth under the rule is Stage 1116's policy wealth. -/
theorem total_eq_polW (hβ1 : β < 1) (hα : 0 < α) (hY : ∀ t, 0 < Y t)
    (hlaw : ∀ t, K (t + 1) = α * β * Y t) (hβ : 0 < β) (ℓ k0 : ℝ) :
    ∀ t, assets α β Y K ℓ k0 t + H α β Y ℓ t =
      OwnerTransition.polW β (assets α β Y K ℓ k0 0 + H α β Y ℓ 0) (R α Y K) t
  | 0 => by simp [OwnerTransition.polW, OwnerTransition.D]
  | t + 1 => by
    have ih := total_eq_polW hβ1 hα hY hlaw hβ ℓ k0 t
    have e1 := assets_law (α := α) (β := β) (Y := Y) (K := K) ℓ k0 t
    have e2 := value_of_wages hβ1 hα hY hlaw hβ ℓ t
    have e3 := rule_eq (α := α) (Y := Y) (K := K) hβ1 ℓ k0 t
    unfold OwnerTransition.polW at *
    rw [OwnerTransition.D_succ, e1, pow_succ]
    linear_combination R α Y K (t + 1) * (β * ih - e3) - e2

theorem cons_eq_polC (hβ1 : β < 1) (hα : 0 < α) (hY : ∀ t, 0 < Y t)
    (hlaw : ∀ t, K (t + 1) = α * β * Y t) (hβ : 0 < β) (ℓ k0 : ℝ) (t : ℕ) :
    cons α β Y K ℓ k0 t =
      OwnerTransition.polC β (assets α β Y K ℓ k0 0 + H α β Y ℓ 0) (R α Y K) t := by
  rw [rule_eq hβ1, total_eq_polW hβ1 hα hY hlaw hβ]; rfl

/-- **The rule is optimal among no-borrowing plans.** A plan `c'` with financial wealth `a'`,
starting from the same wealth, gains at most `β^n / (1 - β)` by date `n`. The household has
labour or capital: `0 < ℓ` or `0 < k0`. -/
theorem worker_optimal (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hY : ∀ t, 0 < Y t) (hK : ∀ t, 0 < K t) (hlaw : ∀ t, K (t + 1) = α * β * Y t)
    {ℓ k0 : ℝ} (hℓ : 0 ≤ ℓ) (hk : 0 ≤ k0) (hpos : 0 < ℓ ∨ 0 < k0) {a' c' : ℕ → ℝ}
    (ha0 : a' 0 = assets α β Y K ℓ k0 0)
    (ha : ∀ t, a' (t + 1) = R α Y K (t + 1) * (a' t - c' t) + wage α Y ℓ (t + 1))
    (hc : ∀ t, 0 < c' t) (hnb : ∀ t, c' t ≤ a' t) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c' t) - Real.log (cons α β Y K ℓ k0 t)) ≤
      β ^ n / (1 - β) := by
  have hw : ∀ t, 0 ≤ wage α Y ℓ t := fun t =>
    mul_nonneg hℓ (mul_nonneg (by linarith) (hY t).le)
  have hH0 : ∀ t, 0 ≤ H α β Y ℓ t := fun t =>
    mul_nonneg (div_nonneg hβ.le (by linarith)) (hw t)
  have hX : 0 < a' 0 + H α β Y ℓ 0 := by
    rw [ha0]; unfold assets
    have hR0 := R_pos hα hY hK 0
    have h1 : 0 < R α Y K 0 * kpath α β Y K k0 0 + wage α Y ℓ 0 := by
      rcases hpos with h | h
      · have := mul_nonneg hR0.le (kpath_nonneg hK hlaw hk 0)
        have : 0 < wage α Y ℓ 0 := mul_pos h (mul_pos (by linarith) (hY 0))
        linarith
      · have : 0 < R α Y K 0 * kpath α β Y K k0 0 := mul_pos hR0 h
        linarith [hw 0]
    linarith [hH0 0]
  have := WorkerSaving.no_borrowing_optimal (R_pos hα hY hK) hβ hβ1 hX hH0
    (value_of_wages hβ1 hα hY hlaw hβ ℓ) ha hc hnb n
  simpa only [ha0, ← cons_eq_polC hβ1 hα hY hlaw hβ] using this

/-- **The path sits on Stage 1128's boundary.** -/
theorem boundary (hα : 0 < α) (hβ : 0 < β) (hY : ∀ t, 0 < Y t)
    (hlaw : ∀ t, K (t + 1) = α * β * Y t) (ℓ : ℝ) (t : ℕ) :
    β * R α Y K (t + 1) * wage α Y ℓ t = wage α Y ℓ (t + 1) := by
  unfold R wage; rw [hlaw t]
  have := (hY t).ne'; have := hα.ne'; have := hβ.ne'
  field_simp

/-- **A worker with no capital is optimally hand-to-mouth** (Stage 1128, no transversality). -/
theorem zero_capital_optimal (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hY : ∀ t, 0 < Y t)
    (hK : ∀ t, 0 < K t) (hlaw : ∀ t, K (t + 1) = α * β * Y t) {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a' c' : ℕ → ℝ} (ha0 : a' 0 = wage α Y ℓ 0)
    (ha : ∀ t, a' (t + 1) = R α Y K (t + 1) * (a' t - c' t) + wage α Y ℓ (t + 1))
    (hc : ∀ t, 0 < c' t) (hnb : ∀ t, c' t ≤ a' t) (n : ℕ) :
    ∑ t ∈ range n, β ^ t * (Real.log (c' t) - Real.log (wage α Y ℓ t)) ≤ 0 :=
  HandToMouth.hand_to_mouth_optimal hβ (R_pos hα hY hK)
    (fun t => mul_pos hℓ (mul_pos (by linarith) (hY t))) ha0 ha hc hnb
    (fun t => (boundary hα hβ hY hlaw ℓ t).le) n

end WorkerCapital

#print axioms WorkerCapital.value_of_wages
#print axioms WorkerCapital.rule_eq
#print axioms WorkerCapital.carry
#print axioms WorkerCapital.holding_eq
#print axioms WorkerCapital.market_clears
#print axioms WorkerCapital.share_frozen
#print axioms WorkerCapital.no_capital_stays
#print axioms WorkerCapital.cons_eq_polC
#print axioms WorkerCapital.worker_optimal
#print axioms WorkerCapital.boundary
#print axioms WorkerCapital.zero_capital_optimal
