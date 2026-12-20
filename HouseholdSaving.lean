/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import IntegratedStationary

/-!
# Saving from household choice at the stationary state (Stage 1106)

Setting: a stationary equilibrium of the integrated economy (Stage 1015, `IsStationary`) with
saving share `s > 0`, and households with log utility, leisure weight `φ > 0` and discount
factor `β ∈ (0, 1)` (Stage 1011). The gross return on holdings is `R = 1 - δ + r`.

**Results.**
* `rent_capital`: rent times capital is `α` times output.
* `stationary_rent`: at a stationary state, `r = α δ / s`.
* `saving_pinned`: households' Euler equation holds with constant holdings, `β R = 1`, exactly
  when `s = s* = α β δ / (1 - β (1 - δ))`. So household optimisation pins down the saving
  share: no other `s` has a stationary state that households would choose to keep.
* `constant_plan_optimal`: when `β R = 1`, every household's constant plan (keep holdings
  `a0`, consume the net return `(R - 1) a0` plus wages, work `lopt w ((R - 1) a0) φ` hours) is
  optimal among all no-borrowing plans with the same starting holdings. This is Stage 1011's
  sufficiency theorem applied to the stationary prices.
* `aggregate_consumption`: summed over holdings, consumption is `(1 - s)` times output, so the
  households' own plans add up to the economy's saving share.
* `saving_pinned_witness`: the hypotheses are inhabited. One type, `α = δ = β = 1 / 2`,
  `s = 1 / 6`. A stationary state exists, `r = 3 / 2`, and the Euler equation holds.
* `euler_without_stationary_NEGATIVE` (NEGATIVE): without a stationary state, the Euler
  equation can hold at a saving share other than `s*`.

**What this closes.** Stages 1014, 1015, 1025 and 1028 take `s` as given. At the stationary
state, `s` is now derived: it is the one value at which households' optimal plans sustain the
stationary state.

**Built on.** Stage 1011 (`HouseholdPlan.optimal`, `lopt_intra`), Stage 1015
(`IsStationary`, `sstar_intensity`), Stage 1003 (`lopt_mem`), Stage 1005 (`euler`).

**Not claimed here.** Saving along the transition: the fixed point that makes saving optimal at
every date of a non-stationary path is OPEN. The fractions `κ_i` are not pinned: with `β R = 1`
every constant holding is optimal, so any stationary split is consistent with choice.
Dividends inside the hours decision at the level of the whole economy are Stage 1107.
-/

namespace HouseholdSaving

open scoped BigOperators
open Finset Filter Topology FactorPrices IntegratedStationary HouseholdPlan LabourAllTypes

variable {I : Type*} [Fintype I]

theorem rent_capital (A α K L : ℝ) (hK : 0 < K) :
    rent A α K L * K = α * output A α K L := by
  unfold rent output
  rw [Real.rpow_sub_one hK.ne']
  field_simp

theorem stationary_rent {μ m φ κ : I → ℝ} {A α s δ lam K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (hs : 0 < s) :
    r = α * δ / s := by
  have hacc := S.accum
  have hrk := rent_capital A α K L S.K_pos
  rw [← S.rent_eq] at hrk
  have hK := S.K_pos
  have h0 : (r * s - α * δ) * K = 0 := by linear_combination s * hrk - α * hacc
  have h1 : r * s = α * δ := by
    have := (mul_eq_zero.mp h0).resolve_right hK.ne'
    linarith
  rw [eq_div_iff hs.ne']
  exact h1

theorem saving_pinned {μ m φ κ : I → ℝ} {A α s δ lam K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (hs : 0 < s) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) :
    β * (1 - δ + r) = 1 ↔ s = LabourConverge.sstar α β δ := by
  rw [stationary_rent S hs]
  have hd : 0 < 1 - β * (1 - δ) := by nlinarith
  unfold LabourConverge.sstar
  constructor
  · intro h
    field_simp
    field_simp at h
    nlinarith
  · intro h
    rw [h]
    have hα : α ≠ 0 := by
      rintro rfl
      simp at h
      linarith
    field_simp
    ring

/-- The constant plan: keep holdings `a0`, work `lopt` hours on net return income. -/
noncomputable def hoursAt (R w φ a0 : ℝ) : ℝ := lopt w ((R - 1) * a0) φ

theorem constant_plan_optimal {β φ R w a0 : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hφ : 0 < φ)
    (hw : 0 < w) (hR : β * R = 1) (ha0 : 0 ≤ a0) (ℓ' a' : ℕ → ℝ) (h0 : a' 0 = a0)
    (ha' : ∀ t, 0 ≤ a' t) (hℓ' : ∀ t, 0 ≤ ℓ' t ∧ ℓ' t < 1)
    (hc' : ∀ t, 0 < HouseholdPlan.cons (fun _ => R) (fun _ => w) ℓ' a' t) (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      period φ (fun _ => R) (fun _ => w) (fun _ => hoursAt R w φ a0) (fun _ => a0) t) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t *
      period φ (fun _ => R) (fun _ => w) ℓ' a' t) atTop (𝓝 U')) :
    U' ≤ U := by
  have hR1 : 1 ≤ R := by
    have : R = 1 / β := by field_simp; linarith
    rw [this, le_div_iff₀ hβ]; linarith
  have hm : 0 ≤ (R - 1) * a0 := mul_nonneg (by linarith) ha0
  have hmem := lopt_mem hw hm hφ
  have hin := lopt_intra hw hm hφ
  have hcons : ∀ t, HouseholdPlan.cons (fun _ => R) (fun _ => w) (fun _ => hoursAt R w φ a0) (fun _ => a0) t =
      (R - 1) * a0 + w * hoursAt R w φ a0 := by
    intro t; simp only [HouseholdPlan.cons, RamseyDecentral.hcons, hoursAt]; ring
  have hcpos : 0 < (R - 1) * a0 + w * hoursAt R w φ a0 := by
    have h1 := hin.1
    have : 0 < w * (1 - lopt w ((R - 1) * a0) φ) := mul_pos hw (by linarith [hmem.2])
    have : 0 < φ * ((R - 1) * a0 + w * lopt w ((R - 1) * a0) φ) := by linarith
    exact (pos_of_mul_pos_right this hφ.le)
  apply HouseholdPlan.optimal β φ (fun _ => R) (fun _ => w) (fun _ => hoursAt R w φ a0)
    (fun _ => a0) ℓ' a' hβ hφ.le h0 ha' (fun _ => ha0) (fun _ => hmem) hℓ'
    (fun t => by rw [hcons]; exact hcpos) hc'
    (fun t => by rw [hcons]; exact hin) _ _ _ U U' hU hU'
  · intro t; rw [hcons, hcons, hR, one_mul]
  · intro t _; rw [hcons, hcons, hR, one_mul]
  · simp only [hcons]
    have : Tendsto (fun T : ℕ => β ^ T * (a0 / ((R - 1) * a0 + w * hoursAt R w φ a0))) atTop
        (𝓝 (0 * (a0 / ((R - 1) * a0 + w * hoursAt R w φ a0)))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const _
    rw [zero_mul] at this
    refine this.congr fun T => ?_
    ring

theorem aggregate_consumption {μ m φ κ : I → ℝ} {A α s δ lam K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (hL : L > 0) :
    (r - δ) * K + w * L = (1 - s) * output A α K L := by
  have he := euler A α K L S.K_pos hL
  have hacc := S.accum
  rw [S.wage_eq, S.rent_eq]
  linarith [he]

/-- **Non-vacuity witness.** One household type. Mass `1`, income `0`, leisure weight `1`.
Saving fraction `1`. Productivity `A = 1`, capital share `α = 1 / 2`.
Saving share `s = 1 / 6`, depreciation `δ = 1 / 2`, pro rata fraction `λ = 0`.
Discount factor `β = 1 / 2`. A stationary state exists by Stage 1015.
Its rent is `r = 3 / 2`. The Euler equation holds. The share equals `sstar`. -/
theorem saving_pinned_witness :
    ∃ K L w r γ : ℝ, ∃ ℓ x : Fin 1 → ℝ,
      IsStationary (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1)
        1 (1 / 2) (1 / 6) (1 / 2) 0 K L w r γ ℓ x ∧
      0 < (1 / 6 : ℝ) ∧ r = 3 / 2 ∧
      ((1 / 2 : ℝ) * (1 - 1 / 2 + r) = 1 ↔
        (1 / 6 : ℝ) = LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2)) ∧
      (1 / 2 : ℝ) * (1 - 1 / 2 + r) = 1 := by
  have hHyp : LabourCorners.Hyp (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 0) (fun _ => 1)
      1 (1 / 2) 0 :=
    ⟨fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num,
      by norm_num, by norm_num, by norm_num, rfl, by norm_num⟩
  obtain ⟨⟨K, L, w, r, γ, ℓ, x, S⟩, -⟩ :=
    IntegratedStationary.exists_unique (s := (1 / 6 : ℝ)) (δ := (1 / 2 : ℝ))
      (lam := (0 : ℝ)) (κ := fun _ : Fin 1 => (1 : ℝ)) hHyp
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => by norm_num)
  have hs : 0 < (1 / 6 : ℝ) := by norm_num
  have hr : r = 3 / 2 := by
    have h := stationary_rent S hs
    norm_num at h
    exact h
  have hiff := saving_pinned S hs (β := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num)
  have heuler : (1 / 2 : ℝ) * (1 - 1 / 2 + r) = 1 := by
    apply hiff.mpr
    unfold LabourConverge.sstar
    norm_num
  exact ⟨K, L, w, r, γ, ℓ, x, S, hs, hr, hiff, heuler⟩

/-- NEGATIVE. Drop the stationary state in `saving_pinned`.
Take `α = δ = β = 1 / 2`, `s = 1 / 2` and `r = 3 / 2`.
The Euler equation holds. The share is not `s* = 1 / 6`.
No stationary state has these values. Stationary rent would be `1 / 2`. -/
theorem euler_without_stationary_NEGATIVE {μ m φ κ : I → ℝ} {A lam K L w γ : ℝ}
    {ℓ x : I → ℝ} :
    ¬ IsStationary μ m φ κ A (1 / 2) (1 / 2) (1 / 2) lam K L w (3 / 2) γ ℓ x ∧
      (1 / 2 : ℝ) * (1 - 1 / 2 + 3 / 2) = 1 ∧
      ¬ ((1 / 2 : ℝ) * (1 - 1 / 2 + 3 / 2) = 1 ↔
        (1 / 2 : ℝ) = LabourConverge.sstar (1 / 2) (1 / 2) (1 / 2)) := by
  have hsstar : LabourConverge.sstar (1 / 2 : ℝ) (1 / 2) (1 / 2) = 1 / 6 := by
    unfold LabourConverge.sstar
    norm_num
  refine ⟨fun S => ?_, by norm_num, by rw [hsstar]; norm_num⟩
  have hr := stationary_rent S (by norm_num : (0 : ℝ) < 1 / 2)
  norm_num at hr

end HouseholdSaving

#print axioms HouseholdSaving.euler_without_stationary_NEGATIVE
#print axioms HouseholdSaving.rent_capital
#print axioms HouseholdSaving.stationary_rent
#print axioms HouseholdSaving.saving_pinned
#print axioms HouseholdSaving.constant_plan_optimal
#print axioms HouseholdSaving.aggregate_consumption
#print axioms HouseholdSaving.saving_pinned_witness
