/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed

**Batch F hollow audit.** PARTIAL. Owner optimality is substantive along the generated return path. Non-labour incomes and the return path construction remain supplied or conditional. Joint feeding into issuance, investment, ownership and clearing is OPEN.

-/
import HouseholdSaving
import OwnerTransition

/-!
# Saving chosen by owners along the transition (Stage 1117)

Stage 1106 pinned the saving share at `s*` by household choice, but only at the stationary state.
Stage 1021's transition uses a constant saving share. This stage lets the owners choose along
the whole transition.

Setting: Stage 1015's technology. Output `Y = A K^α L^{1-α}`, with labour `L = Leq(K)` set by
the households' hours (Stage 1007, `Leq_spec`), rent `r(K) = α Y / K`, depreciation `δ ≤ 1`. Owners
hold the capital, earn the gross return `1 - δ + r_t`, and have log utility with patience `β`.

**Results.**
* `Ko`, `Ko_pos`: the owner path `K_{t+1} = β (1 - δ + r_t) K_t` stays positive from every
  `K_0 > 0`.
* `owner_wealth`, `owner_cons`: along it the owners' wealth and consumption are exactly the
  Stage 1116 rule for the return path the economy itself produces.
* `owner_plan_optimal_at_generated_returns`: so no plan of the owners beats it, for that return path. The path is a
  perfect-foresight choice of the owners at every date, not only at the stationary state.
* `saving_share`: the saving share it implies is `s_t = α β - (1 - β)(1 - δ) K_t / Y_t`.
* `full_depreciation`: with `δ = 1` it is `α β` at every date (Stage 1108's value).
* `share_eq_sstar_iff`: with `δ < 1`, `s_t = s*` exactly when `K_t / Y_t = s* / δ`, the
  stationary capital-output ratio. This is Stage 1106's `s*`.
* `rule_iff`, `constant_share_negative`: a constant saving share agrees with the owners' rule
  at two dates only if the capital-output ratio is the same at both. So off the stationary state,
  Stage 1021's constant share is not the owners' choice when `δ < 1`.

**What this closes.** Stage 1106's open item, saving along the transition, for owners who live
on returns: their saving is derived at every date and has a closed form.

**Built on.** Stage 1116 (`Plan`, `polW`, `polC`, `policy_optimal`), Stage 1106
(`rent_capital`), Stage 1009 (`sstar`), Stage 1005 (`output`, `rent`, `prices_pos`), Stage 1007
(`Leq`, `Leq_spec`).

Status: **PARTIAL.**

**Not claimed here.** Workers' saving: here workers consume their pay. The share and issuance
mechanics of Stage 1014 along this path (investment can be negative when capital starts high).
Convergence of the owner path to the stationary state for `δ < 1`. Linking the incomes `m_i` to
the owners' dividends along the path.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace OwnerSavingPath

open FactorPrices LabourCorners OwnerTransition

variable {I : Type*} [Fintype I]
variable {μ m φ : I → ℝ} {A α : ℝ} {i0 : I}

/-- Output at capital `K`, with labour set by the households. -/
def Yk (μ m φ : I → ℝ) (A α K : ℝ) : ℝ := output A α K (Leq μ m φ A α K)

/-- Rent at capital `K`. -/
def rk (μ m φ : I → ℝ) (A α K : ℝ) : ℝ := rent A α K (Leq μ m φ A α K)

/-- The owner path. -/
def Ko (μ m φ : I → ℝ) (A α β δ K0 : ℝ) : ℕ → ℝ
  | 0 => K0
  | t + 1 => β * (1 - δ + rk μ m φ A α (Ko μ m φ A α β δ K0 t)) * Ko μ m φ A α β δ K0 t

/-- The gross return along the owner path. -/
def Rk (μ m φ : I → ℝ) (A α β δ K0 : ℝ) (t : ℕ) : ℝ :=
  1 - δ + rk μ m φ A α (Ko μ m φ A α β δ K0 t)

theorem rk_pos (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) : 0 < rk μ m φ A α K :=
  (prices_pos A α K _ H.hα H.hα1 H.hA hK (Leq_spec H hK).1).2

theorem Yk_pos (H : Hyp μ m φ A α i0) {K : ℝ} (hK : 0 < K) : 0 < Yk μ m φ A α K :=
  LabourTransition.output_pos H.hA hK (Leq_spec H hK).1

theorem rk_mul (μ m φ : I → ℝ) (A α : ℝ) {K : ℝ} (hK : 0 < K) :
    rk μ m φ A α K * K = α * Yk μ m φ A α K :=
  HouseholdSaving.rent_capital A α K _ hK

theorem Ko_pos (H : Hyp μ m φ A α i0) {β δ K0 : ℝ} (hβ : 0 < β) (hδ1 : δ ≤ 1) (h0 : 0 < K0) :
    ∀ t, 0 < Ko μ m φ A α β δ K0 t
  | 0 => h0
  | t + 1 => by
    have hK := Ko_pos H hβ hδ1 h0 t
    exact mul_pos (mul_pos hβ (by linarith [rk_pos H hK])) hK

theorem Rk_pos (H : Hyp μ m φ A α i0) {β δ K0 : ℝ} (hβ : 0 < β) (hδ1 : δ ≤ 1) (h0 : 0 < K0)
    (t : ℕ) : 0 < Rk μ m φ A α β δ K0 t := by
  unfold Rk; linarith [rk_pos H (Ko_pos H hβ hδ1 h0 t)]

/-- **The owners' wealth is the Stage 1116 rule for the economy's return path.** -/
theorem owner_wealth (μ m φ : I → ℝ) (A α β δ K0 : ℝ) :
    ∀ t, Rk μ m φ A α β δ K0 t * Ko μ m φ A α β δ K0 t =
      polW β (Rk μ m φ A α β δ K0 0 * K0) (Rk μ m φ A α β δ K0) t
  | 0 => by simp [polW, D, Ko]
  | t + 1 => by
    have ih := owner_wealth μ m φ A α β δ K0 t
    unfold polW at ih ⊢
    rw [D_succ, pow_succ]
    calc Rk μ m φ A α β δ K0 (t + 1) * Ko μ m φ A α β δ K0 (t + 1)
        = Rk μ m φ A α β δ K0 (t + 1) * β *
            (Rk μ m φ A α β δ K0 t * Ko μ m φ A α β δ K0 t) := by
          simp only [Ko, Rk]; ring
      _ = _ := by rw [ih]; ring

/-- Owners consume their wealth less the capital they carry forward. -/
theorem owner_cons (μ m φ : I → ℝ) (A α β δ K0 : ℝ) (t : ℕ) :
    Rk μ m φ A α β δ K0 t * Ko μ m φ A α β δ K0 t - Ko μ m φ A α β δ K0 (t + 1) =
      polC β (Rk μ m φ A α β δ K0 0 * K0) (Rk μ m φ A α β δ K0) t := by
  have h := owner_wealth μ m φ A α β δ K0 t
  unfold polC
  rw [← h]
  simp only [Ko, Rk]
  ring

/-- **Owners' saving is optimal along the transition.** Facing the return path the economy
produces, no plan of the owners beats the owner path. -/
theorem owner_plan_optimal_at_generated_returns (H : Hyp μ m φ A α i0) {β δ K0 : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hδ1 : δ ≤ 1) (h0 : 0 < K0) {W c : ℕ → ℝ}
    (P : Plan (Rk μ m φ A α β δ K0) (Rk μ m φ A α β δ K0 0 * K0) W c) {U U' : ℝ}
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log
      (Rk μ m φ A α β δ K0 t * Ko μ m φ A α β δ K0 t - Ko μ m φ A α β δ K0 (t + 1)))
      atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * Real.log (c t)) atTop (𝓝 U')) :
    U' ≤ U := by
  simp_rw [owner_cons] at hU
  exact policy_optimal (Rk_pos H hβ hδ1 h0) hβ hβ1
    (mul_pos (Rk_pos H hβ hδ1 h0 0) h0) P hU hU'

/-- **The rule, as a saving share.** For any capital `K > 0` with output `Y > 0` and rent `r`
with `r K = α Y`: `s Y + (1 - δ) K = β (1 - δ + r) K` exactly when
`s = α β - (1 - β)(1 - δ) K / Y`. -/
theorem rule_iff {K Y r s β δ : ℝ} (hY : 0 < Y) (hrK : r * K = α * Y) :
    s * Y + (1 - δ) * K = β * (1 - δ + r) * K ↔ s = α * β - (1 - β) * (1 - δ) * K / Y := by
  constructor
  · intro h
    have e : s * Y = α * β * Y - (1 - β) * (1 - δ) * K := by linear_combination h + β * hrK
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    linear_combination (-β) * hrK

/-- **The saving share along the owner path.** -/
theorem saving_share (H : Hyp μ m φ A α i0) {β δ K0 : ℝ} (hβ : 0 < β) (hδ1 : δ ≤ 1)
    (h0 : 0 < K0) (t : ℕ) :
    let K := Ko μ m φ A α β δ K0 t
    let Y := Yk μ m φ A α K
    Ko μ m φ A α β δ K0 (t + 1) =
      (α * β - (1 - β) * (1 - δ) * K / Y) * Y + (1 - δ) * K := by
  intro K Y
  have hK := Ko_pos H hβ hδ1 h0 t
  have h := (rule_iff (s := α * β - (1 - β) * (1 - δ) * K / Y) (β := β) (δ := δ)
    (Yk_pos H hK) (rk_mul μ m φ A α hK)).2 rfl
  rw [h]
  rfl

/-- **Full depreciation.** With `δ = 1` the owners save `α β` of output at every date. -/
theorem full_depreciation (H : Hyp μ m φ A α i0) {β K0 : ℝ} (hβ : 0 < β) (h0 : 0 < K0)
    (t : ℕ) :
    Ko μ m φ A α β 1 K0 (t + 1) = α * β * Yk μ m φ A α (Ko μ m φ A α β 1 K0 t) := by
  have h := saving_share H hβ le_rfl h0 t
  simp only [sub_self, mul_zero, zero_mul, zero_div, sub_zero, add_zero] at h
  exact h

/-- **The share equals `s*` exactly at the stationary capital-output ratio.** -/
theorem share_eq_sstar_iff {β δ k : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    α * β - (1 - β) * (1 - δ) * k = LabourConverge.sstar α β δ ↔
      k = LabourConverge.sstar α β δ / δ := by
  unfold LabourConverge.sstar
  have hd : 0 < 1 - β * (1 - δ) := by nlinarith
  have hc : 0 < (1 - β) * (1 - δ) := mul_pos (by linarith) (by linarith)
  constructor
  · intro h
    field_simp
    have : (1 - β) * (1 - δ) * (k * (1 - β * (1 - δ))) = (1 - β) * (1 - δ) * (α * β) := by
      field_simp at h
      nlinarith
    exact mul_left_cancel₀ hc.ne' this
  · intro h
    rw [h]
    field_simp
    ring

/-- **A constant share is not the owners' choice off the stationary state.** If a constant
saving share agrees with the owners' rule at two capital stocks, the capital-output ratios at
the two are equal (`δ < 1`, `β < 1`). -/
theorem constant_share_negative {s β δ K₁ Y₁ r₁ K₂ Y₂ r₂ : ℝ} (hβ1 : β < 1) (hδ1 : δ < 1)
    (hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (h₁ : r₁ * K₁ = α * Y₁) (h₂ : r₂ * K₂ = α * Y₂)
    (e₁ : s * Y₁ + (1 - δ) * K₁ = β * (1 - δ + r₁) * K₁)
    (e₂ : s * Y₂ + (1 - δ) * K₂ = β * (1 - δ + r₂) * K₂) : K₁ / Y₁ = K₂ / Y₂ := by
  have a := (rule_iff hY₁ h₁).1 e₁
  have b := (rule_iff hY₂ h₂).1 e₂
  have hc : 0 < (1 - β) * (1 - δ) := mul_pos (by linarith) (by linarith)
  have : (1 - β) * (1 - δ) * (K₁ / Y₁) = (1 - β) * (1 - δ) * (K₂ / Y₂) := by
    rw [mul_div_assoc', mul_div_assoc']; linarith
  exact mul_left_cancel₀ hc.ne' this

end OwnerSavingPath

#print axioms OwnerSavingPath.owner_plan_optimal_at_generated_returns
#print axioms OwnerSavingPath.saving_share
#print axioms OwnerSavingPath.full_depreciation
#print axioms OwnerSavingPath.share_eq_sstar_iff
#print axioms OwnerSavingPath.constant_share_negative
