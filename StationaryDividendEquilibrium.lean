/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DividendHours
import HouseholdSaving
import ManySaverInvariant

/-!
# The endogenous stationary household-production equilibrium (milestone A1)

Stage 1107 assembled, at partial depreciation `0 < δ < 1`, a stationary equilibrium
(Stage 1015, `IsStationary`) in which every type's non-labour income is its own dividend
`(r - δ) x_i K / μ_i`, hours are chosen given that income, and the saving share is the
patient share `s* = sstar α β δ` of Stage 1106. This stage packages that construction as
one integrated theorem and adds the three conclusions Stage 1107 did not state.

**Results.**
* `hoursAt_eq`: Stage 1106's constant-plan hours at holdings `x_i K / μ_i` are exactly
  Stage 1107's chosen hours on dividend income. The bridge between the two stages is one
  rewrite: `(R - 1) * a0 = (r - δ) x_i K / μ_i` for `R = 1 - δ + r`.
* `ratio_eq_ks`: at any stationary state with saving share `s > 0`, capital per unit of
  labour is the replacement intensity `ks A α s δ` of Stage 1008. No wage-only type and no
  labour-supply hypothesis are needed: exact replacement alone pins the ratio.
* `equilibrium_exists_unique`: under Stage 1107's hypotheses there is exactly one tuple
  `(K, L, w, r, γ, ℓ, x, m)` that is stationary at `s*`, pays dividends as non-labour
  income, has hours chosen on that income, and satisfies the Euler condition
  `β (1 - δ + r) = 1`. Existence is Stage 1107; uniqueness is new. The ratio is pinned by
  `ratio_eq_ks`, prices by `prices_per_worker`, the issuance rate by `gamma_star`, shares
  by the unique many-saver fixed point, and labour by the unique fixed point of
  `labour_fixed` once dividends are written as `θ_i L`.
* `household_optimal`: in that equilibrium each type's constant plan — keep holdings
  `x_i K / μ_i`, work `ℓ_i` hours — is optimal among all no-borrowing plans with the same
  starting holdings, in the exact form of Stage 1106 `constant_plan_optimal`.
* `resources`: weighted consumption plus replacement exhausts output,
  `∑ i, μ_i (m_i + w ℓ_i) + δ K = Y`. Households' dividend and wage income, spent in
  full, plus exact replacement is the whole of production; nothing is left over and
  nothing is double counted.
* `saving_share_unique`: no saving share other than `s*` is consistent with household
  choice at a stationary state. If a stationary state at share `s > 0` satisfies the
  Euler condition then `s = s*` (Stage 1106 `saving_pinned`, restated for the equilibrium).

* `equilibrium_exists_unique_witness`: a concrete two-type instance. Every hypothesis
  holds at `A = 2`, `α = 1 / 2`, `δ = 1 / 4`, `lam = 1 / 2`, `β = 1 / 2`.
* `equilibrium_exists_unique_NEGATIVE_hβ1`: the same primitives with `β = 2`. Every
  other hypothesis holds. No stationary tuple meets the Euler condition there.

**Supplied:** `A, α, δ, β`; type masses `μ`, leisure weights `φ`, issuance weights `κ`
and pro-rata fraction `lam`. **Derived:** the saving share `s*`, the capital-labour
ratio, `K, L, w, r, γ`, shares `x`, dividends `m`, hours `ℓ`, aggregate consumption, and
optimality of every household's constant plan.

**Built on.** Stage 1107 (`dividend_equilibrium`, `labour_fixed`, `supply`), Stage 1106
(`saving_pinned`, `constant_plan_optimal`, `aggregate_consumption`, `stationary_rent`,
`hoursAt`), Stage 1015 (`IsStationary`, `gamma_star`, `gamma_eq`, `invest_stationary`),
Stage 1008 (`ks`, `psi_ks`, `psi_pos_of_lt`, `psi_neg_of_gt`), Stage 1005
(`prices_per_worker`, `prices_pos`), Stage 985 (`exists_unique_fixed`, assembling Stages 968-969).

**Status: PROVED (stationary state).** The objective is closed for the stationary
economy: endogenous saving, dividend income, chosen labour and stationary production in
one consistent equilibrium, unique as a tuple.

**Not claimed.** Anything along a transition: saving and hours off the stationary state
are not derived here. The origin of the ownership split is not derived — it is the
issuance fixed point of the supplied `κ, lam`, unique given them, not chosen by saving
alone. A single patience `β` is assumed throughout. The full-depreciation case `δ = 1`
has no instance of this structure (`γ = δ / (1 - δ)` diverges); that boundary is the
separate fixed-labour equilibrium of Stage 1131. No compute sector is present.
-/

namespace StationaryDividendEquilibrium

open Finset Filter Topology FactorPrices IntegratedStationary LabourAllTypes LabourTransition

variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- Bridge: Stage 1106's constant-plan hours at holdings `x i * K / μ i` are Stage 1107's
chosen hours on dividend income `(r - δ) * (x i * K) / μ i`. -/
theorem hoursAt_eq {w r δ K : ℝ} {x μ φ : I → ℝ} (i : I) :
    HouseholdSaving.hoursAt (1 - δ + r) w (φ i) (x i * K / μ i)
      = lopt w ((r - δ) * (x i * K) / μ i) (φ i) := by
  unfold HouseholdSaving.hoursAt
  have he : (1 - δ + r - 1) * (x i * K / μ i) = (r - δ) * (x i * K) / μ i := by ring
  rw [he]

/-- Exact replacement alone pins capital per unit of labour: at any stationary state
with saving share `s > 0`, `K / L = ks A α s δ`. -/
theorem ratio_eq_ks {μ m φ κ : I → ℝ} {A α s δ lam K L w r γ : ℝ} {ℓ x : I → ℝ}
    (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s) (hδ : 0 < δ)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) :
    K / L = ks A α s δ := by
  have hpsi : psi A α s δ (K / L) = 0 := by
    have hacc := (invest_stationary S).2
    unfold output at hacc
    have e1 : (K / L) ^ (α - 1) = K ^ α * L ^ (1 - α) / K := by
      rw [Real.div_rpow S.K_pos.le S.L_pos.le, Real.rpow_sub_one S.K_pos.ne']
      have hLr : L ^ (α - 1) = (L ^ (1 - α))⁻¹ := by
        rw [← Real.rpow_neg S.L_pos.le]
        congr 1
        ring
      rw [hLr, div_inv_eq_mul]
      ring
    unfold psi
    rw [e1]
    have h2 : s * A * (K ^ α * L ^ (1 - α) / K) = δ := by
      have hKne := S.K_pos.ne'
      field_simp
      linear_combination hacc
    linarith
  rcases lt_trichotomy (K / L) (ks A α s δ) with h | h | h
  · have := psi_pos_of_lt hα1 hA hs hδ (div_pos S.K_pos S.L_pos) h
    linarith
  · exact h
  · have := psi_neg_of_gt hα1 hA hs hδ h
    linarith

/-- **The integrated stationary equilibrium exists and is unique.** Exactly one tuple is
stationary at the patient saving share `s*`, pays each type its dividend as non-labour
income, has hours chosen on that income, and satisfies the Euler condition. -/
theorem equilibrium_exists_unique [Nonempty I] {μ φ κ : I → ℝ} {A α δ lam β : ℝ}
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i) (hκ : ∀ i, 0 < κ i) (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : 0 < β)
    (hβ1 : β < 1) :
    ∃ K L w r γ : ℝ, ∃ ℓ x m : I → ℝ,
      (IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x ∧
        (∀ i, m i = (r - δ) * (x i * K) / μ i) ∧ (∀ i, ℓ i = lopt w (m i) (φ i)) ∧
        β * (1 - δ + r) = 1) ∧
      ∀ K' L' w' r' γ' : ℝ, ∀ ℓ' x' m' : I → ℝ,
        IsStationary μ m' φ κ A α (LabourConverge.sstar α β δ) δ lam K' L' w' r' γ' ℓ' x' →
        (∀ i, m' i = (r' - δ) * (x' i * K') / μ i) →
        (∀ i, ℓ' i = lopt w' (m' i) (φ i)) →
        β * (1 - δ + r') = 1 →
        K' = K ∧ L' = L ∧ w' = w ∧ r' = r ∧ γ' = γ ∧ ℓ' = ℓ ∧ x' = x ∧ m' = m := by
  obtain ⟨K, L, w, r, γ, ℓ, x, m, S, hm, hℓ, hEuler⟩ :=
    DividendHours.dividend_equilibrium hμ hφ hκ hα hα1 hA hδ hδ1 hl0 hl1 hβ hβ1
  refine ⟨K, L, w, r, γ, ℓ, x, m, ⟨S, hm, hℓ, hEuler⟩, ?_⟩
  intro K' L' w' r' γ' ℓ' x' m' S' hm' hℓ' _hEuler'
  have hs : 0 < LabourConverge.sstar α β δ := LabourConverge.sstar_pos hα hβ hβ1 hδ
  -- The rent is pinned by the saving share alone (Stage 1106).
  have hr : r' = r := by
    rw [HouseholdSaving.stationary_rent S' hs, HouseholdSaving.stationary_rent S hs]
  -- The issuance rate is pinned by depreciation alone (Stage 1015).
  have hγ : γ' = γ := by rw [gamma_eq hδ1 S', gamma_eq hδ1 S]
  -- Shares are the unique many-saver fixed point at `γ*`.
  obtain ⟨x0, -, hu⟩ := ManySaverInvariant.exists_unique_fixed (δ / (1 - δ)) lam κ
    (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ
  have hx0 : x = x0 := hu x ⟨S.simplex, by rw [← gamma_eq hδ1 S]; exact S.shares⟩
  have hx0' : x' = x0 := hu x' ⟨S'.simplex, by rw [← gamma_eq hδ1 S']; exact S'.shares⟩
  have hx : x' = x := hx0'.trans hx0.symm
  -- Capital per unit of labour is pinned by exact replacement.
  have hratio : K / L = ks A α (LabourConverge.sstar α β δ) δ :=
    ratio_eq_ks hα1 hA hs hδ S
  have hratio' : K' / L' = ks A α (LabourConverge.sstar α β δ) δ :=
    ratio_eq_ks hα1 hA hs hδ S'
  have hKL : K' / L' = K / L := hratio'.trans hratio.symm
  -- Hence the wage, a per-worker price, is pinned.
  have hwage : w = WageGrant.wage α A (K / L) := by
    rw [S.wage_eq]
    exact (EnterpriseInvest.prices_per_worker A α K L S.K_pos S.L_pos).2
  have hwage' : w' = WageGrant.wage α A (K' / L') := by
    rw [S'.wage_eq]
    exact (EnterpriseInvest.prices_per_worker A α K' L' S'.K_pos S'.L_pos).2
  have hw : w' = w := by rw [hwage', hwage, hKL]
  have hwpos : 0 < w := by
    rw [S.wage_eq]
    exact (prices_pos A α K L hα hα1 hA S.K_pos S.L_pos).1
  -- Dividends are `θ i * L` with the same `θ` for both tuples, so labour is the
  -- unique fixed point of Stage 1107 for both.
  have hrd : 0 ≤ r - δ := by
    have hX : 1 - δ + r = 1 / β := by field_simp; linarith
    have h1 : 1 ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith
    linarith
  set θ : I → ℝ := fun i => (r - δ) * x i * (K / L) / μ i
  have hθ : ∀ i, 0 ≤ θ i := fun i =>
    div_nonneg (mul_nonneg (mul_nonneg hrd (S.simplex.1 i))
      (div_pos S.K_pos S.L_pos).le) (hμ i).le
  have supply_eq : ∀ (K₁ L₁ w₁ r₁ γ₁ : ℝ) (ℓ₁ x₁ m₁ : I → ℝ),
      IsStationary μ m₁ φ κ A α (LabourConverge.sstar α β δ) δ lam K₁ L₁ w₁ r₁ γ₁ ℓ₁ x₁ →
      (∀ i, m₁ i = (r₁ - δ) * (x₁ i * K₁) / μ i) →
      (∀ i, ℓ₁ i = lopt w₁ (m₁ i) (φ i)) →
      w₁ = w → r₁ = r → x₁ = x → K₁ / L₁ = K / L →
      DividendHours.supply w μ φ θ L₁ = L₁ := by
    intro K₁ L₁ w₁ r₁ γ₁ ℓ₁ x₁ m₁ S₁ hm₁ hℓ₁ hw₁ hr₁ hx₁ hKL₁
    unfold DividendHours.supply
    conv_rhs => rw [S₁.clear]
    apply Finset.sum_congr rfl
    intro i _
    have hθL : θ i * L₁ = m₁ i := by
      show (r - δ) * x i * (K / L) / μ i * L₁ = m₁ i
      rw [hm₁ i, hr₁, hx₁, ← hKL₁]
      have hμi := (hμ i).ne'
      have hL₁ := S₁.L_pos.ne'
      field_simp
    rw [hθL, ← hw₁, ← hℓ₁ i]
  obtain ⟨L0, -, huL⟩ := DividendHours.labour_fixed hwpos hμ hφ hθ
  have hL0 : L = L0 := huL L ⟨S.L_pos,
    supply_eq K L w r γ ℓ x m S hm hℓ rfl rfl rfl rfl⟩
  have hL0' : L' = L0 := huL L' ⟨S'.L_pos,
    supply_eq K' L' w' r' γ' ℓ' x' m' S' hm' hℓ' hw hr hx hKL⟩
  have hL : L' = L := hL0'.trans hL0.symm
  -- Capital, dividends and hours follow.
  have hK : K' = K := by
    have e1 : K' = (K' / L') * L' := (div_mul_cancel₀ K' S'.L_pos.ne').symm
    have e2 : K = (K / L) * L := (div_mul_cancel₀ K S.L_pos.ne').symm
    rw [e1, e2, hKL, hL]
  have hmeq : m' = m := by
    funext i
    rw [hm' i, hm i, hr, hx, hK]
  have hℓeq : ℓ' = ℓ := by
    funext i
    rw [hℓ' i, hℓ i, hw, hmeq]
  exact ⟨hK, hL, hw, hr, hγ, hℓeq, hx, hmeq⟩

/-- **Household optimality in the equilibrium.** Each type's constant plan — keep
holdings `x i * K / μ i`, work `ℓ i` hours — is optimal among all no-borrowing plans
with the same starting holdings, at prices `(1 - δ + r, w)`. -/
theorem household_optimal {μ φ κ : I → ℝ} {A α δ lam β : ℝ} {K L w r γ : ℝ} {ℓ x m : I → ℝ}
    (S : IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x)
    (hm : ∀ i, m i = (r - δ) * (x i * K) / μ i) (hℓ : ∀ i, ℓ i = lopt w (m i) (φ i))
    (hEuler : β * (1 - δ + r) = 1)
    (hμ : ∀ i, 0 < μ i) (hφ : ∀ i, 0 < φ i) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (i : I)
    (ℓ' a' : ℕ → ℝ) (h0 : a' 0 = x i * K / μ i)
    (ha' : ∀ t, 0 ≤ a' t) (hℓ' : ∀ t, 0 ≤ ℓ' t ∧ ℓ' t < 1)
    (hc' : ∀ t, 0 < HouseholdPlan.cons (fun _ => 1 - δ + r) (fun _ => w) ℓ' a' t)
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ Finset.range n, β ^ t *
      HouseholdPlan.period (φ i) (fun _ => 1 - δ + r) (fun _ => w) (fun _ => ℓ i)
        (fun _ => x i * K / μ i) t) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ Finset.range n, β ^ t *
      HouseholdPlan.period (φ i) (fun _ => 1 - δ + r) (fun _ => w) ℓ' a' t) atTop (𝓝 U')) :
    U' ≤ U := by
  have hwpos : 0 < w := by
    rw [S.wage_eq]
    exact (prices_pos A α K L hα hα1 hA S.K_pos S.L_pos).1
  have ha0 : 0 ≤ x i * K / μ i :=
    div_nonneg (mul_nonneg (S.simplex.1 i) S.K_pos.le) (hμ i).le
  have hhours : ℓ i = HouseholdSaving.hoursAt (1 - δ + r) w (φ i) (x i * K / μ i) := by
    rw [hℓ i, hm i, ← hoursAt_eq i]
  rw [hhours] at hU
  exact HouseholdSaving.constant_plan_optimal hβ hβ1 (hφ i) hwpos hEuler ha0 ℓ' a' h0
    ha' hℓ' hc' U U' hU hU'

/-- **Resources.** Weighted consumption — dividend plus wage income, spent in full —
plus exact replacement exhausts output. -/
theorem resources {μ φ κ : I → ℝ} {A α δ lam β : ℝ} {K L w r γ : ℝ} {ℓ x m : I → ℝ}
    (S : IsStationary μ m φ κ A α (LabourConverge.sstar α β δ) δ lam K L w r γ ℓ x)
    (hm : ∀ i, m i = (r - δ) * (x i * K) / μ i) (hμ : ∀ i, 0 < μ i) :
    (∑ i, μ i * (m i + w * ℓ i)) + δ * K = output A α K L := by
  have h1 : ∑ i, μ i * m i = (r - δ) * K := by
    calc ∑ i, μ i * m i = ∑ i, (r - δ) * K * x i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hm i]
          have hμi := (hμ i).ne'
          field_simp
      _ = (r - δ) * K * ∑ i, x i := by rw [Finset.mul_sum]
      _ = (r - δ) * K := by rw [S.simplex.2, mul_one]
  have h2 : ∑ i, μ i * (w * ℓ i) = w * L := by
    calc ∑ i, μ i * (w * ℓ i) = ∑ i, w * (μ i * ℓ i) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = w * ∑ i, μ i * ℓ i := by rw [Finset.mul_sum]
      _ = w * L := by rw [← S.clear]
  have hsplit : ∑ i, μ i * (m i + w * ℓ i)
      = (∑ i, μ i * m i) + ∑ i, μ i * (w * ℓ i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hagg := HouseholdSaving.aggregate_consumption S S.L_pos
  have hinv := (invest_stationary S).2
  rw [hsplit, h1, h2]
  linarith

/-- **The saving share is derived.** No share other than `s*` is consistent with
household choice at a stationary state: the Euler condition forces `s = s*`. -/
theorem saving_share_unique {μ m φ κ : I → ℝ} {A α s δ lam K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (hs : 0 < s) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hEuler : β * (1 - δ + r) = 1) :
    s = LabourConverge.sstar α β δ :=
  (HouseholdSaving.saving_pinned S hs hβ hβ1 hδ).1 hEuler

/-- **Witness for `equilibrium_exists_unique`.** Two types with masses
`![1, 1]`, leisure weights `![1, 2]` and issuance weights `![1, 2]`. Also
`A = 2`, `α = 1 / 2`, `δ = 1 / 4`, `lam = 1 / 2` and `β = 1 / 2`. Every
hypothesis holds. The full existence and uniqueness conclusion holds. The
proof applies `equilibrium_exists_unique` by name. -/
theorem equilibrium_exists_unique_witness :
    ∃ K L w r γ : ℝ, ∃ ℓ x m : Fin 2 → ℝ,
      0 < K ∧ 0 < L ∧
      (IsStationary ![1, 1] m ![1, 2] ![1, 2] 2 (1 / 2)
          (LabourConverge.sstar (1 / 2) (1 / 2) (1 / 4)) (1 / 4) (1 / 2)
          K L w r γ ℓ x ∧
        (∀ i, m i = (r - 1 / 4) * (x i * K) / ![1, 1] i) ∧
        (∀ i, ℓ i = lopt w (m i) (![1, 2] i)) ∧
        (1 / 2 : ℝ) * (1 - 1 / 4 + r) = 1) ∧
      ∀ K' L' w' r' γ' : ℝ, ∀ ℓ' x' m' : Fin 2 → ℝ,
        IsStationary ![1, 1] m' ![1, 2] ![1, 2] 2 (1 / 2)
            (LabourConverge.sstar (1 / 2) (1 / 2) (1 / 4)) (1 / 4) (1 / 2)
            K' L' w' r' γ' ℓ' x' →
        (∀ i, m' i = (r' - 1 / 4) * (x' i * K') / ![1, 1] i) →
        (∀ i, ℓ' i = lopt w' (m' i) (![1, 2] i)) →
        (1 / 2 : ℝ) * (1 - 1 / 4 + r') = 1 →
        K' = K ∧ L' = L ∧ w' = w ∧ r' = r ∧ γ' = γ ∧ ℓ' = ℓ ∧ x' = x ∧ m' = m := by
  obtain ⟨K, L, w, r, γ, ℓ, x, m, ⟨S, hm, hℓ, hEuler⟩, hu⟩ :=
    equilibrium_exists_unique (μ := ![1, 1]) (φ := ![1, 2]) (κ := ![1, 2])
      (A := 2) (α := 1 / 2) (δ := 1 / 4) (lam := 1 / 2) (β := 1 / 2)
      (by intro i; fin_cases i <;>
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons])
      (by intro i; fin_cases i <;>
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons])
      (by intro i; fin_cases i <;>
        norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨K, L, w, r, γ, ℓ, x, m, S.K_pos, S.L_pos, ⟨S, hm, hℓ, hEuler⟩, hu⟩

/-- **NEGATIVE for `equilibrium_exists_unique`, dropping `hβ1`.** The same
primitives with `β = 2`. Every other hypothesis holds. No tuple is
stationary and meets the Euler condition. The Euler condition forces
`r = -1 / 4`. A stationary rent is positive. So `hβ1` cannot be dropped. -/
theorem equilibrium_exists_unique_NEGATIVE_hβ1 :
    (∀ i, 0 < (![1, 1] : Fin 2 → ℝ) i) ∧ (∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i) ∧
      (∀ i, 0 < (![1, 2] : Fin 2 → ℝ) i) ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧
      (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ ¬ (2 : ℝ) < 1 ∧
      ¬ ∃ K L w r γ : ℝ, ∃ ℓ x m : Fin 2 → ℝ,
        IsStationary ![1, 1] m ![1, 2] ![1, 2] 2 (1 / 2)
            (LabourConverge.sstar (1 / 2) 2 (1 / 4)) (1 / 4) (1 / 2)
            K L w r γ ℓ x ∧
          (∀ i, m i = (r - 1 / 4) * (x i * K) / ![1, 1] i) ∧
          (∀ i, ℓ i = lopt w (m i) (![1, 2] i)) ∧
          (2 : ℝ) * (1 - 1 / 4 + r) = 1 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro i; fin_cases i <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · intro i; fin_cases i <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · intro i; fin_cases i <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · rintro ⟨K, L, _w, r, _γ, _ℓ, _x, _m, S, -, -, hEuler⟩
    have hr : 0 < r := by
      rw [S.rent_eq]
      exact (prices_pos 2 (1 / 2) K L (by norm_num) (by norm_num) (by norm_num)
        S.K_pos S.L_pos).2
    linarith

end StationaryDividendEquilibrium

#print axioms StationaryDividendEquilibrium.hoursAt_eq
#print axioms StationaryDividendEquilibrium.ratio_eq_ks
#print axioms StationaryDividendEquilibrium.equilibrium_exists_unique
#print axioms StationaryDividendEquilibrium.household_optimal
#print axioms StationaryDividendEquilibrium.resources
#print axioms StationaryDividendEquilibrium.saving_share_unique
#print axioms StationaryDividendEquilibrium.equilibrium_exists_unique_witness
#print axioms StationaryDividendEquilibrium.equilibrium_exists_unique_NEGATIVE_hβ1
