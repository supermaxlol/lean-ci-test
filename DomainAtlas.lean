/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import DecentralWelfare
import InfiniteBoundary
import RamseySpeed
import TiedSavers
import ManySaverBoundary

/-!
# Uniqueness, stability and comparative statics on a stated domain (Stage 1027)

Setting: the economy `e` of Stage 1024. Write `n` for the number of household types,
`k_s = (s A / δ)^(1/(1-α))` for the stationary capital intensity (Stage 1015's `ratio_ks`) and
`γ* = δ / (1 - δ)` for the stationary issuance rate.

**The domain.** `Domain e` is `e.Valid ∧ e.lam < 1`. The uniqueness, stability and
comparative-statics results below need no hypotheses beyond these. `Valid`
already contains `0 < δ < 1`, `0 < s < 1`, `κ > 0` and `δ + g > 0`. The case `λ = 1` is valid but
outside the domain. `Domain.set_s`, `Domain.set_A`, `Domain.set_delta`: changing `s`, `A` or `δ`
within their valid ranges stays in the domain, so the comparisons below are between economies
that have stationary equilibria.

**On the domain** (imported from Stage 1025, not reproved).

* `equilibrium_unique`: exactly one infinite-horizon equilibrium from `(K0, x0)`.
* `stationary_unique`: exactly one stationary equilibrium, with issuance rate `γ*`.
* `converges`: every equilibrium, from any start, converges to it (Stage 1016). This is the
  global convergence proved there; nothing beyond it is assumed.
* `growth_converges`: every growth equilibrium converges to the balanced growth path (Stage
  1022).

**Comparative statics of the stationary state, on the domain.**

* `ks_strictMono_s`, `ks_strictMono_A`, `ks_strictAnti_delta`: `k_s` rises strictly with `s` and
  `A` and falls strictly with `δ`.
* `intensity_eq`: the stationary intensity `K_s / L_s` of `e` is `k_s`.
* `intensity_mono_s`, `intensity_mono_A`, `intensity_anti_delta`: so the stationary intensity of
  an economy in the domain rises with `s` and `A` and falls with `δ`, all else equal.
* `share_order`: stationary shares are strictly ordered by the saving fractions `κ_i`
  (Stage 1017).
* `floor_le`, `floor_pos`, `floor_strictAnti_lam`, `floor_strictMono_delta`: every stationary
  share is at least `(1 - λ) δ / n > 0`, and this floor rises strictly with `1 - λ` and with `δ`.
* `gamma_star_strictMono`: `γ*` rises strictly with `δ` on `δ < 1`.

**Outside the domain** (failure results imported, not reproved; each is a perturbation of a valid
economy `e` in one primitive, all other hypotheses kept).

* `lambda_one_not_unique`: `λ = 1`, any `κ > 0`, two types: two stationary equilibria with the same
  aggregates and different splits (Stage 989's `not_unique`).
* `lambda_one_continuum`: `λ = 1` and equal fractions: every split on the simplex is the split of
  a stationary equilibrium, and the constant path at it is an infinite-horizon equilibrium
  (Stage 1016's `lambda_one_continuum`). `tied_continuum`: the same for a tied set of savers
  with the others saving nothing (Stage 993's `tie_continuum`).
* `lambda_one_no_floor`: `λ = 1`, `κ_k < κ_h`, `x_0 h > 0`: an equilibrium exists, and in every
  such equilibrium household `k`'s share tends to `0`, so no positive floor holds
  (Stage 1023's `lambda_one_vanishes'`).
* `delta_zero`: `δ = 0`: an equilibrium exists, its capital tends to `+∞`, and there is no
  stationary state (Stage 1023).
* `delta_one`: `δ = 1`: the formal equilibrium has `γ_t = 0`, the unit price is `0`, investment
  is positive, and no issuance rate finances it (Stage 1023).
* `no_balanced_growth`: `δ + g ≤ 0` with `1 + g > 0`: growth equilibria exist, detrended capital
  tends to `+∞`, no growth equilibrium is a balanced path, and the detrended economy has no
  stationary state (Stage 1023).

**The capital share `α` is not signed.** It is excluded from the domain claims.

* `ks_mono_alpha`: `k_s` rises with `α` when `s A / δ > 1`.
* `ks_alpha_not_mono`: with `A = 1`, `s = 1/4`, `δ = 1/2` (inside the domain's ranges) raising
  `α` from `1/2` to `2/3` lowers `k_s` from `1/4` to `1/8`.
* `ramsey_alpha_reversal`: the patient Ramsey intensity `K*_δ` can fall when `α` rises
  (Stage 1000's `kstar_alpha_not_mono`, at `δ = 1`, which is outside `Valid`).

Status: **PROVED** for the claims above. The domain results are those of Stages 1015-1026 for
the economy of Stage 1024 (constant saving share `s`, given `κ_i` and `m_i`); the boundary
results are **NEGATIVE**.

**Not claimed here.** Comparative statics of the transition path, of the stationary capital level
`K_s` (only the intensity), or of the shares in `λ` or `κ` beyond their order. Any result with
optimal saving. Stability of anything for `λ = 1` beyond the failure cases. The sign of the `α`
comparative static in general.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace DomainAtlas
open VotedOwnership ConstrainedShares FactorPrices LabourCorners LabourTransition
  IntegratedStationary InfiniteEquilibrium BalancedGrowthPath ManySaverReduce
  ProductiveOwnershipEconomy DepreciationGolden

variable {I : Type*} [Fintype I] {e : ProductiveOwnershipEconomy I}

/-- The domain: a valid economy in which a positive fraction of new units is granted. -/
structure Domain (e : ProductiveOwnershipEconomy I) : Prop where
  valid : e.Valid
  lam_lt : e.lam < 1

namespace Domain

/-- Changing the saving share within `(0, 1)` stays in the domain. -/
theorem set_s (D : Domain e) {s' : ℝ} (h0 : 0 < s') (h1 : s' < 1) :
    Domain ({ e with s := s' } : ProductiveOwnershipEconomy I) :=
  ⟨{ D.valid with hs := h0, hs1 := h1 }, D.lam_lt⟩

/-- Changing productivity within `(0, ∞)` stays in the domain. -/
theorem set_A (D : Domain e) {A' : ℝ} (h0 : 0 < A') :
    Domain ({ e with A := A' } : ProductiveOwnershipEconomy I) :=
  ⟨{ D.valid with hA := h0 }, D.lam_lt⟩

/-- Changing depreciation within `(0, 1)`, with `δ' + g > 0`, stays in the domain. -/
theorem set_delta (D : Domain e) {δ' : ℝ} (h0 : 0 < δ') (h1 : δ' < 1) (hg : 0 < δ' + e.g) :
    Domain ({ e with δ := δ' } : ProductiveOwnershipEconomy I) :=
  ⟨{ D.valid with hδ := h0, hδ1 := h1, hdg := hg }, D.lam_lt⟩

end Domain

/-! ## Uniqueness and global stability on the domain -/

/-- **One infinite-horizon equilibrium from `(K0, x0)`.** -/
theorem equilibrium_unique (D : Domain e) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x ∧ K 0 = e.K0 ∧ x 0 = e.x0) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℕ → ℝ, ∀ ℓ x ℓ' x' : ℕ → I → ℝ,
      e.Equilibrium K L w r γ ℓ x → K 0 = e.K0 → x 0 = e.x0 →
      e.Equilibrium K' L' w' r' γ' ℓ' x' → K' 0 = e.K0 → x' 0 = e.x0 →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x' :=
  MainExistence.exists_unique D.valid

/-- **One stationary equilibrium, with issuance rate `γ*`.** -/
theorem stationary_unique (D : Domain e) :
    (∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ, e.Stationary K L w r γ ℓ x ∧ γ = e.δ / (1 - e.δ)) ∧
    ∀ K L w r γ K' L' w' r' γ' : ℝ, ∀ ℓ x ℓ' x' : I → ℝ,
      e.Stationary K L w r γ ℓ x → e.Stationary K' L' w' r' γ' ℓ' x' →
        K = K' ∧ L = L' ∧ w = w' ∧ r = r' ∧ γ = γ' ∧ ℓ = ℓ' ∧ x = x' :=
  MainExistence.stationary D.valid D.lam_lt

/-- **Global convergence to the stationary equilibrium.** -/
theorem converges (D : Domain e) {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (E : e.Equilibrium K L w r γ ℓ x) :
    Tendsto K atTop (𝓝 Ks) ∧ Tendsto L atTop (𝓝 Ls) ∧ Tendsto w atTop (𝓝 ws) ∧
      Tendsto r atTop (𝓝 rs) ∧ Tendsto γ atTop (𝓝 (e.δ / (1 - e.δ))) ∧
      ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i)) :=
  MainExistence.converges D.valid D.lam_lt S E

/-- **Global convergence to the balanced growth path.** -/
theorem growth_converges (D : Domain e) {ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.DetrendedStationary ks Ls ws rs γs ℓs xs) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (G : e.GrowthEquilibrium K L w r γ ℓ x) :
    Tendsto (fun t => K t / tech e.g t) atTop (𝓝 ks) ∧ Tendsto L atTop (𝓝 Ls) ∧
      Tendsto (fun t => w t / tech e.g t) atTop (𝓝 ws) ∧ Tendsto r atTop (𝓝 rs) ∧
      Tendsto γ atTop (𝓝 ((e.δ + e.g) / (1 - e.δ))) ∧
      (∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i))) ∧
      Tendsto (fun t => K (t + 1) / K t) atTop (𝓝 (1 + e.g)) :=
  (MainExistence.balanced D.valid D.lam_lt).2 _ _ _ _ _ _ _ S _ _ _ _ _ _ _ G

/-! ## Comparative statics of the stationary intensity -/

/-- **`k_s` rises strictly with the saving share.** -/
theorem ks_strictMono_s {A α δ s₁ s₂ : ℝ} (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ)
    (h₁ : 0 < s₁) (h12 : s₁ < s₂) : ks A α s₁ δ < ks A α s₂ δ := by
  have hexp : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  unfold ks
  exact Real.rpow_lt_rpow (by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h12 hA) hδ) hexp

/-- **`k_s` rises strictly with productivity.** -/
theorem ks_strictMono_A {α δ s A₁ A₂ : ℝ} (hα1 : α < 1) (hs : 0 < s) (hδ : 0 < δ)
    (h₁ : 0 < A₁) (h12 : A₁ < A₂) : ks A₁ α s δ < ks A₂ α s δ := by
  have hexp : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  unfold ks
  exact Real.rpow_lt_rpow (by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h12 hs) hδ) hexp

/-- **`k_s` falls strictly with depreciation.** -/
theorem ks_strictAnti_delta {A α s δ₁ δ₂ : ℝ} (hα1 : α < 1) (hA : 0 < A) (hs : 0 < s)
    (h₁ : 0 < δ₁) (h12 : δ₁ < δ₂) : ks A α s δ₂ < ks A α s δ₁ := by
  have hexp : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  have hsA : 0 < s * A := mul_pos hs hA
  unfold ks
  exact Real.rpow_lt_rpow (div_pos hsA (h₁.trans h12)).le
    (div_lt_div_of_pos_left hsA h₁ h12) hexp

/-- **The stationary intensity of an economy in the domain is `k_s`.** -/
theorem intensity_eq (D : Domain e) {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) : Ks / Ls = ks e.A e.α e.s e.δ :=
  ratio_ks D.valid.hyp D.valid.hs D.valid.hδ S

/-- **A higher saving share gives a higher stationary intensity.** -/
theorem intensity_mono_s (D : Domain e) {s' : ℝ} (h : e.s < s') {Ks Ls ws rs γs : ℝ}
    {ℓs xs : I → ℝ} (S : e.Stationary Ks Ls ws rs γs ℓs xs) {Ks' Ls' ws' rs' γs' : ℝ}
    {ℓs' xs' : I → ℝ}
    (S' : ({ e with s := s' } : ProductiveOwnershipEconomy I).Stationary Ks' Ls' ws' rs' γs' ℓs'
      xs') : Ks / Ls < Ks' / Ls' := by
  rw [intensity_eq D S, ratio_ks D.valid.hyp (D.valid.hs.trans h) D.valid.hδ S']
  exact ks_strictMono_s D.valid.hα1 D.valid.hA D.valid.hδ D.valid.hs h

/-- **Higher productivity gives a higher stationary intensity.** -/
theorem intensity_mono_A (D : Domain e) {A' : ℝ} (h : e.A < A') {Ks Ls ws rs γs : ℝ}
    {ℓs xs : I → ℝ} (S : e.Stationary Ks Ls ws rs γs ℓs xs) {Ks' Ls' ws' rs' γs' : ℝ}
    {ℓs' xs' : I → ℝ}
    (S' : ({ e with A := A' } : ProductiveOwnershipEconomy I).Stationary Ks' Ls' ws' rs' γs' ℓs'
      xs') : Ks / Ls < Ks' / Ls' := by
  have H' : Hyp e.μ e.m e.φ A' e.α e.i0 := { D.valid.hyp with hA := D.valid.hA.trans h }
  rw [intensity_eq D S, ratio_ks H' D.valid.hs D.valid.hδ S']
  exact ks_strictMono_A D.valid.hα1 D.valid.hs D.valid.hδ D.valid.hA h

/-- **Faster depreciation gives a lower stationary intensity.** -/
theorem intensity_anti_delta (D : Domain e) {δ' : ℝ} (h : e.δ < δ') {Ks Ls ws rs γs : ℝ}
    {ℓs xs : I → ℝ} (S : e.Stationary Ks Ls ws rs γs ℓs xs) {Ks' Ls' ws' rs' γs' : ℝ}
    {ℓs' xs' : I → ℝ}
    (S' : ({ e with δ := δ' } : ProductiveOwnershipEconomy I).Stationary Ks' Ls' ws' rs' γs' ℓs'
      xs') : Ks' / Ls' < Ks / Ls := by
  rw [intensity_eq D S, ratio_ks D.valid.hyp D.valid.hs (D.valid.hδ.trans h) S']
  exact ks_strictAnti_delta D.valid.hα1 D.valid.hA D.valid.hs D.valid.hδ h

/-! ## Shares, floor and issuance rate -/

/-- **Stationary shares are ordered by the saving fractions.** -/
theorem share_order (D : Domain e) {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) (i j : I) (hij : e.κ i < e.κ j) : xs i < xs j :=
  DecentralWelfare.share_order D.valid D.lam_lt S i j hij

/-- The stationary floor `(1 - λ) δ / n`. -/
def floorS (I : Type*) [Fintype I] (lam δ : ℝ) : ℝ := (1 - lam) * δ / (Fintype.card I : ℝ)

/-- **Every stationary share is at least the floor.** -/
theorem floor_le (D : Domain e) {Ks Ls ws rs γs : ℝ} {ℓs xs : I → ℝ}
    (S : e.Stationary Ks Ls ws rs γs ℓs xs) (i : I) : floorS I e.lam e.δ ≤ xs i :=
  DecentralWelfare.share_floor D.valid D.lam_lt S i

/-- **The floor is positive on the domain.** -/
theorem floor_pos (D : Domain e) : 0 < floorS I e.lam e.δ := by
  have := D.valid.nonempty
  exact div_pos (mul_pos (by linarith [D.lam_lt]) D.valid.hδ) card_pos_real

/-- **The floor rises strictly with `1 - λ`.** -/
theorem floor_strictAnti_lam [Nonempty I] {δ lam₁ lam₂ : ℝ} (hδ : 0 < δ) (h12 : lam₁ < lam₂) :
    floorS I lam₂ δ < floorS I lam₁ δ :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hδ) card_pos_real

/-- **The floor rises strictly with `δ`.** -/
theorem floor_strictMono_delta [Nonempty I] {lam δ₁ δ₂ : ℝ} (hl : lam < 1) (h12 : δ₁ < δ₂) :
    floorS I lam δ₁ < floorS I lam δ₂ :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h12 (by linarith)) card_pos_real

/-- **The stationary issuance rate `γ* = δ / (1 - δ)` rises strictly with `δ`.** -/
theorem gamma_star_strictMono {δ₁ δ₂ : ℝ} (h12 : δ₁ < δ₂) (h2 : δ₂ < 1) :
    δ₁ / (1 - δ₁) < δ₂ / (1 - δ₂) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ## The capital share is not signed -/

/-- **`k_s` rises with `α` when `s A / δ > 1`.** -/
theorem ks_mono_alpha {A s δ α₁ α₂ : ℝ} (hb : 1 < s * A / δ) (h12 : α₁ < α₂) (h2 : α₂ < 1) :
    ks A α₁ s δ < ks A α₂ s δ := by
  unfold ks
  exact Real.rpow_lt_rpow_of_exponent_lt hb
    (one_div_lt_one_div_of_lt (by linarith) (by linarith))

/-- **Negative: `k_s` can fall when `α` rises, at parameters inside the domain's ranges.** -/
theorem ks_alpha_not_mono : ks 1 (2 / 3) (1 / 4) (1 / 2) < ks 1 (1 / 2) (1 / 4) (1 / 2) := by
  have h1 : ks 1 (1 / 2) (1 / 4) (1 / 2) = (1 / 2 : ℝ) ^ ((2 : ℕ) : ℝ) := by
    unfold ks
    congr 1 <;> norm_num
  have h2 : ks 1 (2 / 3) (1 / 4) (1 / 2) = (1 / 2 : ℝ) ^ ((3 : ℕ) : ℝ) := by
    unfold ks
    congr 1 <;> norm_num
  rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

/-- **Negative: the patient Ramsey intensity can fall when `α` rises** (Stage 1000, `δ = 1`). -/
theorem ramsey_alpha_reversal :
    kstar_d (2 / 3) 1 (1 / 2) 1 < kstar_d (1 / 2) 1 (1 / 2) 1 :=
  RamseySpeed.kstar_alpha_not_mono

/-! ## Outside the domain: `λ = 1` -/

/-- A stationary state keeps its aggregates when its split is replaced by any fixed point of
the share map at `γ*`, for any fractions and any `λ`. -/
theorem restamp {μ m φ κ κ' : I → ℝ} {A α s δ lam lam' K L w r γ : ℝ} {ℓ x y : I → ℝ}
    (hδ1 : δ < 1) (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (hy : Simplex y)
    (hf : stepK (δ / (1 - δ)) lam' κ' y = y) :
    IsStationary μ m φ κ' A α s δ lam' K L w r γ ℓ y :=
  { S with
    shares := by
      rw [gamma_eq hδ1 S]
      exact hf
    simplex := hy }

/-- The aggregates of a stationary state exist for every valid economy (taken at `λ = 0`). -/
theorem base_stationary (V : e.Valid) :
    ∃ K L w r γ : ℝ, ∃ ℓ x : I → ℝ,
      IsStationary e.μ e.m e.φ e.κ e.A e.α e.s e.δ 0 K L w r γ ℓ x := by
  have := V.nonempty
  exact (IntegratedStationary.exists_unique V.hyp V.hs V.hδ V.hδ1 le_rfl zero_lt_one V.hκ).1

/-- **Negative: with `λ = 1` and two types the stationary equilibrium is not unique.** -/
theorem lambda_one_not_unique (V : e.Valid) {k l : I} (hkl : k ≠ l) :
    ∃ K L w r γ : ℝ, ∃ ℓ y y' : I → ℝ,
      ({ e with lam := 1 } : ProductiveOwnershipEconomy I).Stationary K L w r γ ℓ y ∧
      ({ e with lam := 1 } : ProductiveOwnershipEconomy I).Stationary K L w r γ ℓ y' ∧
      y ≠ y' := by
  classical
  obtain ⟨K, L, w, r, γ, ℓ, x, S⟩ := base_stationary V
  have hb : 1 + e.δ / (1 - e.δ) ≠ 0 := by
    have := V.gamma_star_pos
    linarith
  obtain ⟨y, y', hy, hy', hf, hf', hne⟩ :=
    ManySaverBoundary.not_unique (e.δ / (1 - e.δ)) 1 e.κ V.hκ hb (Or.inr rfl) k l hkl
  exact ⟨K, L, w, r, γ, ℓ, y, y', restamp V.hδ1 S hy hf, restamp V.hδ1 S hy' hf', hne⟩

/-- **Negative: with `λ = 1` and equal fractions every split is stationary.** -/
theorem lambda_one_continuum (V : e.Valid) {c : ℝ} (hc : 0 < c) :
    ∃ K L w r γ : ℝ, ∃ ℓ : I → ℝ, ∀ y : I → ℝ, Simplex y →
      ({ e with lam := 1, κ := fun _ => c } : ProductiveOwnershipEconomy I).Stationary
        K L w r γ ℓ y ∧
      ({ e with lam := 1, κ := fun _ => c } : ProductiveOwnershipEconomy I).Equilibrium
        (fun _ => K) (fun _ => L) (fun _ => w) (fun _ => r) (fun _ => γ) (fun _ => ℓ)
        (fun _ => y) := by
  obtain ⟨K, L, w, r, γ, ℓ, x, S⟩ := base_stationary V
  refine ⟨K, L, w, r, γ, ℓ, fun y hy => ?_⟩
  have S1 : IsStationary e.μ e.m e.φ (fun _ => c) e.A e.α e.s e.δ 1 K L w r γ ℓ y :=
    restamp V.hδ1 S hy
      (IntegratedStability.lambda_one_continuum _ c V.gamma_star_pos.le hc y hy)
  exact ⟨S1, stationary_infEq S1⟩

/-- **Negative: with `λ = 1` and a tied set of savers, every split held by the set is
stationary** (Stage 993). -/
theorem tied_continuum [DecidableEq I] (P : Finset I) {γ k : ℝ} (hγ : 0 ≤ γ) (hk : 0 < k)
    {y : I → ℝ} (hy : Simplex y) (hsupp : ∀ i, i ∉ P → y i = 0) :
    stepK γ 1 (TiedSavers.tie P k) y = y :=
  TiedSavers.tie_continuum P γ k y hγ hk hy hsupp

/-- **Negative: with `λ = 1` the less patient household's share vanishes; no floor holds.** -/
theorem lambda_one_no_floor (V : e.Valid) {h k : I} (hlt : e.κ k < e.κ h) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      ({ e with lam := 1 } : ProductiveOwnershipEconomy I).Equilibrium K L w r γ ℓ x ∧
        K 0 = e.K0 ∧ x 0 = e.x0) ∧
    ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ,
      ({ e with lam := 1 } : ProductiveOwnershipEconomy I).Equilibrium K L w r γ ℓ x →
      0 < x 0 h →
        Tendsto (fun t => x t k) atTop (𝓝 0) ∧ ∀ c : ℝ, 0 < c → ∃ t, x t k < c := by
  have := V.nonempty
  have V1 : ({ e with lam := 1 } : ProductiveOwnershipEconomy I).Valid :=
    { V with hl0 := zero_le_one, hl1 := le_rfl }
  refine ⟨V1.exists_unique.1, fun K L w r γ ℓ x E hx0 => ?_⟩
  have hT := InfiniteBoundary.lambda_one_vanishes' V.hyp V.hs V.hδ1 V.hκ E hlt hx0
  exact ⟨hT, fun c hc => (hT.eventually (gt_mem_nhds hc)).exists⟩

/-! ## Outside the domain: `δ = 0`, `δ = 1`, `δ + g ≤ 0` -/

/-- **Negative: with `δ = 0` capital is unbounded and there is no stationary state.** -/
theorem delta_zero (V : e.Valid) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      ({ e with δ := 0 } : ProductiveOwnershipEconomy I).Equilibrium K L w r γ ℓ x ∧
        K 0 = e.K0 ∧ x 0 = e.x0) ∧
    (∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ,
      ({ e with δ := 0 } : ProductiveOwnershipEconomy I).Equilibrium K L w r γ ℓ x →
        Tendsto K atTop atTop) ∧
    ∀ Ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ,
      ¬ ({ e with δ := 0 } : ProductiveOwnershipEconomy I).Stationary Ks Ls ws rs γs ℓs xs := by
  have := V.nonempty
  obtain ⟨P, hdiv, hno⟩ :=
    InfiniteBoundary.delta_zero V.hyp V.hs V.hl0 V.hl1 V.hκ V.hK0 V.hx0
  exact ⟨⟨_, _, _, _, _, _, _, P, rfl, rfl⟩, fun _ _ _ _ _ _ _ E => hdiv E, hno⟩

/-- **Negative: with `δ = 1` no issuance rate finances the positive investment.** -/
theorem delta_one (V : e.Valid) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      ({ e with δ := 1 } : ProductiveOwnershipEconomy I).Equilibrium K L w r γ ℓ x ∧
        K 0 = e.K0 ∧ x 0 = e.x0) ∧
    ∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ,
      ({ e with δ := 1 } : ProductiveOwnershipEconomy I).Equilibrium K L w r γ ℓ x → ∀ t,
        γ t = 0 ∧ IntegratedIssuance.price 1 (K t) = 0 ∧
        0 < EnterpriseInvest.invest 1 (K t) (K (t + 1)) ∧
        ∀ γ' : ℝ, IntegratedIssuance.price 1 (K t) * γ' ≠
          EnterpriseInvest.invest 1 (K t) (K (t + 1)) := by
  have := V.nonempty
  refine ⟨⟨_, _, _, _, _, _, _,
    InfiniteBoundary.delta_one_exists V.hyp V.hs V.hl0 V.hl1 V.hκ V.hK0 V.hx0, rfl, rfl⟩,
    fun K L w r γ ℓ x E t => ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := InfiniteBoundary.delta_one V.hyp V.hs E t
  exact ⟨h1, (IntegratedIssuance.full_depreciation_breaks (K t) 0).1, h3, h4⟩

/-- **Negative: with `δ + g ≤ 0` there is no balanced growth path.** -/
theorem no_balanced_growth (V : e.Valid) {g' : ℝ} (hg : 0 < 1 + g') (hdg : e.δ + g' ≤ 0) :
    (∃ K L w r γ : ℕ → ℝ, ∃ ℓ x : ℕ → I → ℝ,
      ({ e with g := g' } : ProductiveOwnershipEconomy I).GrowthEquilibrium K L w r γ ℓ x ∧
        K 0 = e.K0 ∧ x 0 = e.x0) ∧
    (∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ,
      ({ e with g := g' } : ProductiveOwnershipEconomy I).GrowthEquilibrium K L w r γ ℓ x →
        Tendsto (fun t => K t / tech g' t) atTop atTop) ∧
    (∀ K L w r γ : ℕ → ℝ, ∀ ℓ x : ℕ → I → ℝ,
      ({ e with g := g' } : ProductiveOwnershipEconomy I).GrowthEquilibrium K L w r γ ℓ x →
        ∀ k : ℝ, ¬ ∀ t, K t = k * tech g' t) ∧
    ∀ ks Ls ws rs γs : ℝ, ∀ ℓs xs : I → ℝ,
      ¬ ({ e with g := g' } : ProductiveOwnershipEconomy I).DetrendedStationary
        ks Ls ws rs γs ℓs xs := by
  have := V.nonempty
  obtain ⟨hex, hdiv, hno, hst⟩ :=
    InfiniteBoundary.growth_no_bgp V.hyp V.hs hg hdg V.hδ1 V.hl0 V.hl1 V.hκ V.hK0 V.hx0
  exact ⟨hex, fun _ _ _ _ _ _ _ G => hdiv G, fun _ _ _ _ _ _ _ G => hno G, hst⟩

end DomainAtlas

#print axioms DomainAtlas.Domain.set_s
#print axioms DomainAtlas.Domain.set_A
#print axioms DomainAtlas.Domain.set_delta
#print axioms DomainAtlas.equilibrium_unique
#print axioms DomainAtlas.stationary_unique
#print axioms DomainAtlas.converges
#print axioms DomainAtlas.growth_converges
#print axioms DomainAtlas.ks_strictMono_s
#print axioms DomainAtlas.ks_strictMono_A
#print axioms DomainAtlas.ks_strictAnti_delta
#print axioms DomainAtlas.intensity_eq
#print axioms DomainAtlas.intensity_mono_s
#print axioms DomainAtlas.intensity_mono_A
#print axioms DomainAtlas.intensity_anti_delta
#print axioms DomainAtlas.share_order
#print axioms DomainAtlas.floor_le
#print axioms DomainAtlas.floor_pos
#print axioms DomainAtlas.floor_strictAnti_lam
#print axioms DomainAtlas.floor_strictMono_delta
#print axioms DomainAtlas.gamma_star_strictMono
#print axioms DomainAtlas.ks_mono_alpha
#print axioms DomainAtlas.ks_alpha_not_mono
#print axioms DomainAtlas.ramsey_alpha_reversal
#print axioms DomainAtlas.restamp
#print axioms DomainAtlas.base_stationary
#print axioms DomainAtlas.lambda_one_not_unique
#print axioms DomainAtlas.lambda_one_continuum
#print axioms DomainAtlas.tied_continuum
#print axioms DomainAtlas.lambda_one_no_floor
#print axioms DomainAtlas.delta_zero
#print axioms DomainAtlas.delta_one
#print axioms DomainAtlas.no_balanced_growth
