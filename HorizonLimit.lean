/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import IntegratedStability

/-!
# Finite horizons converge at equilibrium prices (Stage 1020)

Setting of Stages 1014-1016: household types with masses `μ`, leisure weights `φ`, given
non-labour incomes `m` in the hours decision (one wage-only type `i0`), saving fractions
`κ > 0`, constant aggregate saving share `s > 0`, depreciation `0 < δ < 1`, and a fraction `λ`
of new units sold pro rata.

For each horizon `T` let `(K^T, L^T, w^T, r^T, γ^T, ℓ^T, x^T)` be a Stage 1014 equilibrium over
the dates `0, …, T` (`FiniteEq … T`), all with the same start `K_0`, `x_0`. Prices are
`p^T = (w^T, r^T, γ^T)`.

**Consistency across horizons.** Stage 1014 builds the equilibrium by forward recursion, so the
horizon never enters the construction.

* `restrict`: an equilibrium over `T` is an equilibrium over every shorter horizon `T' ≤ T`.
* `congr`: only the dates `t ≤ T` (and `t < T` for `γ`) matter.
* `consistent`: two equilibria with the same start, over horizons `T` and `T'`, agree at every
  date `t ≤ min T T'` (and their issuance rates at `t < min T T'`). The date-`t` part of the
  equilibrium does not depend on the horizon.
* `eventually_eq`, `eventually_gamma`: for `T ≥ t` the date-`t` values of the horizon-`T`
  equilibrium are Stage 1014's constructed path at `t`.

**Convergence as `T → ∞`. Topology: the product (pointwise) topology** on sequences
`ℕ → ℝ` and `ℕ → I → ℝ` (Mathlib's `Pi` topology; `tendsto_pi_nhds`).

* `tendsto_K`, `tendsto_L`, `tendsto_w`, `tendsto_r`, `tendsto_gamma`, `tendsto_hours`,
  `tendsto_shares`, collected in `horizon_limit`: `K^T → K^∞`, `L^T → L^∞`, `w^T → w^∞`,
  `r^T → r^∞`, `γ^T → γ^∞`, `ℓ^T → ℓ^∞`, `x^T → x^∞` in that topology, where `(·)^∞` is Stage
  1014's constructed path (the infinite-horizon equilibrium of Stage 1021). Each coordinate is
  eventually constant, so the convergence is exact after finitely many horizons, date by date.

**Then `t → ∞`: the stationary state.**

* `joint_limit`: along any sequence of pairs `(T_n, t_n)` with `t_n ≤ T_n` and `t_n → ∞`,
  `K^{T_n}_{t_n} → K*`, `L → L*`, `w → w*`, `r → r*` and every share `→ x*_i`, the Stage 1015
  stationary state (by Stage 1016's `integrated_converge`). `diagonal`: in particular the
  terminal values `K^T_T, …` tend to the stationary state.
* `iterated_limit`: `lim_t lim_T K^T_t = K*`, and the same for `L`, `w`, `r`, `γ` and shares.

**What is not claimed: uniform convergence in `t`.** A horizon-`T` equilibrium says nothing about
dates after `T`, so `sup_t |K^T_t - K^∞_t|` depends on how the sequence is filled in beyond `T`.

* `not_uniform`: filling capital with `0` after `T` gives, for every `T`, a valid horizon-`T`
  equilibrium; the family converges in the product topology, but
  `|K^T_{T+1} - K^∞_{T+1}| ≥ min K_0 K_lo > 0` for every `T`, so it does not converge uniformly.
  (With the canonical filling, Stage 1014's own path, every `K^T` equals `K^∞` and convergence is
  trivially uniform; nothing between these two is claimed.)

Status: **PROVED** for the economy of Stages 1014-1016 (constant saving share `s`, given `κ_i`,
incomes `m_i` fixed in the hours decision). The limits as `t → ∞` need `λ < 1` for the shares.

**Not claimed here.** Convergence of horizon-`T` equilibria in which saving is chosen optimally
with a terminal condition at `T` (then the horizon does enter the date-`t` choice, as in Stages
886 and 995); uniform convergence in `t`; any rate.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace HorizonLimit
open VotedOwnership ConstrainedShares FactorPrices LabourAllTypes LabourAggregate LabourCorners
  LabourTransition LabourConverge EnterpriseInvest IntegratedIssuance IntegratedFinite
  IntegratedStationary IntegratedStability

variable {I : Type*} [Fintype I]
variable {μ m φ κ : I → ℝ} {A α s δ lam K0 : ℝ} {i0 : I}

/-! ## Consistency across horizons -/

/-- **A shorter horizon keeps an equilibrium.** -/
theorem restrict {T T' : ℕ} (hT : T' ≤ T) {K L w r γ : ℕ → ℝ} {ℓ x : ℕ → I → ℝ}
    (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x) :
    FiniteEq μ m φ κ A α s δ lam T' K L w r γ ℓ x where
  K_pos t ht := E.K_pos t (ht.trans hT)
  L_pos t ht := E.L_pos t (ht.trans hT)
  hours_nonneg t ht := E.hours_nonneg t (ht.trans hT)
  hours t ht := E.hours t (ht.trans hT)
  clear t ht := E.clear t (ht.trans hT)
  wage_eq t ht := E.wage_eq t (ht.trans hT)
  rent_eq t ht := E.rent_eq t (ht.trans hT)
  accum t ht := E.accum t (lt_of_lt_of_le ht hT)
  issue t ht := E.issue t (lt_of_lt_of_le ht hT)
  shares t ht := E.shares t (lt_of_lt_of_le ht hT)
  simplex t ht := E.simplex t (ht.trans hT)

/-- **Only the dates up to the horizon matter.** -/
theorem congr {T : ℕ} {K L w r γ K' L' w' r' γ' : ℕ → ℝ} {ℓ x ℓ' x' : ℕ → I → ℝ}
    (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x)
    (hK : ∀ t ≤ T, K' t = K t) (hL : ∀ t ≤ T, L' t = L t) (hw : ∀ t ≤ T, w' t = w t)
    (hr : ∀ t ≤ T, r' t = r t) (hγ : ∀ t < T, γ' t = γ t) (hℓ : ∀ t ≤ T, ℓ' t = ℓ t)
    (hx : ∀ t ≤ T, x' t = x t) :
    FiniteEq μ m φ κ A α s δ lam T K' L' w' r' γ' ℓ' x' where
  K_pos t ht := by rw [hK t ht]; exact E.K_pos t ht
  L_pos t ht := by rw [hL t ht]; exact E.L_pos t ht
  hours_nonneg t ht i := by rw [hℓ t ht]; exact E.hours_nonneg t ht i
  hours t ht i := by rw [hℓ t ht, hw t ht]; exact E.hours t ht i
  clear t ht := by rw [hL t ht, hℓ t ht]; exact E.clear t ht
  wage_eq t ht := by rw [hw t ht, hK t ht, hL t ht]; exact E.wage_eq t ht
  rent_eq t ht := by rw [hr t ht, hK t ht, hL t ht]; exact E.rent_eq t ht
  accum t ht := by rw [hK (t + 1) ht, hK t ht.le, hL t ht.le]; exact E.accum t ht
  issue t ht := by rw [hγ t ht, hK t ht.le, hK (t + 1) ht]; exact E.issue t ht
  shares t ht := by rw [hx (t + 1) ht, hx t ht.le, hγ t ht]; exact E.shares t ht
  simplex t ht := by rw [hx t ht]; exact E.simplex t ht

/-- **The date-`t` part of an equilibrium does not depend on the horizon.** -/
theorem consistent (H : Hyp μ m φ A α i0) (hδ1 : δ < 1) {T T' : ℕ}
    {K L w r γ K' L' w' r' γ' : ℕ → ℝ}
    {ℓ x ℓ' x' : ℕ → I → ℝ} (E : FiniteEq μ m φ κ A α s δ lam T K L w r γ ℓ x)
    (E' : FiniteEq μ m φ κ A α s δ lam T' K' L' w' r' γ' ℓ' x') (hK0 : K 0 = K' 0)
    (hx0 : x 0 = x' 0) :
    (∀ t, t ≤ T → t ≤ T' →
      K t = K' t ∧ L t = L' t ∧ w t = w' t ∧ r t = r' t ∧ ℓ t = ℓ' t ∧ x t = x' t) ∧
    (∀ t, t < T → t < T' → γ t = γ' t) := by
  have U := unique (K0 := K 0) (x0 := x 0) H hδ1 E rfl rfl
  have U' := unique (K0 := K 0) (x0 := x 0) H hδ1 E' hK0.symm hx0.symm
  refine ⟨fun t ht ht' => ?_, fun t ht ht' => (U.2 t ht).trans (U'.2 t ht').symm⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := U.1 t ht
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := U'.1 t ht'
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm,
    funext fun i => (a5 i).trans (b5 i).symm, a6.trans b6.symm⟩

/-! ## A family of horizon equilibria -/

section Family
variable {KT LT wT rT γT : ℕ → ℕ → ℝ} {ℓT xT : ℕ → ℕ → I → ℝ} {x0 : I → ℝ}

/-- For `T ≥ t` the horizon-`T` equilibrium at date `t` is the constructed path. -/
theorem eventually_eq (H : Hyp μ m φ A α i0) (hδ1 : δ < 1)
    (E : ∀ T, FiniteEq μ m φ κ A α s δ lam T (KT T) (LT T) (wT T) (rT T) (γT T) (ℓT T) (xT T))
    (hK0 : ∀ T, KT T 0 = K0) (hx0 : ∀ T, xT T 0 = x0) (t T : ℕ) (hT : t ≤ T) :
    KT T t = Kp μ m φ A α s δ K0 t ∧ LT T t = Lp μ m φ A α s δ K0 t ∧
      wT T t = wp μ m φ A α s δ K0 t ∧ rT T t = rp μ m φ A α s δ K0 t ∧
      (∀ i, ℓT T t i = ℓp μ m φ A α s δ K0 t i) ∧ xT T t = xp μ m φ κ A α s δ lam K0 x0 t :=
  (unique H hδ1 (E T) (hK0 T) (hx0 T)).1 t hT

theorem eventually_gamma (H : Hyp μ m φ A α i0) (hδ1 : δ < 1)
    (E : ∀ T, FiniteEq μ m φ κ A α s δ lam T (KT T) (LT T) (wT T) (rT T) (γT T) (ℓT T) (xT T))
    (hK0 : ∀ T, KT T 0 = K0) (hx0 : ∀ T, xT T 0 = x0) (t T : ℕ) (hT : t < T) :
    γT T t = γp μ m φ A α s δ K0 t :=
  (unique H hδ1 (E T) (hK0 T) (hx0 T)).2 t hT

/-- A coordinate that is eventually equal to `c` tends to `c`. -/
theorem tendsto_of_ge {f : ℕ → ℝ} {c : ℝ} (t : ℕ) (h : ∀ T, t ≤ T → f T = c) :
    Tendsto f atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  exact (h T hT).symm

variable (H : Hyp μ m φ A α i0) (hδ1 : δ < 1)
  (E : ∀ T, FiniteEq μ m φ κ A α s δ lam T (KT T) (LT T) (wT T) (rT T) (γT T) (ℓT T) (xT T))
  (hK0 : ∀ T, KT T 0 = K0) (hx0 : ∀ T, xT T 0 = x0)
include H E hK0 hx0

theorem tendsto_K : Tendsto KT atTop (𝓝 (Kp μ m φ A α s δ K0)) :=
  tendsto_pi_nhds.2 fun t => tendsto_of_ge t fun T hT => (eventually_eq H hδ1 E hK0 hx0 t T hT).1

theorem tendsto_L : Tendsto LT atTop (𝓝 (Lp μ m φ A α s δ K0)) :=
  tendsto_pi_nhds.2 fun t => tendsto_of_ge t fun T hT => (eventually_eq H hδ1 E hK0 hx0 t T hT).2.1

theorem tendsto_w : Tendsto wT atTop (𝓝 (wp μ m φ A α s δ K0)) :=
  tendsto_pi_nhds.2 fun t => tendsto_of_ge t fun T hT =>
    (eventually_eq H hδ1 E hK0 hx0 t T hT).2.2.1

theorem tendsto_r : Tendsto rT atTop (𝓝 (rp μ m φ A α s δ K0)) :=
  tendsto_pi_nhds.2 fun t => tendsto_of_ge t fun T hT =>
    (eventually_eq H hδ1 E hK0 hx0 t T hT).2.2.2.1

theorem tendsto_gamma : Tendsto γT atTop (𝓝 (γp μ m φ A α s δ K0)) :=
  tendsto_pi_nhds.2 fun t => tendsto_of_ge (t + 1) fun T hT =>
    eventually_gamma H hδ1 E hK0 hx0 t T hT

theorem tendsto_hours : Tendsto ℓT atTop (𝓝 (ℓp μ m φ A α s δ K0)) :=
  tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun i => tendsto_of_ge t fun T hT =>
    (eventually_eq H hδ1 E hK0 hx0 t T hT).2.2.2.2.1 i

theorem tendsto_shares : Tendsto xT atTop (𝓝 (xp μ m φ κ A α s δ lam K0 x0)) :=
  tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun i => tendsto_of_ge t fun T hT => by
    rw [(eventually_eq H hδ1 E hK0 hx0 t T hT).2.2.2.2.2]

/-- **Horizon-`T` equilibria converge, in the product topology, to the constructed path.** -/
theorem horizon_limit :
    Tendsto KT atTop (𝓝 (Kp μ m φ A α s δ K0)) ∧ Tendsto LT atTop (𝓝 (Lp μ m φ A α s δ K0)) ∧
      Tendsto wT atTop (𝓝 (wp μ m φ A α s δ K0)) ∧
      Tendsto rT atTop (𝓝 (rp μ m φ A α s δ K0)) ∧
      Tendsto γT atTop (𝓝 (γp μ m φ A α s δ K0)) ∧
      Tendsto ℓT atTop (𝓝 (ℓp μ m φ A α s δ K0)) ∧
      Tendsto xT atTop (𝓝 (xp μ m φ κ A α s δ lam K0 x0)) :=
  ⟨tendsto_K H hδ1 E hK0 hx0, tendsto_L H hδ1 E hK0 hx0, tendsto_w H hδ1 E hK0 hx0,
    tendsto_r H hδ1 E hK0 hx0, tendsto_gamma H hδ1 E hK0 hx0, tendsto_hours H hδ1 E hK0 hx0,
    tendsto_shares H hδ1 E hK0 hx0⟩

/-- **Joint limit: horizons and dates both to infinity, with `t ≤ T`.** -/
theorem joint_limit [Nonempty I] (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) {K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (h0 : 0 < K0) (hx : Simplex x0)
    {Tn tn : ℕ → ℕ} (hle : ∀ n, tn n ≤ Tn n) (ht : Tendsto tn atTop atTop) :
    Tendsto (fun n => KT (Tn n) (tn n)) atTop (𝓝 K) ∧
      Tendsto (fun n => LT (Tn n) (tn n)) atTop (𝓝 L) ∧
      Tendsto (fun n => wT (Tn n) (tn n)) atTop (𝓝 w) ∧
      Tendsto (fun n => rT (Tn n) (tn n)) atTop (𝓝 r) ∧
      ∀ i, Tendsto (fun n => xT (Tn n) (tn n) i) atTop (𝓝 (x i)) := by
  obtain ⟨cK, cL, cw, cr, -, cx⟩ := integrated_converge H hs hδ hδ1 hl0 hl1 hκ S h0 hx
  have e := fun n => eventually_eq H hδ1 E hK0 hx0 (tn n) (Tn n) (hle n)
  refine ⟨?_, ?_, ?_, ?_, fun i => ?_⟩
  · exact (cK.comp ht).congr fun n => (e n).1.symm
  · exact (cL.comp ht).congr fun n => (e n).2.1.symm
  · exact (cw.comp ht).congr fun n => (e n).2.2.1.symm
  · exact (cr.comp ht).congr fun n => (e n).2.2.2.1.symm
  · exact ((cx i).comp ht).congr fun n => by
      show xp μ m φ κ A α s δ lam K0 x0 (tn n) i = xT (Tn n) (tn n) i
      rw [(e n).2.2.2.2.2]

/-- **The terminal values of the horizon-`T` equilibrium tend to the stationary state.** -/
theorem diagonal [Nonempty I] (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) {K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (h0 : 0 < K0) (hx : Simplex x0) :
    Tendsto (fun T => KT T T) atTop (𝓝 K) ∧ Tendsto (fun T => LT T T) atTop (𝓝 L) ∧
      Tendsto (fun T => wT T T) atTop (𝓝 w) ∧ Tendsto (fun T => rT T T) atTop (𝓝 r) ∧
      ∀ i, Tendsto (fun T => xT T T i) atTop (𝓝 (x i)) :=
  joint_limit H E hK0 hx0 hs hδ hδ1 hl0 hl1 hκ S h0 hx (Tn := id) (tn := id)
    (fun _ => le_rfl) tendsto_id

/-- **Iterated limit: first `T → ∞` at each date, then `t → ∞`.** -/
theorem iterated_limit [Nonempty I] (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i) {K L w r γ : ℝ} {ℓ x : I → ℝ}
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) (h0 : 0 < K0) (hx : Simplex x0) :
    (∀ t, Tendsto (fun T => KT T t) atTop (𝓝 (Kp μ m φ A α s δ K0 t))) ∧
      Tendsto (Kp μ m φ A α s δ K0) atTop (𝓝 K) ∧
      Tendsto (Lp μ m φ A α s δ K0) atTop (𝓝 L) ∧ Tendsto (wp μ m φ A α s δ K0) atTop (𝓝 w) ∧
      Tendsto (rp μ m φ A α s δ K0) atTop (𝓝 r) ∧ Tendsto (γp μ m φ A α s δ K0) atTop (𝓝 γ) ∧
      ∀ i, Tendsto (fun t => xp μ m φ κ A α s δ lam K0 x0 t i) atTop (𝓝 (x i)) :=
  ⟨tendsto_pi_nhds.1 (tendsto_K H hδ1 E hK0 hx0),
    integrated_converge H hs hδ hδ1 hl0 hl1 hκ S h0 hx⟩

end Family

/-! ## Not uniform in `t` -/

/-- **Uniform convergence in `t` is not implied: a valid family that is filled with zero after
the horizon converges pointwise but stays a fixed distance from the limit.** -/
theorem not_uniform [Nonempty I] (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hκ : ∀ i, 0 < κ i) (h0 : 0 < K0) {x0 : I → ℝ}
    (hx0 : Simplex x0) :
    (∀ T, FiniteEq μ m φ κ A α s δ lam T
      (fun t => if t ≤ T then Kp μ m φ A α s δ K0 t else 0) (Lp μ m φ A α s δ K0)
      (wp μ m φ A α s δ K0) (rp μ m φ A α s δ K0) (γp μ m φ A α s δ K0)
      (ℓp μ m φ A α s δ K0) (xp μ m φ κ A α s δ lam K0 x0)) ∧
    Tendsto (fun T t => if t ≤ T then Kp μ m φ A α s δ K0 t else 0) atTop
      (𝓝 (Kp μ m φ A α s δ K0)) ∧
    ∃ ε > 0, ∀ T, ε ≤ |(if T + 1 ≤ T then Kp μ m φ A α s δ K0 (T + 1) else 0) -
      Kp μ m φ A α s δ K0 (T + 1)| := by
  have E : ∀ T, FiniteEq μ m φ κ A α s δ lam T
      (fun t => if t ≤ T then Kp μ m φ A α s δ K0 t else 0) (Lp μ m φ A α s δ K0)
      (wp μ m φ A α s δ K0) (rp μ m φ A α s δ K0) (γp μ m φ A α s δ K0)
      (ℓp μ m φ A α s δ K0) (xp μ m φ κ A α s δ lam K0 x0) := fun T =>
    congr (path_eq H hs hδ hδ1 hl0 hl1 hκ h0 hx0 T) (fun t ht => by simp [ht])
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl)
  refine ⟨E, tendsto_K H hδ1 E (fun T => by simp; rfl) (fun _ => rfl), ?_⟩
  refine ⟨min K0 (Klo μ φ i0 A α s δ), lt_min h0 (Klo_pos H hs hδ), fun T => ?_⟩
  have hn : ¬ (T + 1 ≤ T) := Nat.not_succ_le_self T
  simp only [hn, ↓reduceIte, zero_sub, abs_neg]
  have hb := (path_bounds H hs hδ hδ1.le h0 (T + 1)).2.1
  exact hb.trans (le_abs_self _)

end HorizonLimit

#print axioms HorizonLimit.restrict
#print axioms HorizonLimit.congr
#print axioms HorizonLimit.consistent
#print axioms HorizonLimit.eventually_eq
#print axioms HorizonLimit.eventually_gamma
#print axioms HorizonLimit.tendsto_of_ge
#print axioms HorizonLimit.tendsto_K
#print axioms HorizonLimit.tendsto_L
#print axioms HorizonLimit.tendsto_w
#print axioms HorizonLimit.tendsto_r
#print axioms HorizonLimit.tendsto_gamma
#print axioms HorizonLimit.tendsto_hours
#print axioms HorizonLimit.tendsto_shares
#print axioms HorizonLimit.horizon_limit
#print axioms HorizonLimit.joint_limit
#print axioms HorizonLimit.diagonal
#print axioms HorizonLimit.iterated_limit
#print axioms HorizonLimit.not_uniform
