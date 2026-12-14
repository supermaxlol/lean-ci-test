/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourTransition
import RamseyConverge

/-!
# Convergence to the joint stationary state, and when it fails (Stage 1009)

The transition of Stage 1008: `K_{t+1} = s A K_t^α L_t^(1-α) + (1 - δ) K_t` with
`L_t = Leq K_t` the within-period labour equilibrium, incomes `m i` fixed, `0 < δ ≤ 1`, `s > 0`.
Write `k_s = (s A / δ)^(1/(1-α))`.

**The transition converges.**

* `fixed_iff`: `K > 0` is a rest point exactly when capital per unit of labour `K / Leq K`
  equals `k_s`.
* `exists_fixed`: a rest point `K_f` exists, in `[K_lo, K_hi]` of Stage 1008.
* `crossing`: below `K_f` capital rises, above `K_f` it falls. The map crosses the diagonal once.
  The reason: `K / Leq K` rises strictly in `K` (Stage 1007), and the one-step gap is
  `L k (s A k^(α-1) - δ)`.
* `fixed_unique`: so `K_f` is the only positive rest point.
* `converge`: from every `K_0 > 0`, `K_t → K_f` and `L_t → Leq K_f`. From below both rise, from
  above both fall. This reuses `RamseyConverge.converge_below` and `converge_above`
  (Stage 999), whose hypotheses hold here.
* `converge_solow`: the same, stated with the rest point found by `exists_fixed`.

**The joint stationary state of Stages 974-978 is a rest point for one saving share.** Stages
974-978 have a capital holder (type `h`, mass 1, leisure weight `φ_h`) and wage-only workers
(all other types, `m i = 0`), who supply `L_w = Σ_{i ≠ h} μ_i / (1 + φ_i)`. At the patient
stationary intensity `k* = K*_δ`, `w* = wage(k*)`, `ρ* = (R(k*) - 1) k*`, and Stage 965/966 give
total labour `L* = Lstar(w*, ρ*, φ_h, L_w)`. Let `s* = α β δ / (1 - β(1-δ))`.

* `ks_sstar`: with `s = s*`, `k_s = k*`.
* `sstar_pos`, `sstar_lt_one`: `0 < s* < 1`.
* `Lsup_holder`: supply is the holder's hours plus `L_w`.
* `stationary_fixed`: interior case, `φ_h ρ* L_w ≤ w*` (Stage 978's condition). With the holder's
  income at its stationary value `ρ* L*`, the 1006 equilibrium at `K* = k* L*` is `L*`, and
  `K*` is a rest point of the map with `s = s*`.
* `converge_joint`: so from every `K_0 > 0`, `K_t → K*`, `L_t → L*`, `K_t / L_t → k*`, the wage
  tends to `w*`, and the holder's hours tend to its stationary hours `L* - L_w`.
* `corner_fixed`, `converge_corner`: corner case, `w* ≤ φ_h ρ* L_w`. With the holder's income at
  `ρ* L_w`, the holder does not work, the 1006 equilibrium at `k* L_w` is `L_w`, and the path
  converges to `(k* L_w, L_w)`. This settles the corner that Stage 978 left unsolved.

**Failure conditions.**

* `formula_fails_corner`: if `w* < φ_h ρ* L_w`, the Stage 966 formula `L*` lies strictly below
  `L_w`, and every equilibrium labour level is at least `L_w`. So `L*` is not the equilibrium
  labour at any capital stock.
* `wrong_saving`: if `s ≠ s*`, no rest point has capital intensity `k*`; in particular `K*` is
  not a rest point, and the path converges somewhere else.
* `no_depreciation_diverges`: with `δ = 0`, capital grows without bound from every start.
* `no_saving_collapses`: with `s = 0` and `0 < δ ≤ 1`, capital tends to zero.

Status: **PARTIAL.** Convergence is proved for the constant-share rule with incomes held fixed
along the path, and the joint state of Stages 974-978 is reached exactly when `s = s*`.

**Open.** (1) The holder's income moving with the path, `m_t = (rent(K_t, L_t) - δ) K_t`: then
income depends on `L` inside the period, can be negative when `rent < δ`, and Stage 1006 does
not apply. (2) Saving chosen optimally (the Ramsey problem with chosen labour): Stage 999 is
already partial for fixed labour. (3) Convergence when no type has zero income.
-/

noncomputable section
open scoped BigOperators
open Set Filter Topology

namespace LabourConverge
open LabourChoice LabourAllTypes LabourAggregate FactorPrices LabourEquilibrium LabourCorners
  LabourTransition ModifiedGoldenRule DepreciationGolden
open HolderFixedPoint (Lstar den_pos)

variable {I : Type*} [Fintype I]
variable {μ m φ : I → ℝ} {A α s δ : ℝ} {i0 : I}

/-! ## The transition converges -/

theorem ratio_continuousOn (H : Hyp μ m φ A α i0) :
    ContinuousOn (fun K => K / Leq μ m φ A α K) (Ioi 0) :=
  continuousOn_id.div (Leq_continuousOn H) fun _ hK => (Leq_spec H (Set.mem_Ioi.mp hK)).1.ne'

theorem fixed_iff (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) {K : ℝ} (hK : 0 < K) :
    next μ m φ A α s δ K = K ↔ K / Leq μ m φ A α K = ks A α s δ := by
  have hL := (Leq_spec H hK).1
  have hk : 0 < K / Leq μ m φ A α K := div_pos hK hL
  have g := gap (s := s) (δ := δ) H hK
  constructor
  · intro h
    rw [h, sub_self] at g
    have hψ : psi A α s δ (K / Leq μ m φ A α K) = 0 := by
      rcases mul_eq_zero.mp g.symm with h1 | h1
      · exact absurd h1 (mul_pos hL hk).ne'
      · exact h1
    rcases lt_trichotomy (K / Leq μ m φ A α K) (ks A α s δ) with h2 | h2 | h2
    · exact absurd hψ (psi_pos_of_lt H.hα1 H.hA hs hδ hk h2).ne'
    · exact h2
    · exact absurd hψ (psi_neg_of_gt H.hα1 H.hA hs hδ h2).ne
  · intro h
    rw [h, psi_ks H.hα1 H.hA hs hδ, mul_zero] at g
    linarith

theorem exists_fixed (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) :
    ∃ Kf, Klo μ φ i0 A α s δ ≤ Kf ∧ Kf ≤ Khi μ A α s δ ∧ next μ m φ A α s δ Kf = Kf := by
  have hlo := Klo_pos H hs hδ
  have hab := Klo_le_Khi H hs hδ
  have hhi := Khi_pos H hs hδ
  have hks := ks_pos (α := α) H.hA hs hδ
  have hc : ContinuousOn (fun K => K / Leq μ m φ A α K)
      (Icc (Klo μ φ i0 A α s δ) (Khi μ A α s δ)) :=
    (ratio_continuousOn H).mono fun K hK => lt_of_lt_of_le hlo hK.1
  have h1 : Klo μ φ i0 A α s δ / Leq μ m φ A α (Klo μ φ i0 A α s δ) ≤ ks A α s δ := by
    rw [div_le_iff₀ (Leq_spec H hlo).1]
    exact mul_le_mul_of_nonneg_left (Leq_bounds H hlo).1 hks.le
  have h2 : ks A α s δ ≤ Khi μ A α s δ / Leq μ m φ A α (Khi μ A α s δ) := by
    rw [le_div_iff₀ (Leq_spec H hhi).1]
    exact mul_le_mul_of_nonneg_left (Leq_bounds H hhi).2 hks.le
  obtain ⟨Kf, hKf, hKf2⟩ := intermediate_value_Icc hab hc ⟨h1, h2⟩
  have hKf0 : 0 < Kf := lt_of_lt_of_le hlo hKf.1
  exact ⟨Kf, hKf.1, hKf.2, (fixed_iff H hs hδ hKf0).2 hKf2⟩

theorem crossing (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) {Kf : ℝ} (hKf : 0 < Kf)
    (hfix : next μ m φ A α s δ Kf = Kf) :
    (∀ K, 0 < K → K < Kf → K < next μ m φ A α s δ K) ∧
      (∀ K, Kf < K → next μ m φ A α s δ K < K) := by
  have hr := (fixed_iff H hs hδ hKf).1 hfix
  constructor
  · intro K hK hlt
    have hL := (Leq_spec H hK).1
    have hk : 0 < K / Leq μ m φ A α K := div_pos hK hL
    have h1 := ratio_strictMono H hK hlt
    rw [hr] at h1
    have hψ := psi_pos_of_lt H.hα1 H.hA hs hδ hk h1
    have g := gap (s := s) (δ := δ) H hK
    have := mul_pos (mul_pos hL hk) hψ
    linarith
  · intro K hlt
    have hK : 0 < K := lt_trans hKf hlt
    have hL := (Leq_spec H hK).1
    have hk : 0 < K / Leq μ m φ A α K := div_pos hK hL
    have h1 := ratio_strictMono H hKf hlt
    rw [hr] at h1
    have hψ := psi_neg_of_gt H.hα1 H.hA hs hδ h1
    have g := gap (s := s) (δ := δ) H hK
    have := mul_neg_of_pos_of_neg (mul_pos hL hk) hψ
    linarith

theorem fixed_unique (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) {K₁ K₂ : ℝ}
    (h₁ : 0 < K₁) (h₂ : 0 < K₂) (e₁ : next μ m φ A α s δ K₁ = K₁)
    (e₂ : next μ m φ A α s δ K₂ = K₂) : K₁ = K₂ := by
  obtain ⟨hup, hdown⟩ := crossing H hs hδ h₁ e₁
  rcases lt_trichotomy K₂ K₁ with h | h | h
  · have := hup K₂ h₂ h
    linarith
  · exact h.symm
  · have := hdown K₂ h
    linarith

theorem converge (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {Kf : ℝ}
    (hKf : 0 < Kf) (hfix : next μ m φ A α s δ Kf = Kf) {K₀ : ℝ} (h₀ : 0 < K₀) :
    Tendsto (capPath μ m φ A α s δ K₀) atTop (𝓝 Kf) ∧
      Tendsto (labPath μ m φ A α s δ K₀) atTop (𝓝 (Leq μ m φ A α Kf)) ∧
      (K₀ ≤ Kf → Monotone (capPath μ m φ A α s δ K₀) ∧
        Monotone (labPath μ m φ A α s δ K₀)) ∧
      (Kf ≤ K₀ → Antitone (capPath μ m φ A α s δ K₀) ∧
        Antitone (labPath μ m φ A α s δ K₀)) := by
  obtain ⟨hup, hdown⟩ := crossing H hs hδ hKf hfix
  have hmono : ∀ a b, 0 < a → a ≤ b → next μ m φ A α s δ a ≤ next μ m φ A α s δ b :=
    fun a b ha hab => next_mono H hs.le hδ1 ha hab
  have hcont : ∀ K, 0 < K → ContinuousAt (next μ m φ A α s δ) K :=
    fun K hK => next_continuousAt H hK
  have hstep : ∀ t, capPath μ m φ A α s δ K₀ (t + 1) =
      next μ m φ A α s δ (capPath μ m φ A α s δ K₀ t) := fun t => rfl
  have hpos : ∀ t, 0 < capPath μ m φ A α s δ K₀ t := fun t =>
    (path_bounds H hs hδ hδ1 h₀ t).1
  have hK := RamseyConverge.converge _ Kf _ hKf hfix hmono hup hdown hcont hstep h₀
  refine ⟨hK, (Leq_continuousAt H hKf).tendsto.comp hK, ?_, ?_⟩
  · intro h
    have hm := (RamseyConverge.converge_below _ Kf _ hfix hmono hup hcont hstep h₀ h).1
    exact ⟨hm, fun a b hab => Leq_mono H (hpos a) (hm hab)⟩
  · intro h
    have ha := (RamseyConverge.converge_above _ Kf _ hKf hfix hmono hdown hcont hstep h).1
    exact ⟨ha, fun a b hab => Leq_mono H (hpos b) (ha hab)⟩

/-- **The transition has one rest point and reaches it from every start.** -/
theorem converge_solow (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Kf, 0 < Kf ∧ next μ m φ A α s δ Kf = Kf ∧ Kf / Leq μ m φ A α Kf = ks A α s δ ∧
      (∀ K, 0 < K → next μ m φ A α s δ K = K → K = Kf) ∧
      ∀ K₀, 0 < K₀ → Tendsto (capPath μ m φ A α s δ K₀) atTop (𝓝 Kf) ∧
        Tendsto (labPath μ m φ A α s δ K₀) atTop (𝓝 (Leq μ m φ A α Kf)) := by
  obtain ⟨Kf, h1, -, hfix⟩ := exists_fixed H hs hδ
  have hKf : 0 < Kf := lt_of_lt_of_le (Klo_pos H hs hδ) h1
  refine ⟨Kf, hKf, hfix, (fixed_iff H hs hδ hKf).1 hfix, fun K hK e =>
    fixed_unique H hs hδ hK hKf e hfix, fun K₀ h₀ => ?_⟩
  obtain ⟨a, b, -, -⟩ := converge H hs hδ hδ1 hKf hfix h₀
  exact ⟨a, b⟩

/-! ## The joint stationary state of Stages 974-978 -/

/-- The saving share that reproduces the patient stationary intensity. -/
def sstar (α β δ : ℝ) : ℝ := α * β * δ / (1 - β * (1 - δ))

theorem sstar_pos (hα : 0 < α) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) :
    0 < sstar α β δ :=
  div_pos (by positivity) (D_pos β δ hβ hβ1 hδ.le)

theorem sstar_lt_one (hα1 : α < 1) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) :
    sstar α β δ < 1 := by
  have hD := D_pos β δ hβ hβ1 hδ.le
  unfold sstar
  rw [div_lt_one hD]
  have : 0 < β * δ * (1 - α) := mul_pos (mul_pos hβ hδ) (by linarith)
  nlinarith

theorem ks_sstar {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) :
    ks A α (sstar α β δ) δ = kstar_d α A β δ := by
  have hD := D_pos β δ hβ hβ1 hδ.le
  have hD' : 1 - β * (1 - δ) ≠ 0 := hD.ne'
  have hδ' : δ ≠ 0 := hδ.ne'
  unfold ks sstar kstar_d
  congr 1
  rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero hD' hδ') hD']
  ring

theorem ks_inj (hα1 : α < 1) (hA : 0 < A) (hδ : 0 < δ) {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂)
    (h : ks A α s₁ δ = ks A α s₂ δ) : s₁ = s₂ := by
  have e := congrArg (fun x => x ^ (1 - α)) h
  rw [ks_pow_one_sub hα1 hA h₁ hδ, ks_pow_one_sub hα1 hA h₂ hδ, div_left_inj' hδ.ne',
    mul_left_inj' hA.ne'] at e
  exact e

/-- The wage of Stage 1005 at `(k L, L)` is the wage of Stage 966 at `k`. -/
theorem wage_bridge (A α k L : ℝ) (hk : 0 < k) (hL : 0 < L) :
    wage A α (k * L) L = WageGrant.wage α A k := by
  rw [wage_ratio A α _ _ (mul_pos hk hL) hL, mul_div_assoc, div_self hL.ne', mul_one]
  unfold FactorPrices.wage WageGrant.wage
  rw [Real.one_rpow, mul_one]

/-- The economy of Stages 974-978: one holder `h` with income `mh`, all others wage-only. -/
structure HolderEcon (μ m φ : I → ℝ) (h : I) (φh mh : ℝ) : Prop where
  μh : μ h = 1
  φh_eq : φ h = φh
  mh_eq : m h = mh
  others : ∀ i, i ≠ h → m i = 0

/-- Hours of the wage-only workers. -/
def Lw [DecidableEq I] (μ φ : I → ℝ) (h : I) : ℝ := ∑ i ∈ Finset.univ.erase h, μ i / (1 + φ i)

/-- The stationary objects of Stages 965-966. -/
def wst (α A β δ : ℝ) : ℝ := WageGrant.wage α A (kstar_d α A β δ)

def rst (α A β δ : ℝ) : ℝ := (rgross α A δ (kstar_d α A β δ) - 1) * kstar_d α A β δ

def Lst (α A β δ φh Lw : ℝ) : ℝ := Lstar (wst α A β δ) (rst α A β δ) φh Lw

def Kst (α A β δ φh Lw : ℝ) : ℝ := kstar_d α A β δ * Lst α A β δ φh Lw

theorem Lw_nonneg [DecidableEq I] (H : Hyp μ m φ A α i0) (h : I) : 0 ≤ Lw μ φ h :=
  Finset.sum_nonneg fun i _ => div_nonneg (H.hμ i) (by linarith [H.hφ i])

theorem Lsup_holder [DecidableEq I] {h : I} {φh mh : ℝ} (E : HolderEcon μ m φ h φh mh)
    (hφ : ∀ i, 0 < φ i) {w : ℝ} (hw : 0 < w) : Lsup μ m φ w = lopt w mh φh + Lw μ φ h := by
  have e := Finset.add_sum_erase Finset.univ (fun i => μ i * lopt w (m i) (φ i))
    (Finset.mem_univ h)
  unfold Lsup Lw
  rw [← e, E.μh, E.φh_eq, E.mh_eq, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [E.others i (Finset.ne_of_mem_erase hi), wage_only hw (hφ i)]
  ring

theorem Lst_pos (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hδ0 : 0 ≤ δ) {φh L : ℝ} (hφh : 0 < φh) (hL : 0 ≤ L) : 0 < Lst α A β δ φh L := by
  obtain ⟨hw, hρ, -⟩ := LabourCapitalCRS.stationary α A β δ hα hα1 hA hβ hβ1 hδ0
  have hd := den_pos hw hρ.le hφh
  show 0 < wst α A β δ * ((1 + φh) * L + 1) / ((1 + φh) * wst α A β δ + φh * rst α A β δ)
  have : 0 < (1 + φh) * L + 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + φh) hL]
  exact div_pos (mul_pos hw this) hd

/-- **Interior case: the joint stationary state is a rest point for `s = s*`.** -/
theorem stationary_fixed [DecidableEq I] (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) {h : I} {φh : ℝ}
    (E : HolderEcon μ m φ h φh (rst α A β δ * Lst α A β δ φh (Lw μ φ h)))
    (hin : φh * (rst α A β δ * Lw μ φ h) ≤ wst α A β δ) :
    Lst α A β δ φh (Lw μ φ h) =
        Lsup μ m φ (wage A α (Kst α A β δ φh (Lw μ φ h)) (Lst α A β δ φh (Lw μ φ h))) ∧
      Leq μ m φ A α (Kst α A β δ φh (Lw μ φ h)) = Lst α A β δ φh (Lw μ φ h) ∧
      next μ m φ A α (sstar α β δ) δ (Kst α A β δ φh (Lw μ φ h)) =
        Kst α A β δ φh (Lw μ φ h) := by
  obtain ⟨hw, hρ, -⟩ := LabourCapitalCRS.stationary α A β δ H.hα H.hα1 H.hA hβ hβ1 hδ.le
  have hk := kstar_d_pos α A β δ H.hα H.hA hβ hβ1 hδ.le
  have hφh : 0 < φh := by
    rw [← E.φh_eq]
    exact H.hφ h
  have hL := Lst_pos H.hα H.hα1 H.hA hβ hβ1 hδ.le hφh (Lw_nonneg H h)
  have hK : 0 < Kst α A β δ φh (Lw μ φ h) := mul_pos hk hL
  have hin' : φh * (rst α A β δ * Lst α A β δ φh (Lw μ φ h)) ≤ wst α A β δ :=
    (HolderFixedPoint.interior_iff hw hρ.le hφh).2 hin
  have hm0 : 0 ≤ rst α A β δ * Lst α A β δ φh (Lw μ φ h) := mul_nonneg hρ.le hL.le
  have hfx : Lst α A β δ φh (Lw μ φ h) = Lw μ φ h +
      lstar (WageGrant.wage α A (kstar_d α A β δ)) (rst α A β δ * Lst α A β δ φh (Lw μ φ h)) φh :=
    HolderFixedPoint.fixed hw hρ.le hφh
  have heq : Lst α A β δ φh (Lw μ φ h) =
      Lsup μ m φ (wage A α (Kst α A β δ φh (Lw μ φ h)) (Lst α A β δ φh (Lw μ φ h))) := by
    rw [Kst, wage_bridge A α _ _ hk hL, Lsup_holder E H.hφ hw]
    rw [lopt_interior hw hm0 hφh hin']
    linarith
  have hLeq := (Leq_eq H hK hL heq).symm
  refine ⟨heq, hLeq, ?_⟩
  rw [fixed_iff H (sstar_pos H.hα hβ hβ1 hδ) hδ hK, hLeq, Kst, mul_div_assoc, div_self hL.ne',
    mul_one, ks_sstar (α := α) (A := A) hβ hβ1 hδ]

/-- **Interior case: the transition reaches the joint stationary state of Stages 974-978.** -/
theorem converge_joint [DecidableEq I] (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {h : I} {φh : ℝ}
    (E : HolderEcon μ m φ h φh (rst α A β δ * Lst α A β δ φh (Lw μ φ h)))
    (hin : φh * (rst α A β δ * Lw μ φ h) ≤ wst α A β δ) {K₀ : ℝ} (h₀ : 0 < K₀) :
    Tendsto (capPath μ m φ A α (sstar α β δ) δ K₀) atTop (𝓝 (Kst α A β δ φh (Lw μ φ h))) ∧
      Tendsto (labPath μ m φ A α (sstar α β δ) δ K₀) atTop
        (𝓝 (Lst α A β δ φh (Lw μ φ h))) ∧
      Tendsto (fun t => capPath μ m φ A α (sstar α β δ) δ K₀ t /
        labPath μ m φ A α (sstar α β δ) δ K₀ t) atTop (𝓝 (kstar_d α A β δ)) ∧
      Tendsto (fun t => weq μ m φ A α (capPath μ m φ A α (sstar α β δ) δ K₀ t)) atTop
        (𝓝 (wst α A β δ)) ∧
      Tendsto (fun t => lopt (weq μ m φ A α (capPath μ m φ A α (sstar α β δ) δ K₀ t))
        (rst α A β δ * Lst α A β δ φh (Lw μ φ h)) φh) atTop
        (𝓝 (Lst α A β δ φh (Lw μ φ h) - Lw μ φ h)) := by
  obtain ⟨hw, hρ, -⟩ := LabourCapitalCRS.stationary α A β δ H.hα H.hα1 H.hA hβ hβ1 hδ.le
  have hk := kstar_d_pos α A β δ H.hα H.hA hβ hβ1 hδ.le
  have hφh : 0 < φh := by
    rw [← E.φh_eq]
    exact H.hφ h
  have hL := Lst_pos H.hα H.hα1 H.hA hβ hβ1 hδ.le hφh (Lw_nonneg H h)
  have hK : 0 < Kst α A β δ φh (Lw μ φ h) := mul_pos hk hL
  obtain ⟨-, hLeq, hfix⟩ := stationary_fixed H hβ hβ1 hδ E hin
  obtain ⟨hcap, hlab, -, -⟩ := converge H (sstar_pos H.hα hβ hβ1 hδ) hδ hδ1 hK hfix h₀
  rw [hLeq] at hlab
  have hratio : Tendsto (fun t => capPath μ m φ A α (sstar α β δ) δ K₀ t /
      labPath μ m φ A α (sstar α β δ) δ K₀ t) atTop
      (𝓝 (Kst α A β δ φh (Lw μ φ h) / Lst α A β δ φh (Lw μ φ h))) := hcap.div hlab hL.ne'
  rw [Kst, mul_div_assoc, div_self hL.ne', mul_one] at hratio
  have hwK : weq μ m φ A α (Kst α A β δ φh (Lw μ φ h)) = wst α A β δ := by
    show wage A α (Kst α A β δ φh (Lw μ φ h)) (Leq μ m φ A α (Kst α A β δ φh (Lw μ φ h))) =
      WageGrant.wage α A (kstar_d α A β δ)
    rw [hLeq, Kst, wage_bridge A α _ _ hk hL]
  have hwage : Tendsto (fun t => weq μ m φ A α (capPath μ m φ A α (sstar α β δ) δ K₀ t)) atTop
      (𝓝 (wst α A β δ)) := by
    rw [← hwK]
    exact (weq_continuousAt H hK).tendsto.comp hcap
  refine ⟨hcap, hlab, hratio, hwage, ?_⟩
  have hc : ContinuousAt (fun w => lopt w (rst α A β δ * Lst α A β δ φh (Lw μ φ h)) φh)
      (wst α A β δ) :=
    (lopt_continuousOn _ φh hφh).continuousAt (Ioi_mem_nhds hw)
  have hhours : lopt (wst α A β δ) (rst α A β δ * Lst α A β δ φh (Lw μ φ h)) φh =
      Lst α A β δ φh (Lw μ φ h) - Lw μ φ h := by
    have hw' : 0 < wst α A β δ := hw
    have hin' : φh * (rst α A β δ * Lst α A β δ φh (Lw μ φ h)) ≤ wst α A β δ :=
      (HolderFixedPoint.interior_iff hw hρ.le hφh).2 hin
    have hm0 : 0 ≤ rst α A β δ * Lst α A β δ φh (Lw μ φ h) := mul_nonneg hρ.le hL.le
    rw [lopt_interior hw' hm0 hφh hin']
    have hfx : Lst α A β δ φh (Lw μ φ h) = Lw μ φ h +
        lstar (wst α A β δ) (rst α A β δ * Lst α A β δ φh (Lw μ φ h)) φh :=
      HolderFixedPoint.fixed hw hρ.le hφh
    linarith
  rw [← hhours]
  exact hc.tendsto.comp hwage

/-- **Corner case: the holder does not work, and `(k* L_w, L_w)` is a rest point.** -/
theorem corner_fixed [DecidableEq I] (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) {h : I} {φh : ℝ}
    (E : HolderEcon μ m φ h φh (rst α A β δ * Lw μ φ h)) (hLw : 0 < Lw μ φ h)
    (hc : wst α A β δ ≤ φh * (rst α A β δ * Lw μ φ h)) :
    Leq μ m φ A α (kstar_d α A β δ * Lw μ φ h) = Lw μ φ h ∧
      next μ m φ A α (sstar α β δ) δ (kstar_d α A β δ * Lw μ φ h) =
        kstar_d α A β δ * Lw μ φ h := by
  obtain ⟨hw, hρ, -⟩ := LabourCapitalCRS.stationary α A β δ H.hα H.hα1 H.hA hβ hβ1 hδ.le
  have hk := kstar_d_pos α A β δ H.hα H.hA hβ hβ1 hδ.le
  have hφh : 0 < φh := by
    rw [← E.φh_eq]
    exact H.hφ h
  have hK : 0 < kstar_d α A β δ * Lw μ φ h := mul_pos hk hLw
  have heq : Lw μ φ h = Lsup μ m φ (wage A α (kstar_d α A β δ * Lw μ φ h) (Lw μ φ h)) := by
    rw [wage_bridge A α _ _ hk hLw, Lsup_holder E H.hφ hw]
    rw [lopt_corner hw hφh hc, zero_add]
  have hLeq := (Leq_eq H hK hLw heq).symm
  refine ⟨hLeq, ?_⟩
  rw [fixed_iff H (sstar_pos H.hα hβ hβ1 hδ) hδ hK, hLeq, mul_div_assoc, div_self hLw.ne',
    mul_one, ks_sstar (α := α) (A := A) hβ hβ1 hδ]

theorem converge_corner [DecidableEq I] (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {h : I} {φh : ℝ}
    (E : HolderEcon μ m φ h φh (rst α A β δ * Lw μ φ h)) (hLw : 0 < Lw μ φ h)
    (hc : wst α A β δ ≤ φh * (rst α A β δ * Lw μ φ h)) {K₀ : ℝ} (h₀ : 0 < K₀) :
    Tendsto (capPath μ m φ A α (sstar α β δ) δ K₀) atTop
        (𝓝 (kstar_d α A β δ * Lw μ φ h)) ∧
      Tendsto (labPath μ m φ A α (sstar α β δ) δ K₀) atTop (𝓝 (Lw μ φ h)) := by
  have hk := kstar_d_pos α A β δ H.hα H.hA hβ hβ1 hδ.le
  obtain ⟨hLeq, hfix⟩ := corner_fixed H hβ hβ1 hδ E hLw hc
  obtain ⟨a, b, -, -⟩ :=
    converge H (sstar_pos H.hα hβ hβ1 hδ) hδ hδ1 (mul_pos hk hLw) hfix h₀
  rw [hLeq] at b
  exact ⟨a, b⟩

/-! ## Failure conditions -/

/-- **In the strict corner, the Stage 966 formula is not an equilibrium labour level.** -/
theorem formula_fails_corner [DecidableEq I] (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) {h : I} {φh mh : ℝ} (E : HolderEcon μ m φ h φh mh)
    (hc : wst α A β δ < φh * (rst α A β δ * Lw μ φ h)) :
    Lst α A β δ φh (Lw μ φ h) < Lw μ φ h ∧
      ∀ K, 0 < K → Lst α A β δ φh (Lw μ φ h) < Leq μ m φ A α K := by
  obtain ⟨hw, hρ, -⟩ := LabourCapitalCRS.stationary α A β δ H.hα H.hα1 H.hA hβ hβ1 hδ0
  have hφh : 0 < φh := by
    rw [← E.φh_eq]
    exact H.hφ h
  have hnot : wst α A β δ < φh * (rst α A β δ * Lst α A β δ φh (Lw μ φ h)) := by
    by_contra hh
    have : φh * (rst α A β δ * Lw μ φ h) ≤ wst α A β δ :=
      (HolderFixedPoint.interior_iff (Lw := Lw μ φ h) hw hρ.le hφh).1 (le_of_not_gt hh)
    linarith
  have hneg : lstar (wst α A β δ) (rst α A β δ * Lst α A β δ φh (Lw μ φ h)) φh < 0 := by
    unfold lstar
    exact div_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith) hw)
  have hfix : Lst α A β δ φh (Lw μ φ h) = Lw μ φ h +
      lstar (wst α A β δ) (rst α A β δ * Lst α A β δ φh (Lw μ φ h)) φh :=
    HolderFixedPoint.fixed hw hρ.le hφh
  have hlt : Lst α A β δ φh (Lw μ φ h) < Lw μ φ h := by linarith
  refine ⟨hlt, fun K hK => ?_⟩
  obtain ⟨-, eK⟩ := Leq_spec H hK
  have hwK := weq_pos H hK
  have hs := Lsup_holder E H.hφ hwK
  have hmh : 0 ≤ mh := by
    rw [← E.mh_eq]
    exact H.hm h
  have h0 := (lopt_mem hwK hmh hφh).1
  have : Lw μ φ h ≤ Leq μ m φ A α K := by
    rw [eK]
    show Lw μ φ h ≤ Lsup μ m φ (weq μ m φ A α K)
    linarith
  linarith

/-- **With the wrong saving share, the patient stationary intensity is never reached.** -/
theorem wrong_saving (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (hs : 0 < s)
    (hδ : 0 < δ) (hne : s ≠ sstar α β δ) {K : ℝ} (hK : 0 < K)
    (hfix : next μ m φ A α s δ K = K) : K / Leq μ m φ A α K ≠ kstar_d α A β δ := by
  rw [(fixed_iff H hs hδ hK).1 hfix, ← ks_sstar (α := α) (A := A) hβ hβ1 hδ]
  intro e
  exact hne (ks_inj H.hα1 H.hA hδ hs (sstar_pos H.hα hβ hβ1 hδ) e)

/-- In particular `K*` is not a rest point when `s ≠ s*` (interior case). -/
theorem wrong_saving_stationary [DecidableEq I] (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1) (hs : 0 < s) (hδ : 0 < δ) (hne : s ≠ sstar α β δ) {h : I} {φh : ℝ}
    (E : HolderEcon μ m φ h φh (rst α A β δ * Lst α A β δ φh (Lw μ φ h)))
    (hin : φh * (rst α A β δ * Lw μ φ h) ≤ wst α A β δ) :
    next μ m φ A α s δ (Kst α A β δ φh (Lw μ φ h)) ≠ Kst α A β δ φh (Lw μ φ h) := by
  have hk := kstar_d_pos α A β δ H.hα H.hA hβ hβ1 hδ.le
  have hφh : 0 < φh := by
    rw [← E.φh_eq]
    exact H.hφ h
  have hL := Lst_pos H.hα H.hα1 H.hA hβ hβ1 hδ.le hφh (Lw_nonneg H h)
  have hK : 0 < Kst α A β δ φh (Lw μ φ h) := mul_pos hk hL
  obtain ⟨-, hLeq, -⟩ := stationary_fixed H hβ hβ1 hδ E hin
  intro hfix
  apply wrong_saving H hβ hβ1 hs hδ hne hK hfix
  rw [hLeq, Kst, mul_div_assoc, div_self hL.ne', mul_one]

/-- **Without depreciation, capital grows without bound.** -/
theorem no_depreciation_diverges (H : Hyp μ m φ A α i0) (hs : 0 < s) {K₀ : ℝ} (h₀ : 0 < K₀) :
    Tendsto (capPath μ m φ A α s 0 K₀) atTop atTop := by
  set c := s * output A α K₀ (lo μ φ i0) with hc
  have hc0 : 0 < c := mul_pos hs (output_pos H.hA h₀ (lo_pos H))
  have key : ∀ t : ℕ, K₀ + (t : ℝ) * c ≤ capPath μ m φ A α s 0 K₀ t := by
    intro t
    induction t with
    | zero => simp [capPath]
    | succ t ih =>
      set K := capPath μ m φ A α s 0 K₀ t with hKdef
      have hKK : K₀ ≤ K :=
        le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg t) hc0.le)) ih
      have hK : 0 < K := lt_of_lt_of_le h₀ hKK
      have hY : output A α K₀ (lo μ φ i0) ≤ output A α K (Leq μ m φ A α K) :=
        output_mono H h₀ hKK (lo_pos H) (Leq_bounds H hK).1
      show K₀ + ((t + 1 : ℕ) : ℝ) * c ≤ s * output A α K (Leq μ m φ A α K) + (1 - 0) * K
      have := mul_le_mul_of_nonneg_left hY hs.le
      push_cast
      linarith
  have hlim : Tendsto (fun t : ℕ => K₀ + (t : ℝ) * c) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hc0)
  exact tendsto_atTop_mono key hlim

/-- **Without saving, capital wears away to zero.** -/
theorem no_saving_collapses (hδ : 0 < δ) (hδ1 : δ ≤ 1) (K₀ : ℝ) :
    Tendsto (capPath μ m φ A α 0 δ K₀) atTop (𝓝 0) := by
  have e : ∀ t, capPath μ m φ A α 0 δ K₀ t = (1 - δ) ^ t * K₀ := by
    intro t
    induction t with
    | zero => simp [capPath]
    | succ t ih =>
      show 0 * output A α _ _ + (1 - δ) * capPath μ m φ A α 0 δ K₀ t = _
      rw [ih, pow_succ]
      ring
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - δ)
    (by linarith : 1 - δ < 1)).mul_const K₀
  rw [zero_mul] at h
  exact h.congr fun t => (e t).symm

end LabourConverge

#print axioms LabourConverge.ratio_continuousOn
#print axioms LabourConverge.fixed_iff
#print axioms LabourConverge.exists_fixed
#print axioms LabourConverge.crossing
#print axioms LabourConverge.fixed_unique
#print axioms LabourConverge.converge
#print axioms LabourConverge.converge_solow
#print axioms LabourConverge.sstar_pos
#print axioms LabourConverge.sstar_lt_one
#print axioms LabourConverge.ks_sstar
#print axioms LabourConverge.ks_inj
#print axioms LabourConverge.wage_bridge
#print axioms LabourConverge.Lw_nonneg
#print axioms LabourConverge.Lsup_holder
#print axioms LabourConverge.Lst_pos
#print axioms LabourConverge.stationary_fixed
#print axioms LabourConverge.converge_joint
#print axioms LabourConverge.corner_fixed
#print axioms LabourConverge.converge_corner
#print axioms LabourConverge.formula_fails_corner
#print axioms LabourConverge.wrong_saving
#print axioms LabourConverge.wrong_saving_stationary
#print axioms LabourConverge.no_depreciation_diverges
#print axioms LabourConverge.no_saving_collapses
