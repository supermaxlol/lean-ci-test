/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import ComputationalOwnershipEquilibrium
import ComputeInvestment
import CapacityReplacement
import HardwareObsolescenceShocks
import EndogenousStationaryGE

/-!
# Compute capital transition (Stage 1147)

Stage 1146 derived compute spending at each date, `M_t = θ (1 - αβ) Y_t`, but the dates were
not linked: no compute capital stock carried from one date to the next. This stage adds that
stock. A share `λ` of compute spending buys new hardware at unit price `q` (the hardware price
of Stage 1125), so gross investment in units is endogenous,

`I_t = λ M_t / q = λ θ (1 - αβ) Y_t / q`,

and the rest of spending, `(1 - λ) M_t`, is carried explicitly as the resource cost of running
the stock, to be taken out of goods output in a later stage.

Compute capital `Kc` leaves the stock in three distinct ways, kept separate because Stage 1148's
asset register must reconcile them separately: physical depreciation (wear) at rate `δw t`,
retirement at rate `δr t`, and technological obsolescence at rate `δo t` (Stage 1138 priced
obsolescence losses; here obsolescence also removes units from the serviceable stock). The
total outflow rate is time-varying,

`δc t = δw t + δr t + δo t`,    `Kc (t + 1) = (1 - δc t) Kc t + I_t`.

**Supplied:** the investment share `λ`, the hardware price `q`, the three outflow-rate paths,
the initial stock `Kc0`, and the taste share `θ` of Stage 1146. **Derived:** spending `M_t`
(Stage 1146), investment `I_t`, the resource cost, the three outflows, and the whole path `Kc`.

* `investment_derived`, `investment_pos`: investment is the share `λ` of derived spending at
  price `q`, positive when `λ, θ > 0`.
* `spending_split`: every unit of compute spending is either hardware or resource cost,
  `q I_t + (1 - λ) M_t = M_t`. Nothing is created or lost in the split.
* `outflow_decomposition`, `stock_flow`: the outflow splits exactly into worn, retired and
  obsoleted units, `δc t Kc t = δw t Kc t + δr t Kc t + δo t Kc t`, and the transition is the
  stock-flow identity `Kc (t+1) = Kc t - (worn + retired + obsoleted) + I_t`. This is the
  identity Stage 1148's register reconciles against.
* `kc_nonneg`: the stock never goes negative when the total outflow rate is at most one.
* `kc_explicit`: the path in closed form — surviving initial stock plus each date's investment
  worn down by the outflow rates since it was installed.
* `capital_accounting`: over any horizon, closing stock plus total outflow equals opening
  stock plus total investment. Capital is conserved in the accounting sense.
* `replacement_iff`: the stock is unchanged from one date to the next exactly when investment
  replaces total outflow, `I_t = δc t Kc t` (compare Stage 1073 `replacement_holds`, Stage 1125
  `reserve_keeps`, where investment was given; here it is derived, so the condition is a
  restriction on `λ θ (1 - αβ) Y_t / q` against `δc t Kc t`).
* `kc_converges`: if the total outflow rate settles, `δc t → δ*` with `0 < δ* ≤ 1`, the stock
  converges to `λ θ (1 - αβ) A (Ks)^α / (q δ*)`, where `Ks` is Stage 1131's stationary goods
  capital: goods output settles (Stage 1131 `converges`), so derived investment settles, so
  compute capital settles at investment over outflow. Dates are now linked through both stocks.
* `no_demand_decays` (NEGATIVE): with `θ = 0` there is no spending and no investment at any
  date, the stock is `Kc t = (∏ s < t, (1 - δc s)) Kc0`, and if the outflow rate stays above a
  positive floor it decays geometrically to zero. A compute sector nobody buys from does not
  maintain itself.

**Built on.** Stage 1146 (`M`, `spending_derived`, `spending_pos`, `no_compute_demand`),
Stage 1131 (`Ks`, `converges`), Stage 1130 (`Yp`, `Yp_pos`, `output_one`), Stage 1073
(`CapacityReplacement.K` with given constant investment — here investment is derived and
date-varying and the outflow rate is time-varying, so the path is new), Stage 1125 (hardware
price `q`, wear `δh`), Stage 1138 (obsolescence as a distinct loss channel).

**Status: PARTIAL.** The transition, decomposition, accounting and convergence are proved for
the stated economy, but `λ`, `q` and the outflow-rate paths are supplied, not chosen or priced
inside the economy; goods capital still depreciates fully and utility is log (Stage 1146);
compute is still a consumption good, not an input to goods production; the resource cost
`(1 - λ) M_t` is carried explicitly but not yet taken out of goods output; who owns `Kc`, and
the operator-level register behind the aggregate outflows, are Stage 1148.

**Not claimed.** Any number about a real economy.
-/

namespace ComputeCapitalTransition

open scoped BigOperators
open Finset Filter Topology JointHouseholdSaving

variable {ι : Type*} [Fintype ι] {A α β K0 : ℝ}

/-- Gross investment in compute hardware at date `t`, in units: the share `λ` of derived
compute spending `M_t`, bought at unit price `q`. -/
noncomputable def inv (A α β K0 θ lam q : ℝ) (h : Households ι K0) (t : ℕ) : ℝ :=
  lam * ComputationalOwnershipEquilibrium.M A α β K0 θ h t / q

/-- The resource cost of running compute at date `t`: the share of spending that does not buy
hardware. Carried explicitly; taken out of goods output in a later stage. -/
noncomputable def resourceCost (A α β K0 θ lam : ℝ) (h : Households ι K0) (t : ℕ) : ℝ :=
  (1 - lam) * ComputationalOwnershipEquilibrium.M A α β K0 θ h t

/-- Total outflow rate at date `t`: physical depreciation plus retirement plus obsolescence. -/
def δc (δw δr δo : ℕ → ℝ) (t : ℕ) : ℝ := δw t + δr t + δo t

/-- Compute capital: leaves through wear, retirement and obsolescence at total rate `δc t`,
receives derived investment `I_t`. -/
noncomputable def Kc (A α β K0 θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ)
    (h : Households ι K0) : ℕ → ℝ
  | 0 => Kc0
  | t + 1 => (1 - δc δw δr δo t) * Kc A α β K0 θ lam q Kc0 δw δr δo h t +
      inv A α β K0 θ lam q h t

/-- **Investment is derived from households.** -/
theorem investment_derived (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (θ lam q : ℝ) (h : Households ι K0) (t : ℕ) :
    inv A α β K0 θ lam q h t = lam * (θ * (1 - α * β) * Yp A α β K0 t) / q := by
  unfold inv
  rw [ComputationalOwnershipEquilibrium.spending_derived hA hα hβ hK0]

theorem investment_pos (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1)
    (hK0 : 0 < K0) {θ lam q : ℝ} (hθ : 0 < θ) (hlam : 0 < lam) (hq : 0 < q)
    (h : Households ι K0) (t : ℕ) : 0 < inv A α β K0 θ lam q h t := by
  unfold inv
  exact div_pos (mul_pos hlam
    (ComputationalOwnershipEquilibrium.spending_pos hA hα hβ hαβ hK0 hθ h t)) hq

/-- **Spending splits exactly into hardware and resource cost.** -/
theorem spending_split {q : ℝ} (hq : q ≠ 0) (θ lam : ℝ) (h : Households ι K0) (t : ℕ) :
    q * inv A α β K0 θ lam q h t + resourceCost A α β K0 θ lam h t =
      ComputationalOwnershipEquilibrium.M A α β K0 θ h t := by
  unfold inv resourceCost
  field_simp
  ring

/-- **The outflow splits exactly into worn, retired and obsoleted units.** -/
theorem outflow_decomposition (θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ)
    (h : Households ι K0) (t : ℕ) :
    δc δw δr δo t * Kc A α β K0 θ lam q Kc0 δw δr δo h t =
      δw t * Kc A α β K0 θ lam q Kc0 δw δr δo h t +
        δr t * Kc A α β K0 θ lam q Kc0 δw δr δo h t +
        δo t * Kc A α β K0 θ lam q Kc0 δw δr δo h t := by
  unfold δc; ring

/-- **The stock-flow identity.** Closing stock is opening stock, less worn, retired and
obsoleted units, plus investment. -/
theorem stock_flow (θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ) (h : Households ι K0) (t : ℕ) :
    Kc A α β K0 θ lam q Kc0 δw δr δo h (t + 1) =
      Kc A α β K0 θ lam q Kc0 δw δr δo h t -
        (δw t * Kc A α β K0 θ lam q Kc0 δw δr δo h t +
          δr t * Kc A α β K0 θ lam q Kc0 δw δr δo h t +
          δo t * Kc A α β K0 θ lam q Kc0 δw δr δo h t) +
        inv A α β K0 θ lam q h t := by
  rw [Kc, ← outflow_decomposition]
  ring

/-- **The stock never goes negative.** -/
theorem kc_nonneg (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (hK0 : 0 < K0)
    {θ lam q Kc0 : ℝ} {δw δr δo : ℕ → ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam) (hq : 0 < q)
    (hδ : ∀ t, δc δw δr δo t ≤ 1) (hKc0 : 0 ≤ Kc0) (h : Households ι K0) :
    ∀ t, 0 ≤ Kc A α β K0 θ lam q Kc0 δw δr δo h t := by
  intro t
  induction t with
  | zero => exact hKc0
  | succ n ih =>
    rw [Kc]
    have hM : 0 ≤ ComputationalOwnershipEquilibrium.M A α β K0 θ h n := by
      rw [ComputationalOwnershipEquilibrium.spending_derived hA hα hβ hK0]
      exact mul_nonneg (mul_nonneg hθ (by linarith)) (Yp_pos hA hα hβ hK0 n).le
    have hI : 0 ≤ inv A α β K0 θ lam q h n :=
      div_nonneg (mul_nonneg hlam hM) hq.le
    exact add_nonneg (mul_nonneg (by linarith [hδ n]) ih) hI

/-- **The path in closed form.** Surviving initial stock, plus each date's investment worn
down by the outflow rates since installation. -/
theorem kc_explicit (θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ) (h : Households ι K0) (t : ℕ) :
    Kc A α β K0 θ lam q Kc0 δw δr δo h t =
      (∏ s ∈ Finset.range t, (1 - δc δw δr δo s)) * Kc0 +
        ∑ s ∈ Finset.range t,
          (∏ u ∈ Finset.Ico (s + 1) t, (1 - δc δw δr δo u)) * inv A α β K0 θ lam q h s := by
  induction t with
  | zero => simp [Kc]
  | succ n ih =>
    rw [Kc, ih, Finset.prod_range_succ, Finset.sum_range_succ]
    have hlast : (∏ u ∈ Finset.Ico (n + 1) (n + 1), (1 - δc δw δr δo u)) *
        inv A α β K0 θ lam q h n = inv A α β K0 θ lam q h n := by simp
    rw [hlast]
    have hsum : (∑ s ∈ Finset.range n,
          (∏ u ∈ Finset.Ico (s + 1) (n + 1), (1 - δc δw δr δo u)) *
            inv A α β K0 θ lam q h s) =
        (1 - δc δw δr δo n) * ∑ s ∈ Finset.range n,
          (∏ u ∈ Finset.Ico (s + 1) n, (1 - δc δw δr δo u)) *
            inv A α β K0 θ lam q h s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hs' : s < n := Finset.mem_range.mp hs
      rw [Finset.prod_Ico_succ_top (by omega : s + 1 ≤ n)]
      ring
    rw [hsum]
    ring

/-- **Capital accounting over any horizon.** Closing stock plus total outflow equals opening
stock plus total investment. -/
theorem capital_accounting (θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ)
    (h : Households ι K0) (t : ℕ) :
    Kc A α β K0 θ lam q Kc0 δw δr δo h t +
        ∑ s ∈ Finset.range t, δc δw δr δo s * Kc A α β K0 θ lam q Kc0 δw δr δo h s =
      Kc0 + ∑ s ∈ Finset.range t, inv A α β K0 θ lam q h s := by
  induction t with
  | zero => simp [Kc]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Kc]
    linear_combination ih

/-- **The stock is maintained exactly when investment replaces total outflow.** -/
theorem replacement_iff (θ lam q Kc0 : ℝ) (δw δr δo : ℕ → ℝ) (h : Households ι K0) (t : ℕ) :
    Kc A α β K0 θ lam q Kc0 δw δr δo h (t + 1) = Kc A α β K0 θ lam q Kc0 δw δr δo h t ↔
      inv A α β K0 θ lam q h t = δc δw δr δo t * Kc A α β K0 θ lam q Kc0 δw δr δo h t := by
  rw [Kc]
  constructor <;> intro h' <;> linarith

/-- A linear recursion with coefficients bounded below one in absolute value and vanishing
input vanishes. -/
theorem tendsto_zero_of_recursion {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {r u e : ℕ → ℝ} (hr : ∀ t, 0 ≤ r t ∧ r t ≤ ρ) (hu : Tendsto u atTop (𝓝 0))
    (he : ∀ t, e (t + 1) = r t * e t + u t) : Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε * (1 - ρ) / 2 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu _ hε'
  have hbound : ∀ k, |e (N + k)| ≤ ρ ^ k * |e N| + ε / 2 := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, add_zero]
      exact le_add_of_nonneg_right (by linarith)
    | succ k ih =>
      have hstep : e (N + (k + 1)) = r (N + k) * e (N + k) + u (N + k) := by
        have := he (N + k)
        rwa [show N + k + 1 = N + (k + 1) by omega] at this
      rw [hstep]
      have hu' : |u (N + k)| < ε * (1 - ρ) / 2 := by
        have := hN (N + k) (by omega)
        simpa [dist_eq_norm, Real.norm_eq_abs] using this
      calc |r (N + k) * e (N + k) + u (N + k)|
          ≤ ρ * |e (N + k)| + |u (N + k)| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            · rw [abs_mul, abs_of_nonneg (hr (N + k)).1]
              exact mul_le_mul_of_nonneg_right (hr (N + k)).2 (abs_nonneg _)
        _ ≤ ρ * (ρ ^ k * |e N| + ε / 2) + ε * (1 - ρ) / 2 := by
            gcongr
        _ = ρ ^ (k + 1) * |e N| + ε / 2 := by rw [pow_succ]; ring
  have hpow : Tendsto (fun k : ℕ => ρ ^ k * |e N|) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const |e N|
    simpa using this
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by linarith)
  refine ⟨N + K, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, t = N + k := ⟨t - N, by omega⟩
  subst hk
  have hkK : K ≤ k := by omega
  have h1 : ρ ^ k * |e N| < ε / 2 := by
    have := hK k hkK
    rw [dist_eq_norm, Real.norm_eq_abs, sub_zero] at this
    exact lt_of_abs_lt this
  rw [dist_eq_norm, Real.norm_eq_abs, sub_zero]
  exact lt_of_le_of_lt (hbound k) (by linarith)

/-- **Compute capital converges to its steady state** when the total outflow rate settles.
Goods output settles at Stage 1131's stationary capital, derived investment settles with it,
and compute capital settles at investment over outflow. -/
theorem kc_converges (hA : 0 < A) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hK0 : 0 < K0)
    (θ lam q Kc0 δstar : ℝ) (δw δr δo : ℕ → ℝ) (_hq : q ≠ 0)
    (hδlim : Tendsto (δc δw δr δo) atTop (𝓝 δstar)) (hδ0 : 0 < δstar) (hδ1 : δstar ≤ 1)
    (hδle : ∀ t, δc δw δr δo t ≤ 1) (h : Households ι K0) :
    Tendsto (Kc A α β K0 θ lam q Kc0 δw δr δo h) atTop
      (𝓝 (lam * (θ * (1 - α * β) * (A * EndogenousStationaryGE.Ks A α β ^ α)) / q / δstar)) := by
  set Istar := lam * (θ * (1 - α * β) * (A * EndogenousStationaryGE.Ks A α β ^ α)) / q with hIstar
  set Kstar := Istar / δstar with hKstar
  have hY : Tendsto (Yp A α β K0) atTop
      (𝓝 (A * EndogenousStationaryGE.Ks A α β ^ α)) := by
    have hKp := EndogenousStationaryGE.converges hA hα hα1 hβ hK0
    have hcont : ContinuousAt (fun x : ℝ => A * x ^ α) (EndogenousStationaryGE.Ks A α β) :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _
        (Or.inl (ne_of_gt (EndogenousStationaryGE.Ks_pos hA hα hβ))))
    have := hcont.tendsto.comp hKp
    refine this.congr fun t => ?_
    simp only [Function.comp_apply]
    rw [Yp, output_one]
  have hI : Tendsto (inv A α β K0 θ lam q h) atTop (𝓝 Istar) := by
    have heq : inv A α β K0 θ lam q h =
        fun t => lam * (θ * (1 - α * β) * Yp A α β K0 t) / q :=
      funext fun t => investment_derived hA hα hβ hK0 θ lam q h t
    rw [heq]
    exact ((hY.const_mul (θ * (1 - α * β))).const_mul lam).div_const q
  have hu : Tendsto (fun t => (inv A α β K0 θ lam q h t - Istar) +
      (δstar - δc δw δr δo t) * Kstar) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => inv A α β K0 θ lam q h t - Istar) atTop (𝓝 0) := by
      have := hI.sub_const Istar
      simpa using this
    have h2 : Tendsto (fun t => (δstar - δc δw δr δo t) * Kstar) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := δstar)).sub hδlim).mul_const Kstar
      simpa using this
    simpa using h1.add h2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hδlim (δstar / 2) (by linarith)
  have hρ : ∀ k, 0 ≤ 1 - δc δw δr δo (N + k) ∧ 1 - δc δw δr δo (N + k) ≤ 1 - δstar / 2 := by
    intro k
    have hd := hN (N + k) (by omega)
    rw [dist_eq_norm, Real.norm_eq_abs] at hd
    constructor
    · linarith [hδle (N + k)]
    · have := neg_lt_of_abs_lt hd
      linarith
  have he : ∀ k, (Kc A α β K0 θ lam q Kc0 δw δr δo h (N + (k + 1)) - Kstar) =
      (1 - δc δw δr δo (N + k)) * (Kc A α β K0 θ lam q Kc0 δw δr δo h (N + k) - Kstar) +
        ((inv A α β K0 θ lam q h (N + k) - Istar) +
          (δstar - δc δw δr δo (N + k)) * Kstar) := by
    intro k
    have hstep : Kc A α β K0 θ lam q Kc0 δw δr δo h (N + (k + 1)) =
        (1 - δc δw δr δo (N + k)) * Kc A α β K0 θ lam q Kc0 δw δr δo h (N + k) +
          inv A α β K0 θ lam q h (N + k) := by
      rw [show N + (k + 1) = (N + k) + 1 by omega, Kc]
    rw [hstep, hKstar]
    field_simp
    ring
  have hu' : Tendsto (fun k => (inv A α β K0 θ lam q h (N + k) - Istar) +
      (δstar - δc δw δr δo (N + k)) * Kstar) atTop (𝓝 0) :=
    hu.comp ((tendsto_add_atTop_nat N).congr fun k => add_comm k N)
  have hzero := tendsto_zero_of_recursion (ρ := 1 - δstar / 2)
    (r := fun k => 1 - δc δw δr δo (N + k))
    (u := fun k => (inv A α β K0 θ lam q h (N + k) - Istar) +
      (δstar - δc δw δr δo (N + k)) * Kstar)
    (e := fun k => Kc A α β K0 θ lam q Kc0 δw δr δo h (N + k) - Kstar)
    (by linarith) (by linarith) hρ hu' he
  have hshift : Tendsto (fun t => Kc A α β K0 θ lam q Kc0 δw δr δo h t - Kstar)
      atTop (𝓝 0) := by
    refine (tendsto_add_atTop_iff_nat (f :=
      fun t => Kc A α β K0 θ lam q Kc0 δw δr δo h t - Kstar) N).mp ?_
    exact hzero.congr fun k => by rw [add_comm N k]
  have := hshift.add_const Kstar
  rw [zero_add] at this
  refine this.congr fun t => ?_
  simp [hKstar]

/-- **NEGATIVE: no demand, no investment, geometric decay to zero.** -/
theorem no_demand_decays (hA : 0 < A) (hα : 0 < α) (hβ : 0 < β) (hK0 : 0 < K0)
    (lam q Kc0 d : ℝ) (δw δr δo : ℕ → ℝ) (hd : 0 < d)
    (hδ : ∀ t, d ≤ δc δw δr δo t ∧ δc δw δr δo t ≤ 1) (h : Households ι K0) :
    (∀ t, inv A α β K0 0 lam q h t = 0) ∧
      (∀ t, Kc A α β K0 0 lam q Kc0 δw δr δo h t =
        (∏ s ∈ Finset.range t, (1 - δc δw δr δo s)) * Kc0) ∧
      Tendsto (Kc A α β K0 0 lam q Kc0 δw δr δo h) atTop (𝓝 0) := by
  have hI : ∀ t, inv A α β K0 0 lam q h t = 0 := by
    intro t
    unfold inv
    rw [ComputationalOwnershipEquilibrium.no_compute_demand hA hα hβ hK0 h t]
    simp
  have hK : ∀ t, Kc A α β K0 0 lam q Kc0 δw δr δo h t =
      (∏ s ∈ Finset.range t, (1 - δc δw δr δo s)) * Kc0 := by
    intro t
    induction t with
    | zero => simp [Kc]
    | succ n ih => rw [Kc, ih, hI n, add_zero, Finset.prod_range_succ]; ring
  refine ⟨hI, hK, ?_⟩
  have hbound : ∀ t, |Kc A α β K0 0 lam q Kc0 δw δr δo h t| ≤ (1 - d) ^ t * |Kc0| := by
    intro t
    induction t with
    | zero => simp [Kc]
    | succ n ih =>
      rw [Kc, hI n, add_zero, pow_succ]
      calc |(1 - δc δw δr δo n) * Kc A α β K0 0 lam q Kc0 δw δr δo h n|
          ≤ (1 - d) * |Kc A α β K0 0 lam q Kc0 δw δr δo h n| := by
            rw [abs_mul, abs_of_nonneg (by linarith [(hδ n).2] : (0:ℝ) ≤ 1 - δc δw δr δo n)]
            exact mul_le_mul_of_nonneg_right (by linarith [(hδ n).1]) (abs_nonneg _)
        _ ≤ (1 - d) * ((1 - d) ^ n * |Kc0|) :=
            mul_le_mul_of_nonneg_left ih (by linarith [(hδ n).1, (hδ n).2])
        _ = (1 - d) ^ n * (1 - d) * |Kc0| := by ring
  have hpow : Tendsto (fun t : ℕ => (1 - d) ^ t * |Kc0|) atTop (𝓝 0) := by
    have hd1 : d ≤ 1 := le_trans (hδ 0).1 (hδ 0).2
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0:ℝ) ≤ 1 - d)
      (by linarith : (1:ℝ) - d < 1)).mul_const |Kc0|
    simpa using this
  exact squeeze_zero_norm (fun t => by simpa [Real.norm_eq_abs] using hbound t) hpow

end ComputeCapitalTransition

#print axioms ComputeCapitalTransition.investment_derived
#print axioms ComputeCapitalTransition.investment_pos
#print axioms ComputeCapitalTransition.spending_split
#print axioms ComputeCapitalTransition.outflow_decomposition
#print axioms ComputeCapitalTransition.stock_flow
#print axioms ComputeCapitalTransition.kc_nonneg
#print axioms ComputeCapitalTransition.kc_explicit
#print axioms ComputeCapitalTransition.capital_accounting
#print axioms ComputeCapitalTransition.replacement_iff
#print axioms ComputeCapitalTransition.tendsto_zero_of_recursion
#print axioms ComputeCapitalTransition.kc_converges
#print axioms ComputeCapitalTransition.no_demand_decays
