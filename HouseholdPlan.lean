/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import HouseholdState
import RamseyDecentral

/-!
# Household optimisation with depreciation and labour (Stage 1011)

One household faces given prices: a gross return `R_t` on holdings and a wage `w_t > 0`. With
depreciation `δ` and rent `r_t` the gross return is `R_t = 1 - δ + r_t` (`grossReturn`). A plan
is a path of holdings `a_t` (with `a_0` given) and hours `ℓ_t ∈ [0, 1)`. Consumption is

  `c_t = R_t a_t + w_t ℓ_t - a_{t+1}`,

Stage 1002's `hcons` with labour income `w_t ℓ_t`. Period utility is
`log c_t + φ log (1 - ℓ_t)` with `φ > 0`, and the household discounts by `β > 0`. Under the
no-borrowing limit holdings stay nonnegative, `a_t ≥ 0`.

**Within the date: hours are Stage 1003's `lopt`.** Write `Intra(w, φ, c, ℓ)` for the
conditions `w (1 - ℓ) ≤ φ c`, with equality when `ℓ > 0`.

* `lopt_intra`: `lopt w m φ` meets them with `c = m + w lopt`.
* `intra_lopt`, `intra_iff_lopt`: hours `ℓ ≥ 0` meet them exactly when `ℓ = lopt w m φ`.
* `intra_plan_iff`: in a plan, at a date where the net non-labour resources
  `m_t = R_t a_t - a_{t+1}` are nonnegative, the conditions say `ℓ_t = lopt(w_t, m_t, φ)`.
* `state_hours_intra`: the hours of a household type in a valid Stage 1010 state meet them.

**Across dates: Euler conditions are sufficient.** Let a candidate plan meet `Intra` at every
date, the constrained Euler condition `β R_{t+1} c_t ≤ c_{t+1}` at every date, with equality
whenever `a_{t+1} > 0`.

* `period_gap`: at one date, the utility gain of any other plan is at most
  `(R_t (a'_t - a_t) - (a'_{t+1} - a_{t+1})) / c_t`. The hours term drops out by `Intra`.
* `gain_bound`, `le_tail`: summed to date `T`, the gain of any no-borrowing plan with the same
  `a_0` is at most `β^T a_{T+1} / c_T`.
* `optimal`: with transversality `β^T a_{T+1} / c_T → 0`, the candidate is optimal among all
  no-borrowing plans whose utility sums converge.
* `optimal_unconstrained`: the same when the Euler equation holds with equality at every date.
* `zero_saving_optimal`: a candidate that never carries holdings forward (the limit binds at
  every date) is optimal at every horizon, with no transversality condition.
* `wage_earner_optimal`: with constant `R`, `w`, `a_0 = 0` and `β R ≤ 1`, holding nothing and
  working `1 / (1 + φ)` at every date is optimal at every horizon. When `β R < 1` the household
  would like to borrow against its wages, so this is the corner where the limit binds.

**Across dates: the Euler conditions are necessary against one-date reallocations.**

* `euler_local`: let moving `ε` of consumption from date `t` into holdings at `t + 1`, which
  changes `c_t` to `c_t - ε` and `c_{t+1}` to `c_{t+1} + R ε`, never raise
  `log c_t + β log c_{t+1}` for any `ε ≥ -a_{t+1}` that keeps both positive. If `R > 0` then
  `β R c_t ≤ c_{t+1}`, with equality when `a_{t+1} > 0`.
  `frac_down` is an algebra step of its proof.
* `shift_sum`, `finite_optimal_euler`: so a plan that is optimal at horizon `T` among
  no-borrowing plans with the same hours meets the constrained Euler condition at every date
  `t` with `t + 1 ≤ T`.

Log utility enters through `log x - log y ≤ (x - y) / y` only. The argument is Stage 1002's
`household_gain_bound` with an hours term and Stage 907's slackness step added.

Status: **PARTIAL.** Sufficiency is proved for the joint hours and saving problem, with and
without the no-borrowing limit. Necessity is proved at finite horizons and for the saving
margin only.

**Not claimed here.** Existence of a plan meeting the conditions at general prices (outside the
constant-price wage-earner case). Necessity of the Euler condition or of transversality in the
infinite-horizon problem. That the prices come from market clearing: here `R_t` and `w_t` are
given. Utility other than log.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace HouseholdPlan
open LabourChoice LabourAllTypes

/-- Gross return on holdings: undepreciated capital plus the rent. -/
def grossReturn (δ r : ℝ) : ℝ := 1 - δ + r

theorem grossReturn_one (α A δ K : ℝ) :
    grossReturn δ (FactorPrices.rent A α K 1) = DepreciationGolden.rgross α A δ K := by
  unfold grossReturn DepreciationGolden.rgross
  rw [HouseholdState.rent_one]

/-- Consumption under the plan `(a, ℓ)`: Stage 1002's `hcons` with labour income `w ℓ`. -/
def cons (R w ℓ a : ℕ → ℝ) (t : ℕ) : ℝ := RamseyDecentral.hcons R (fun s => w s * ℓ s) a t

theorem cons_eq (R w ℓ a : ℕ → ℝ) (t : ℕ) :
    cons R w ℓ a t = R t * a t + w t * ℓ t - a (t + 1) := rfl

/-- Utility at one date. -/
def period (φ : ℝ) (R w ℓ a : ℕ → ℝ) (t : ℕ) : ℝ :=
  Real.log (cons R w ℓ a t) + φ * Real.log (1 - ℓ t)

/-! ## Within the date -/

/-- Optimality conditions for hours at one date. -/
def Intra (w φ c ℓ : ℝ) : Prop := w * (1 - ℓ) ≤ φ * c ∧ (0 < ℓ → w * (1 - ℓ) = φ * c)

theorem lopt_intra {w m φ : ℝ} (hw : 0 < w) (hm : 0 ≤ m) (hφ : 0 < φ) :
    Intra w φ (m + w * lopt w m φ) (lopt w m φ) := by
  rcases le_or_gt (φ * m) w with hint | hc
  · rw [lopt_interior hw hm hφ hint]
    have h := LabourChoice.foc (m := m) hw hφ
    exact ⟨h.le, fun _ => h⟩
  · rw [lopt_corner hw hφ hc.le]
    refine ⟨?_, fun h => absurd h (lt_irrefl 0)⟩
    rw [sub_zero, mul_one, mul_zero, add_zero]
    exact hc.le

theorem intra_lopt {w m φ ℓ : ℝ} (hw : 0 < w) (hφ : 0 < φ) (hℓ : 0 ≤ ℓ)
    (h : Intra w φ (m + w * ℓ) ℓ) : ℓ = lopt w m φ := by
  rcases hℓ.lt_or_eq with hpos | hzero
  · have e := h.2 hpos
    have hd : 0 < (1 + φ) * w := mul_pos (by linarith) hw
    have hl : ℓ = lstar w m φ := by
      unfold lstar
      rw [eq_div_iff hd.ne']
      linear_combination -e
    unfold lopt
    rw [← hl]
    exact (max_eq_right hpos.le).symm
  · have h1 := h.1
    rw [← hzero, sub_zero, mul_one, mul_zero, add_zero] at h1
    rw [← hzero]
    exact (lopt_corner hw hφ h1).symm

theorem intra_iff_lopt {w m φ ℓ : ℝ} (hw : 0 < w) (hm : 0 ≤ m) (hφ : 0 < φ) (hℓ : 0 ≤ ℓ) :
    Intra w φ (m + w * ℓ) ℓ ↔ ℓ = lopt w m φ := by
  constructor
  · exact intra_lopt hw hφ hℓ
  · rintro rfl
    exact lopt_intra hw hm hφ

/-- **In a plan, the hours condition says `ℓ_t = lopt(w_t, R_t a_t - a_{t+1}, φ)`.** -/
theorem intra_plan_iff (φ : ℝ) (R w ℓ a : ℕ → ℝ) (t : ℕ) (hw : 0 < w t) (hφ : 0 < φ)
    (hm : 0 ≤ R t * a t - a (t + 1)) (hℓ : 0 ≤ ℓ t) :
    Intra (w t) φ (cons R w ℓ a t) (ℓ t) ↔ ℓ t = lopt (w t) (R t * a t - a (t + 1)) φ := by
  have e : cons R w ℓ a t = (R t * a t - a (t + 1)) + w t * ℓ t := by
    rw [cons_eq]
    ring
  rw [e]
  exact intra_iff_lopt hw hm hφ hℓ

/-- **The hours of a Stage 1010 household type meet the hours condition.** -/
theorem state_hours_intra {I : Type*} [Fintype I] (α A L : ℝ) (E : HouseholdState.Economy I)
    (hE : E.Valid) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hL : 0 < L) (i : I) :
    Intra (FactorPrices.wage A α E.K L) (E.hh i).phi
      (HouseholdState.income α A L E i +
        FactorPrices.wage A α E.K L * HouseholdState.hours α A L E i)
      (HouseholdState.hours α A L E i) :=
  lopt_intra (HouseholdState.prices_pos α A L E hE hα hα1 hA hL).1
    (HouseholdState.income_nonneg α A L E hE hα hα1 hA hL i) (hE.hh_valid i).phi_pos

/-! ## Across dates: sufficiency -/

/-- **One date.** The hours term drops out by the hours condition. -/
theorem period_gap (φ : ℝ) (R w ℓ a ℓ' a' : ℕ → ℝ) (t : ℕ) (hφ : 0 ≤ φ)
    (hc : 0 < cons R w ℓ a t) (hc' : 0 < cons R w ℓ' a' t) (hℓ0 : 0 ≤ ℓ t) (hℓ1 : ℓ t < 1)
    (hℓ'0 : 0 ≤ ℓ' t) (hℓ'1 : ℓ' t < 1) (hin : Intra (w t) φ (cons R w ℓ a t) (ℓ t)) :
    period φ R w ℓ' a' t - period φ R w ℓ a t ≤
      (R t * (a' t - a t) - (a' (t + 1) - a (t + 1))) / cons R w ℓ a t := by
  unfold period
  have hx : 0 < 1 - ℓ t := by linarith
  have h1 := log_diff_le _ _ hc' hc
  have h2 := mul_le_mul_of_nonneg_left (log_diff_le (1 - ℓ' t) (1 - ℓ t) (by linarith) hx) hφ
  have hdc : cons R w ℓ' a' t - cons R w ℓ a t =
      R t * (a' t - a t) + w t * (ℓ' t - ℓ t) - (a' (t + 1) - a (t + 1)) := by
    rw [cons_eq, cons_eq]
    ring
  have hkey : (ℓ' t - ℓ t) * (w t * (1 - ℓ t) - φ * cons R w ℓ a t) ≤ 0 := by
    rcases hℓ0.lt_or_eq with hp | hz
    · rw [hin.2 hp, sub_self, mul_zero]
    · have hi := hin.1
      rw [← hz] at hi ⊢
      rw [sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hℓ'0 (by linarith)
  have hfrac : (ℓ' t - ℓ t) * (w t * (1 - ℓ t) - φ * cons R w ℓ a t) /
      (cons R w ℓ a t * (1 - ℓ t)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hkey (mul_pos hc hx).le
  have e : (cons R w ℓ' a' t - cons R w ℓ a t) / cons R w ℓ a t +
      φ * (((1 - ℓ' t) - (1 - ℓ t)) / (1 - ℓ t)) =
      (R t * (a' t - a t) - (a' (t + 1) - a (t + 1))) / cons R w ℓ a t +
        (ℓ' t - ℓ t) * (w t * (1 - ℓ t) - φ * cons R w ℓ a t) /
          (cons R w ℓ a t * (1 - ℓ t)) := by
    rw [hdc]
    have := hc.ne'
    have := hx.ne'
    field_simp
    ring
  linarith

/-- **Finite horizon.** -/
theorem gain_bound (β φ : ℝ) (R w ℓ a ℓ' a' : ℕ → ℝ) (hβ : 0 < β) (hφ : 0 ≤ φ)
    (h0 : a' 0 = a 0) (ha' : ∀ t, 0 ≤ a' t) (ha : ∀ t, 0 ≤ a t)
    (hℓ : ∀ t, 0 ≤ ℓ t ∧ ℓ t < 1) (hℓ' : ∀ t, 0 ≤ ℓ' t ∧ ℓ' t < 1)
    (hc : ∀ t, 0 < cons R w ℓ a t) (hc' : ∀ t, 0 < cons R w ℓ' a' t)
    (hin : ∀ t, Intra (w t) φ (cons R w ℓ a t) (ℓ t))
    (heu : ∀ t, β * R (t + 1) * cons R w ℓ a t ≤ cons R w ℓ a (t + 1))
    (hslack : ∀ t, 0 < a (t + 1) → cons R w ℓ a (t + 1) = β * R (t + 1) * cons R w ℓ a t)
    (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * (period φ R w ℓ' a' t - period φ R w ℓ a t) ≤
      -(β ^ T * (a' (T + 1) - a (T + 1)) / cons R w ℓ a T) := by
  have gap := fun t => period_gap φ R w ℓ a ℓ' a' t hφ (hc t) (hc' t) (hℓ t).1 (hℓ t).2
    (hℓ' t).1 (hℓ' t).2 (hin t)
  induction T with
  | zero =>
    have g := gap 0
    rw [h0, sub_self, mul_zero, zero_sub, neg_div] at g
    simpa using g
  | succ T ih =>
    rw [sum_range_succ]
    have hc0 := hc T
    have hc1 := hc (T + 1)
    have hbp : 0 < β ^ T := pow_pos hβ T
    have g := mul_le_mul_of_nonneg_left (gap (T + 1)) (pow_pos hβ (T + 1)).le
    have hsign : (a' (T + 1) - a (T + 1)) *
        (β * R (T + 1) * cons R w ℓ a T - cons R w ℓ a (T + 1)) ≤ 0 := by
      rcases (ha (T + 1)).lt_or_eq with hp | hz
      · rw [hslack T hp, sub_self, mul_zero]
      · rw [← hz, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (ha' (T + 1)) (sub_nonpos.2 (heu T))
    have hneg : β ^ T * ((a' (T + 1) - a (T + 1)) *
        (β * R (T + 1) * cons R w ℓ a T - cons R w ℓ a (T + 1))) /
          (cons R w ℓ a T * cons R w ℓ a (T + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hbp.le hsign)
        (mul_pos hc0 hc1).le
    have e : -(β ^ T * (a' (T + 1) - a (T + 1)) / cons R w ℓ a T) +
        β ^ (T + 1) * ((R (T + 1) * (a' (T + 1) - a (T + 1)) -
          (a' (T + 1 + 1) - a (T + 1 + 1))) / cons R w ℓ a (T + 1)) =
        β ^ T * ((a' (T + 1) - a (T + 1)) *
          (β * R (T + 1) * cons R w ℓ a T - cons R w ℓ a (T + 1))) /
            (cons R w ℓ a T * cons R w ℓ a (T + 1)) -
          β ^ (T + 1) * (a' (T + 1 + 1) - a (T + 1 + 1)) / cons R w ℓ a (T + 1) := by
      have := hc0.ne'
      have := hc1.ne'
      field_simp
      ring
    linarith

theorem le_tail (β φ : ℝ) (R w ℓ a ℓ' a' : ℕ → ℝ) (hβ : 0 < β) (hφ : 0 ≤ φ)
    (h0 : a' 0 = a 0) (ha' : ∀ t, 0 ≤ a' t) (ha : ∀ t, 0 ≤ a t)
    (hℓ : ∀ t, 0 ≤ ℓ t ∧ ℓ t < 1) (hℓ' : ∀ t, 0 ≤ ℓ' t ∧ ℓ' t < 1)
    (hc : ∀ t, 0 < cons R w ℓ a t) (hc' : ∀ t, 0 < cons R w ℓ' a' t)
    (hin : ∀ t, Intra (w t) φ (cons R w ℓ a t) (ℓ t))
    (heu : ∀ t, β * R (t + 1) * cons R w ℓ a t ≤ cons R w ℓ a (t + 1))
    (hslack : ∀ t, 0 < a (t + 1) → cons R w ℓ a (t + 1) = β * R (t + 1) * cons R w ℓ a t)
    (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * (period φ R w ℓ' a' t - period φ R w ℓ a t) ≤
      β ^ T * a (T + 1) / cons R w ℓ a T := by
  have hg := gain_bound β φ R w ℓ a ℓ' a' hβ hφ h0 ha' ha hℓ hℓ' hc hc' hin heu hslack T
  have hpos : 0 ≤ β ^ T * a' (T + 1) / cons R w ℓ a T :=
    div_nonneg (mul_nonneg (pow_nonneg hβ.le _) (ha' _)) (hc T).le
  have e : -(β ^ T * (a' (T + 1) - a (T + 1)) / cons R w ℓ a T) =
      β ^ T * a (T + 1) / cons R w ℓ a T - β ^ T * a' (T + 1) / cons R w ℓ a T := by ring
  linarith

/-- **Infinite horizon: hours condition, constrained Euler and transversality suffice.** -/
theorem optimal (β φ : ℝ) (R w ℓ a ℓ' a' : ℕ → ℝ) (hβ : 0 < β) (hφ : 0 ≤ φ)
    (h0 : a' 0 = a 0) (ha' : ∀ t, 0 ≤ a' t) (ha : ∀ t, 0 ≤ a t)
    (hℓ : ∀ t, 0 ≤ ℓ t ∧ ℓ t < 1) (hℓ' : ∀ t, 0 ≤ ℓ' t ∧ ℓ' t < 1)
    (hc : ∀ t, 0 < cons R w ℓ a t) (hc' : ∀ t, 0 < cons R w ℓ' a' t)
    (hin : ∀ t, Intra (w t) φ (cons R w ℓ a t) (ℓ t))
    (heu : ∀ t, β * R (t + 1) * cons R w ℓ a t ≤ cons R w ℓ a (t + 1))
    (hslack : ∀ t, 0 < a (t + 1) → cons R w ℓ a (t + 1) = β * R (t + 1) * cons R w ℓ a t)
    (htvc : Tendsto (fun T : ℕ => β ^ T * a (T + 1) / cons R w ℓ a T) atTop (𝓝 0))
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * period φ R w ℓ a t) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * period φ R w ℓ' a' t) atTop (𝓝 U')) :
    U' ≤ U := by
  have hD : Tendsto (fun T : ℕ => ∑ t ∈ range (T + 1), β ^ t *
      (period φ R w ℓ' a' t - period φ R w ℓ a t)) atTop (𝓝 (U' - U)) := by
    have h := (hU'.comp (tendsto_add_atTop_nat 1)).sub (hU.comp (tendsto_add_atTop_nat 1))
    refine h.congr (fun T => ?_)
    simp only [Function.comp, ← sum_sub_distrib, mul_sub]
  have := le_of_tendsto_of_tendsto' hD htvc
    (fun T => le_tail β φ R w ℓ a ℓ' a' hβ hφ h0 ha' ha hℓ hℓ' hc hc' hin heu hslack T)
  linarith

/-- **Unconstrained case: the Euler equation holds with equality at every date.** -/
theorem optimal_unconstrained (β φ : ℝ) (R w ℓ a ℓ' a' : ℕ → ℝ) (hβ : 0 < β) (hφ : 0 ≤ φ)
    (h0 : a' 0 = a 0) (ha' : ∀ t, 0 ≤ a' t) (ha : ∀ t, 0 ≤ a t)
    (hℓ : ∀ t, 0 ≤ ℓ t ∧ ℓ t < 1) (hℓ' : ∀ t, 0 ≤ ℓ' t ∧ ℓ' t < 1)
    (hc : ∀ t, 0 < cons R w ℓ a t) (hc' : ∀ t, 0 < cons R w ℓ' a' t)
    (hin : ∀ t, Intra (w t) φ (cons R w ℓ a t) (ℓ t))
    (heq : ∀ t, cons R w ℓ a (t + 1) = β * R (t + 1) * cons R w ℓ a t)
    (htvc : Tendsto (fun T : ℕ => β ^ T * a (T + 1) / cons R w ℓ a T) atTop (𝓝 0))
    (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * period φ R w ℓ a t) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * period φ R w ℓ' a' t) atTop (𝓝 U')) :
    U' ≤ U :=
  optimal β φ R w ℓ a ℓ' a' hβ hφ h0 ha' ha hℓ hℓ' hc hc' hin (fun t => (heq t).ge)
    (fun t _ => heq t) htvc U U' hU hU'

/-- **The limit binds at every date: no transversality condition is needed.** -/
theorem zero_saving_optimal (β φ : ℝ) (R w ℓ a ℓ' a' : ℕ → ℝ) (hβ : 0 < β) (hφ : 0 ≤ φ)
    (h0 : a' 0 = a 0) (ha' : ∀ t, 0 ≤ a' t) (ha0 : 0 ≤ a 0) (hz : ∀ t, a (t + 1) = 0)
    (hℓ : ∀ t, 0 ≤ ℓ t ∧ ℓ t < 1) (hℓ' : ∀ t, 0 ≤ ℓ' t ∧ ℓ' t < 1)
    (hc : ∀ t, 0 < cons R w ℓ a t) (hc' : ∀ t, 0 < cons R w ℓ' a' t)
    (hin : ∀ t, Intra (w t) φ (cons R w ℓ a t) (ℓ t))
    (heu : ∀ t, β * R (t + 1) * cons R w ℓ a t ≤ cons R w ℓ a (t + 1)) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * period φ R w ℓ' a' t ≤
      ∑ t ∈ range (T + 1), β ^ t * period φ R w ℓ a t := by
  have ha : ∀ t, 0 ≤ a t := fun t => by
    cases t with
    | zero => exact ha0
    | succ t => rw [hz t]
  have hslack : ∀ t, 0 < a (t + 1) → cons R w ℓ a (t + 1) = β * R (t + 1) * cons R w ℓ a t :=
    fun t h => by rw [hz t] at h; exact absurd h (lt_irrefl 0)
  have h := le_tail β φ R w ℓ a ℓ' a' hβ hφ h0 ha' ha hℓ hℓ' hc hc' hin heu hslack T
  rw [hz T, mul_zero, zero_div] at h
  have e : ∑ t ∈ range (T + 1), β ^ t * period φ R w ℓ' a' t -
      ∑ t ∈ range (T + 1), β ^ t * period φ R w ℓ a t =
      ∑ t ∈ range (T + 1), β ^ t * (period φ R w ℓ' a' t - period φ R w ℓ a t) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun t _ => by ring)
  linarith

/-- **A wage earner with no holdings.** Constant prices, `β R ≤ 1`: holding nothing and
working `1 / (1 + φ)` is optimal at every horizon among no-borrowing plans. -/
theorem wage_earner_optimal (β φ R w : ℝ) (ℓ' a' : ℕ → ℝ) (hβ : 0 < β) (hφ : 0 < φ)
    (hw : 0 < w) (hβR : β * R ≤ 1) (h0 : a' 0 = 0) (ha' : ∀ t, 0 ≤ a' t)
    (hℓ' : ∀ t, 0 ≤ ℓ' t ∧ ℓ' t < 1)
    (hc' : ∀ t, 0 < cons (fun _ => R) (fun _ => w) ℓ' a' t) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * period φ (fun _ => R) (fun _ => w) ℓ' a' t ≤
      ∑ t ∈ range (T + 1), β ^ t * (Real.log (w / (1 + φ)) + φ * Real.log (φ / (1 + φ))) := by
  have h1φ : 0 < 1 + φ := by linarith
  have hcons : ∀ t, cons (fun _ => R) (fun _ => w) (fun _ => 1 / (1 + φ)) (fun _ => 0) t =
      w / (1 + φ) := fun t => by
    rw [cons_eq]
    field_simp
    ring
  have hcp : 0 < w / (1 + φ) := div_pos hw h1φ
  have hℓ : ∀ t : ℕ, 0 ≤ (fun _ : ℕ => 1 / (1 + φ)) t ∧ (fun _ : ℕ => 1 / (1 + φ)) t < 1 :=
    fun _ => ⟨(one_div_pos.2 h1φ).le, (div_lt_one h1φ).2 (by linarith)⟩
  have hfoc : w * (1 - 1 / (1 + φ)) = φ * (w / (1 + φ)) := by
    field_simp
    ring
  have h := zero_saving_optimal β φ (fun _ => R) (fun _ => w) (fun _ => 1 / (1 + φ))
    (fun _ => 0) ℓ' a' hβ hφ.le h0 ha' le_rfl (fun _ => rfl) hℓ hℓ'
    (fun t => by rw [hcons]; exact hcp) hc'
    (fun t => by rw [hcons]; exact ⟨hfoc.le, fun _ => hfoc⟩)
    (fun t => by
      rw [hcons, hcons]
      nlinarith [mul_le_mul_of_nonneg_right hβR hcp.le]) T
  have hp : ∀ t, period φ (fun _ => R) (fun _ => w) (fun _ => 1 / (1 + φ)) (fun _ => 0) t =
      Real.log (w / (1 + φ)) + φ * Real.log (φ / (1 + φ)) := fun t => by
    unfold period
    rw [hcons]
    congr 3
    field_simp
    ring
  simpa only [hp] using h

/-! ## Across dates: necessity against one-date reallocations -/

/-- Algebra for the downward reallocation in `euler_local`. -/
theorem frac_down (c c' β R η : ℝ) (h1 : c + η ≠ 0) (h2 : c' - R * η ≠ 0) :
    (c - (c + η)) / (c + η) + β * ((c' - (c' - R * η)) / (c' - R * η)) =
      -(η * ((c' - R * η) - β * R * (c + η))) / ((c + η) * (c' - R * η)) := by
  generalize hy : c' - R * η = y at *
  have hc' : c' = y + R * η := by linarith
  subst hc'
  field_simp
  ring

/-- **Two-date Euler test.** -/
theorem euler_local (β R b c c' : ℝ) (hβ : 0 < β) (hR : 0 < R) (hc : 0 < c) (hc' : 0 < c')
    (hb : 0 ≤ b)
    (hloc : ∀ ε, -b ≤ ε → ε < c → 0 < c' + R * ε →
      Real.log (c - ε) + β * Real.log (c' + R * ε) ≤ Real.log c + β * Real.log c') :
    β * R * c ≤ c' ∧ (0 < b → c' = β * R * c) := by
  have hβR : 0 < β * R := mul_pos hβ hR
  have hup : β * R * c ≤ c' := by
    by_contra hne
    have hD : 0 < β * R * c - c' := by linarith [not_le.1 hne]
    have hden : 0 < 2 * R * (β + 1) := by positivity
    set ε := (β * R * c - c') / (2 * R * (β + 1)) with hε
    have hεpos : 0 < ε := div_pos hD hden
    have hεmul : ε * (2 * R * (β + 1)) = β * R * c - c' := div_mul_cancel₀ _ hden.ne'
    have hεc : ε < c := by nlinarith [mul_pos hR hc, mul_pos hβR hc]
    have hcε : 0 < c - ε := by linarith
    have hc'ε : 0 < c' + R * ε := by nlinarith [mul_pos hR hεpos]
    have h := hloc ε (by linarith) hεc hc'ε
    have l1 := log_diff_le c (c - ε) hc hcε
    have l2 := log_diff_le c' (c' + R * ε) hc' hc'ε
    have l2' := mul_le_mul_of_nonneg_left l2 hβ.le
    have hfrac : β * ((c' - (c' + R * ε)) / (c' + R * ε)) + (c - (c - ε)) / (c - ε) =
        -(ε * (β * R * (c - ε) - (c' + R * ε))) / ((c' + R * ε) * (c - ε)) := by
      field_simp
      ring
    have hnum : 0 < β * R * (c - ε) - (c' + R * ε) := by nlinarith
    have hneg : -(ε * (β * R * (c - ε) - (c' + R * ε))) / ((c' + R * ε) * (c - ε)) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [mul_pos hεpos hnum]) (mul_pos hc'ε hcε)
    linarith
  refine ⟨hup, fun hbpos => ?_⟩
  by_contra hne
  have hD : 0 < c' - β * R * c := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd h (not_lt.2 hup)
    · linarith
  have hden : 0 < b * R * (1 + β) + (c' - β * R * c) := by positivity
  set η := b * (c' - β * R * c) / (b * R * (1 + β) + (c' - β * R * c)) with hη
  have hηpos : 0 < η := div_pos (mul_pos hbpos hD) hden
  have hηmul : η * (b * R * (1 + β) + (c' - β * R * c)) = b * (c' - β * R * c) :=
    div_mul_cancel₀ _ hden.ne'
  have hηb : η < b := by
    by_contra hcon
    have h1 : b * (b * R * (1 + β) + (c' - β * R * c)) ≤
        η * (b * R * (1 + β) + (c' - β * R * c)) :=
      mul_le_mul_of_nonneg_right (not_lt.1 hcon) hden.le
    have h2 : 0 < b * (b * R * (1 + β)) := by positivity
    linarith
  have hηD : η * (R * (1 + β)) < c' - β * R * c := by
    have h1 : η * (R * (1 + β)) * b < (c' - β * R * c) * b := by
      linarith [mul_pos hηpos hD]
    exact lt_of_mul_lt_mul_right h1 hbpos.le
  have hc'η : 0 < c' - R * η := by nlinarith [mul_pos (mul_pos hβ hR) hηpos, mul_pos hβR hc]
  have hcη : 0 < c + η := by linarith
  have h := hloc (-η) (by linarith) (by linarith) (by linarith)
  rw [sub_neg_eq_add, mul_neg, ← sub_eq_add_neg] at h
  have l1 := log_diff_le c (c + η) hc hcη
  have l2 := log_diff_le c' (c' - R * η) hc' hc'η
  have l2' := mul_le_mul_of_nonneg_left l2 hβ.le
  have hfrac := frac_down c c' β R η hcη.ne' hc'η.ne'
  have hnum : 0 < (c' - R * η) - β * R * (c + η) := by nlinarith
  have hneg : -(η * ((c' - R * η) - β * R * (c + η))) / ((c + η) * (c' - R * η)) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith [mul_pos hηpos hnum]) (mul_pos hcη hc'η)
  linarith

/-- Move `ε` more into holdings at date `t + 1`. -/
def shift (a : ℕ → ℝ) (t : ℕ) (ε : ℝ) : ℕ → ℝ := fun s => if s = t + 1 then a s + ε else a s

theorem cons_shift_self (R w ℓ a : ℕ → ℝ) (t : ℕ) (ε : ℝ) :
    cons R w ℓ (shift a t ε) t = cons R w ℓ a t - ε := by
  rw [cons_eq, cons_eq]
  simp only [shift, ite_true, (Nat.succ_ne_self t).symm, ite_false]
  ring

theorem cons_shift_succ (R w ℓ a : ℕ → ℝ) (t : ℕ) (ε : ℝ) :
    cons R w ℓ (shift a t ε) (t + 1) = cons R w ℓ a (t + 1) + R (t + 1) * ε := by
  rw [cons_eq, cons_eq]
  have h : t + 1 + 1 ≠ t + 1 := Nat.succ_ne_self (t + 1)
  simp only [shift, ite_true, h, ite_false]
  ring

theorem cons_shift_other (R w ℓ a : ℕ → ℝ) (t : ℕ) (ε : ℝ) (s : ℕ) (h1 : s ≠ t)
    (h2 : s ≠ t + 1) : cons R w ℓ (shift a t ε) s = cons R w ℓ a s := by
  have h3 : s + 1 ≠ t + 1 := fun h => h1 (Nat.succ_injective h)
  rw [cons_eq, cons_eq]
  simp only [shift, h2, h3, ite_false]

/-- **The utility change from one reallocation.** -/
theorem shift_sum (β φ : ℝ) (R w ℓ a : ℕ → ℝ) (t T : ℕ) (ε : ℝ) (hT : t + 1 ≤ T) :
    ∑ s ∈ range (T + 1), β ^ s * period φ R w ℓ (shift a t ε) s =
      ∑ s ∈ range (T + 1), β ^ s * period φ R w ℓ a s +
        β ^ t * ((Real.log (cons R w ℓ a t - ε) - Real.log (cons R w ℓ a t)) +
          β * (Real.log (cons R w ℓ a (t + 1) + R (t + 1) * ε) -
            Real.log (cons R w ℓ a (t + 1)))) := by
  have hdiff : ∑ s ∈ range (T + 1), β ^ s * period φ R w ℓ (shift a t ε) s -
      ∑ s ∈ range (T + 1), β ^ s * period φ R w ℓ a s =
      ∑ s ∈ range (T + 1), (β ^ s * period φ R w ℓ (shift a t ε) s -
        β ^ s * period φ R w ℓ a s) := (sum_sub_distrib _ _).symm
  have hsplit := sum_eq_add_of_mem (s := range (T + 1))
    (f := fun s => β ^ s * period φ R w ℓ (shift a t ε) s - β ^ s * period φ R w ℓ a s)
    t (t + 1) (mem_range.2 (by omega)) (mem_range.2 (by omega)) (Nat.succ_ne_self t).symm
    (fun s _ hs => by
      show β ^ s * period φ R w ℓ (shift a t ε) s - β ^ s * period φ R w ℓ a s = 0
      unfold period
      rw [cons_shift_other R w ℓ a t ε s hs.1 hs.2, sub_self])
  have p1 : period φ R w ℓ (shift a t ε) t =
      Real.log (cons R w ℓ a t - ε) + φ * Real.log (1 - ℓ t) := by
    unfold period
    rw [cons_shift_self]
  have p2 : period φ R w ℓ (shift a t ε) (t + 1) =
      Real.log (cons R w ℓ a (t + 1) + R (t + 1) * ε) + φ * Real.log (1 - ℓ (t + 1)) := by
    unfold period
    rw [cons_shift_succ]
  have p3 : period φ R w ℓ a t = Real.log (cons R w ℓ a t) + φ * Real.log (1 - ℓ t) := rfl
  have p4 : period φ R w ℓ a (t + 1) =
      Real.log (cons R w ℓ a (t + 1)) + φ * Real.log (1 - ℓ (t + 1)) := rfl
  rw [p1, p2, p3, p4] at hsplit
  linear_combination hdiff + hsplit

/-- **A plan optimal at horizon `T` meets the constrained Euler condition before `T`.** -/
theorem finite_optimal_euler (β φ : ℝ) (R w ℓ a : ℕ → ℝ) (T t : ℕ) (hT : t + 1 ≤ T)
    (hβ : 0 < β) (hR : 0 < R (t + 1)) (ha : ∀ s, 0 ≤ a s) (hc : ∀ s, 0 < cons R w ℓ a s)
    (hopt : ∀ a' : ℕ → ℝ, a' 0 = a 0 → (∀ s, 0 ≤ a' s) → (∀ s, 0 < cons R w ℓ a' s) →
      ∑ s ∈ range (T + 1), β ^ s * period φ R w ℓ a' s ≤
        ∑ s ∈ range (T + 1), β ^ s * period φ R w ℓ a s) :
    β * R (t + 1) * cons R w ℓ a t ≤ cons R w ℓ a (t + 1) ∧
      (0 < a (t + 1) → cons R w ℓ a (t + 1) = β * R (t + 1) * cons R w ℓ a t) := by
  refine euler_local β (R (t + 1)) (a (t + 1)) _ _ hβ hR (hc t) (hc (t + 1)) (ha (t + 1))
    (fun ε hε1 hε2 hε3 => ?_)
  have h0 : shift a t ε 0 = a 0 := by
    simp only [shift, (Nat.succ_ne_zero t).symm, ite_false]
  have hnn : ∀ s, 0 ≤ shift a t ε s := fun s => by
    unfold shift
    split_ifs with h
    · rw [h]; linarith
    · exact ha s
  have hpos : ∀ s, 0 < cons R w ℓ (shift a t ε) s := fun s => by
    by_cases h1 : s = t
    · rw [h1, cons_shift_self]; linarith
    · by_cases h2 : s = t + 1
      · rw [h2, cons_shift_succ]; exact hε3
      · rw [cons_shift_other R w ℓ a t ε s h1 h2]; exact hc s
  have h := hopt (shift a t ε) h0 hnn hpos
  rw [shift_sum β φ R w ℓ a t T ε hT] at h
  have hb : 0 < β ^ t := pow_pos hβ t
  have h' : β ^ t * ((Real.log (cons R w ℓ a t - ε) - Real.log (cons R w ℓ a t)) +
      β * (Real.log (cons R w ℓ a (t + 1) + R (t + 1) * ε) -
        Real.log (cons R w ℓ a (t + 1)))) ≤ β ^ t * 0 := by linarith
  have h'' := le_of_mul_le_mul_left h' hb
  linarith

end HouseholdPlan

#print axioms HouseholdPlan.grossReturn_one
#print axioms HouseholdPlan.cons_eq
#print axioms HouseholdPlan.lopt_intra
#print axioms HouseholdPlan.intra_lopt
#print axioms HouseholdPlan.intra_iff_lopt
#print axioms HouseholdPlan.intra_plan_iff
#print axioms HouseholdPlan.state_hours_intra
#print axioms HouseholdPlan.period_gap
#print axioms HouseholdPlan.gain_bound
#print axioms HouseholdPlan.le_tail
#print axioms HouseholdPlan.optimal
#print axioms HouseholdPlan.optimal_unconstrained
#print axioms HouseholdPlan.zero_saving_optimal
#print axioms HouseholdPlan.wage_earner_optimal
#print axioms HouseholdPlan.frac_down
#print axioms HouseholdPlan.euler_local
#print axioms HouseholdPlan.cons_shift_self
#print axioms HouseholdPlan.cons_shift_succ
#print axioms HouseholdPlan.cons_shift_other
#print axioms HouseholdPlan.shift_sum
#print axioms HouseholdPlan.finite_optimal_euler
