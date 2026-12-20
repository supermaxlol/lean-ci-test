/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import IntegratedStationary
import ManySaverForget
import ManySaverRate

/-!
# Stability of the integrated economy, and where it fails (Stage 1016)

Setting of Stages 1014-1015: constant saving share `s > 0`, `0 < δ < 1`, given fractions
`κ_i > 0`, `0 ≤ λ < 1`, incomes `m_i` in the hours decision held fixed. Stage 1014's equilibrium
path starts from any `K₀ > 0` and any split `x₀` on the simplex.

**A new many-saver result: a moving issuance rate.** Stages 984-991 hold the issuance rate
`γ` fixed. In the integrated economy `γ_t = s Y_t / ((1 - δ) K_t)` moves with capital.

* `contract_tendsto`: if `0 ≤ v_{n+1} ≤ q v_n + d_n` with `q < 1` and `d_n → 0`, then
  `v_n → 0`.
* `etaU_mem`, `eta_bound`: one contraction constant `η ∈ (0, 1)` serves Stage 991's
  `pair_step` for every `γ` in a band `[γmin, γmax]` with `γmin > 0`.
* `step_tendsto`: one step of the map at a fixed split is continuous in `γ`.
* `varying_converge`: if `γ_t > 0`, `γ_t → γs > 0`, `λ < 1`, `κ > 0`, and `ss` is the stationary
  split at `γs`, then every share of the path `x_{t+1} = stepK γ_t λ κ x_t` tends to `ss`, from
  every start on the simplex. The proof tracks bounds `lo · ss ≤ x_t ≤ hi · ss`: each step
  shrinks `hi/lo - 1` by `1 - η` (Stage 991) and the gap between `stepK γ_t` and `stepK γs` at
  `ss` adds an error that vanishes as `γ_t → γs`.

**The integrated economy converges.** Fix the stationary equilibrium of Stage 1015.

* `output_tendsto`, `wage_tendsto`, `rent_tendsto`: output and both prices are continuous along
  converging `(K_t, L_t)` with positive limits.
* `aggregates_converge`: `K_t → K`, `L_t → L` (Stage 1009's `converge`), `w_t → w`, `r_t → r`,
  and `γ_t → γ* = δ / (1 - δ)`.
* `shares_converge`: every share tends to the stationary split.
* `integrated_converge`: all of these together. This is global convergence, proved for this
  economy (constant `s`, given `κ_i` and `m_i`), not assumed.

**Failure cases.**

* `delta_zero_fails`: with `δ = 0` there is no stationary equilibrium, and capital grows
  without bound (Stage 1009). (With `δ = 1` the unit price is zero and issuance cannot finance
  investment at all: Stage 1013's `full_depreciation_breaks`.)
* `wrong_saving_limit`: with `s ≠ s*` the path still converges, but to a stationary state whose
  intensity is not the patient Ramsey intensity `K*_δ` (Stage 1009's `wrong_saving`).
* `lambda_one_continuum`, `lambda_one_not_unique`: with `λ = 1` (all new units sold, the only
  transfer-free case of Stage 1013) and equal fractions, every split is stationary. The
  stationary equilibrium is a continuum and the limit depends on the start (Stage 993's
  `TiedSavers.tie_continuum` is the general tied case).
* `lambda_one_vanishes`: with `λ = 1` and `κ_k < κ_h`, household `k`'s share tends to zero, for
  every path of issuance rates. Nobody's share is protected by a floor.
* `equal_kappa_step`: with equal fractions each share moves toward `1/n` by the factor
  `(1 + λ γ_t)/(1 + γ_t)`. For `λ < 1` the limit is equal shares (a special case of
  `varying_converge`); for `λ = 1` the factor is one and the split never moves.

Status: **PARTIAL.** Global convergence of the whole integrated path is **PROVED** for the
constant saving share, given `κ_i > 0`, `λ < 1`, `0 < δ < 1` and incomes `m_i` fixed in the
hours decision; the failure cases are **PROVED** (NEGATIVE results). The economy with optimal
saving, or with dividend income in the hours decision, is **OPEN**.

**Not claimed here.** Any stability of a path whose saving is chosen optimally (Stage 999 is
partial even for fixed labour). Any result for `λ = 1` beyond the failure cases. A rate of
convergence for the shares when `γ_t` moves (Stage 988 gives one when `γ` is fixed).
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology Set

namespace IntegratedStability
open VotedOwnership ConstrainedShares FactorPrices LabourAllTypes LabourAggregate LabourCorners
  LabourTransition LabourConverge EnterpriseInvest IntegratedIssuance IntegratedFinite
  IntegratedStationary ManySaverReduce ModifiedGoldenRule DepreciationGolden

/-! ## A contraction with a vanishing error -/

/-- A nonnegative sequence that contracts by `q < 1` up to an error tending to zero tends to
zero. -/
theorem contract_tendsto (v d : ℕ → ℝ) (q : ℝ) (hv : ∀ n, 0 ≤ v n) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hd : Tendsto d atTop (𝓝 0)) (hstep : ∀ n, v (n + 1) ≤ q * v n + d n) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hq' : 0 < 1 - q := by linarith
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hd) ((1 - q) * ε / 2) (by positivity)
  have key : ∀ n, v (M + n) - ε / 2 ≤ q ^ n * v M := by
    intro n
    induction n with
    | zero => simp only [add_zero, pow_zero, one_mul]; linarith
    | succ n ih =>
      have hdn : d (M + n) < (1 - q) * ε / 2 := by
        have := hM (M + n) (by omega)
        rw [Real.dist_eq, sub_zero] at this
        exact lt_of_le_of_lt (le_abs_self _) this
      have hs := hstep (M + n)
      rw [show M + (n + 1) = M + n + 1 by ring]
      calc v (M + n + 1) - ε / 2 ≤ q * (v (M + n) - ε / 2) := by nlinarith
        _ ≤ q * (q ^ n * v M) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (n + 1) * v M := by ring
  have hlim : Tendsto (fun n => q ^ n * v M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (v M)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) (ε / 2) (by positivity)
  refine ⟨M + N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = M + (N + k) := ⟨n - M - N, by omega⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv _)]
  have h1 := key (N + k)
  have h2 := hN (N + k) (by omega)
  rw [Real.dist_eq, sub_zero] at h2
  have := le_abs_self (q ^ (N + k) * v M)
  linarith

/-- The recursive bound used for the share path. -/
def uSeq (u0 η : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => u0
  | n + 1 => ((1 - η) * uSeq u0 η c n + 1) * c n - 1

/-! ## Shares with a moving issuance rate -/

variable {I : Type*} [Fintype I] [Nonempty I]

/-- A contraction constant valid for every issuance rate in `[γmin, γmax]`. -/
def etaU (I : Type*) [Fintype I] (γmin γmax lam kmin kmax : ℝ) : ℝ :=
  cc I γmin lam * kmin / ((1 + γmax) * kmax + cc I γmin lam * kmin)

theorem etaU_mem (γmin γmax lam kmin kmax : ℝ) (hγ : 0 < γmin) (hγ' : 0 ≤ γmax)
    (hl1 : lam < 1) (hk0 : 0 < kmin) (hkk : kmin ≤ kmax) :
    0 < etaU I γmin γmax lam kmin kmax ∧ etaU I γmin γmax lam kmin kmax < 1 := by
  have hc := cc_pos (I := I) γmin lam hγ hl1
  have ha : 0 < (1 + γmax) * kmax := mul_pos (by linarith) (by linarith)
  have hck : 0 < cc I γmin lam * kmin := mul_pos hc hk0
  unfold etaU
  refine ⟨div_pos hck (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

theorem eta_bound (γ γmin γmax lam kmin kmax : ℝ) (κ y : I → ℝ) (hγ : γmin ≤ γ)
    (hγ' : γ ≤ γmax) (hγmin : 0 < γmin) (hl1 : lam ≤ 1) (hk0 : 0 < kmin)
    (hlo : ∀ i, kmin ≤ κ i) (hhi : ∀ i, κ i ≤ kmax) (hy : Simplex y) (i : I) :
    etaU I γmin γmax lam kmin kmax * ((1 + lam * γ) * κ i * y i) ≤
      (1 - etaU I γmin γmax lam kmin kmax) * (cc I γ lam * ∑ j, κ j * y j) := by
  have hn := card_pos_real (I := I)
  set c0 := cc I γmin lam * kmin with hc0
  set a0 := (1 + γmax) * kmax with ha0
  have hkmax : kmin ≤ kmax := (hlo i).trans (hhi i)
  have hc0n : 0 ≤ c0 := mul_nonneg (div_nonneg (mul_nonneg (by linarith) hγmin.le) hn.le) hk0.le
  have ha0p : 0 < a0 := mul_pos (by linarith) (by linarith)
  have hD : 0 < a0 + c0 := by linarith
  have hη : etaU I γmin γmax lam kmin kmax = c0 / (a0 + c0) := rfl
  have hη1 : 1 - c0 / (a0 + c0) = a0 / (a0 + c0) := by field_simp; ring
  rw [hη, hη1]
  have hy1 := ManySaverConverge.le_one_of_simplex y hy i
  have hγ0 : 0 ≤ γ := hγmin.le.trans hγ
  -- the left factor is at most `a0`
  have hL : (1 + lam * γ) * κ i * y i ≤ a0 := by
    have h1 : 1 + lam * γ ≤ 1 + γmax := by nlinarith
    have h2 : κ i * y i ≤ kmax := by
      nlinarith [mul_le_mul_of_nonneg_left hy1 (hk0.trans_le (hlo i)).le, hy.1 i, hhi i]
    have h3 : 0 ≤ κ i * y i := mul_nonneg (hk0.trans_le (hlo i)).le (hy.1 i)
    calc (1 + lam * γ) * κ i * y i = (1 + lam * γ) * (κ i * y i) := by ring
      _ ≤ (1 + γmax) * kmax := mul_le_mul h1 h2 h3 (by linarith)
  -- the right factor is at least `c0`
  have hR : c0 ≤ cc I γ lam * ∑ j, κ j * y j := by
    have h1 : cc I γmin lam ≤ cc I γ lam := by
      unfold cc
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hγ (by linarith)) hn.le
    have h2 : kmin ≤ ∑ j, κ j * y j := by
      have h : ∑ j, kmin * y j ≤ ∑ j, κ j * y j :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hlo j) (hy.1 j))
      rwa [← mul_sum, hy.2, mul_one] at h
    exact mul_le_mul h1 h2 hk0.le (div_nonneg (mul_nonneg (by linarith) hγ0) hn.le)
  have hηn : 0 ≤ c0 / (a0 + c0) := div_nonneg hc0n hD.le
  have hη1n : 0 ≤ a0 / (a0 + c0) := div_nonneg ha0p.le hD.le
  calc c0 / (a0 + c0) * ((1 + lam * γ) * κ i * y i) ≤ c0 / (a0 + c0) * a0 :=
        mul_le_mul_of_nonneg_left hL hηn
    _ = a0 / (a0 + c0) * c0 := by ring
    _ ≤ a0 / (a0 + c0) * (cc I γ lam * ∑ j, κ j * y j) := mul_le_mul_of_nonneg_left hR hη1n

omit [Nonempty I] in
/-- One step of the map at the fixed split, as a function of the issuance rate. -/
theorem step_tendsto (γ : ℕ → ℝ) (lam γs : ℝ) (κ ss : I → ℝ) (hlim : Tendsto γ atTop (𝓝 γs))
    (hγs : 0 < γs) (hf : stepK γs lam κ ss = ss) (j : I) :
    Tendsto (fun t => stepK (γ t) lam κ ss j) atTop (𝓝 (ss j)) := by
  have hg : ContinuousAt (fun g : ℝ => ((1 + lam * g) * saveStep κ ss j +
      (1 - lam) * g / (Fintype.card I : ℝ)) / (1 + g)) γs := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    linarith
  have e : ((1 + lam * γs) * saveStep κ ss j + (1 - lam) * γs / (Fintype.card I : ℝ)) /
      (1 + γs) = ss j := congrFun hf j
  have h := hg.tendsto.comp hlim
  rw [e] at h
  exact h

/-- **Shares converge to the stationary split when the issuance rate converges.** -/
theorem varying_converge (γ : ℕ → ℝ) (lam γs : ℝ) (κ ss x0 : I → ℝ) (hγ : ∀ t, 0 < γ t)
    (hlim : Tendsto γ atTop (𝓝 γs)) (hγs : 0 < γs) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hκ : ∀ i, 0 < κ i) (hss : Simplex ss) (hf : stepK γs lam κ ss = ss) (hx0 : Simplex x0)
    (i : I) : Tendsto (fun t => sharePath γ lam κ x0 t i) atTop (𝓝 (ss i)) := by
  -- bounds on the saving fractions
  obtain ⟨imin, -, hmin⟩ := exists_min_image univ κ univ_nonempty
  obtain ⟨imax, -, hmax⟩ := exists_max_image univ κ univ_nonempty
  set kmin := κ imin
  set kmax := κ imax
  have hk0 : 0 < kmin := hκ imin
  have hklo : ∀ j, kmin ≤ κ j := fun j => hmin j (mem_univ j)
  have hkhi : ∀ j, κ j ≤ kmax := fun j => hmax j (mem_univ j)
  have hkk : kmin ≤ kmax := (hklo imin).trans (hkhi imin)
  -- the fixed split is bounded below
  have hb : (0 : ℝ) < 1 + γs := by linarith
  set fs := cc I γs lam / (1 + γs) with hfs_def
  have hfs : 0 < fs := div_pos (cc_pos γs lam hγs hl1) hb
  have hssf : ∀ j, fs ≤ ss j := ManySaverInvariant.fixed_floor γs lam κ ss hγs.le hl0 hκ hss hf
  have hssp : ∀ j, 0 < ss j := fun j => hfs.trans_le (hssf j)
  -- the error of one step at the fixed split
  set z : ℕ → I → ℝ := fun t => stepK (γ t) lam κ ss with hz_def
  set e : ℕ → ℝ := fun t => ∑ j, |z t j - ss j| / ss j with he_def
  have he : Tendsto e atTop (𝓝 0) := by
    have h : Tendsto e atTop (𝓝 (∑ j : I, |ss j - ss j| / ss j)) :=
      tendsto_finsetSum _ (fun j _ =>
        (((step_tendsto γ lam γs κ ss hlim hγs hf j).sub_const (ss j)).abs).div_const (ss j))
    simpa using h
  have he0 : ∀ t, 0 ≤ e t := fun t =>
    sum_nonneg (fun j _ => div_nonneg (abs_nonneg _) (hssp j).le)
  have hze : ∀ t j, |z t j - ss j| ≤ e t * ss j := by
    intro t j
    have h1 : |z t j - ss j| / ss j ≤ e t :=
      single_le_sum (f := fun j => |z t j - ss j| / ss j)
        (fun j _ => div_nonneg (abs_nonneg _) (hssp j).le) (mem_univ j)
    rwa [div_le_iff₀ (hssp j)] at h1
  -- the factor on the ratio of bounds
  set c : ℕ → ℝ := fun t => (1 + e t) / (1 - e t) with hc_def
  have hc : Tendsto c atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add he
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub he
    have := h.div h' (by norm_num)
    rw [add_zero, sub_zero, div_one] at this
    exact this
  -- a uniform contraction constant on the tail
  set γmin := γs / 2 with hgmin
  set γmax := 2 * γs with hgmax
  have hγmin : 0 < γmin := by rw [hgmin]; linarith
  have hγmax : 0 ≤ γmax := by rw [hgmax]; linarith
  set η := etaU I γmin γmax lam kmin kmax with hη_def
  obtain ⟨hη0, hη1⟩ : 0 < η ∧ η < 1 := etaU_mem (I := I) γmin γmax lam kmin kmax hγmin hγmax
    hl1 hk0 hkk
  set q := 1 - η / 2 with hq
  have ev1 : ∀ᶠ t in atTop, γ t ∈ Ioo γmin γmax :=
    hlim.eventually (Ioo_mem_nhds (by rw [hgmin]; linarith) (by rw [hgmax]; linarith))
  have ev2 : ∀ᶠ t in atTop, e t < 1 / 2 := he.eventually (gt_mem_nhds (by norm_num))
  have ev3 : ∀ᶠ t in atTop, (1 - η) * c t < q := by
    have h := hc.const_mul (1 - η)
    rw [mul_one] at h
    exact h.eventually (gt_mem_nhds (by rw [hq]; linarith))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (ev1.and (ev2.and ev3))
  set N := N0 + 1
  have hN : ∀ t, N ≤ t → γ t ∈ Ioo γmin γmax ∧ e t < 1 / 2 ∧ (1 - η) * c t < q :=
    fun t ht => hN0 t (by omega)
  -- the path
  set x := sharePath γ lam κ x0 with hx_def
  have hxs : ∀ t, Simplex (x t) :=
    sharePath_simplex γ lam κ x0 (fun t => (hγ t).le) hl0 hl1.le hκ hx0
  -- starting bounds at date `N`
  set f0 := cc I (γ N0) lam / (1 + γ N0)
  have hf0 : 0 < f0 := div_pos (cc_pos _ lam (hγ N0) hl1) (by linarith [hγ N0])
  have hxN : ∀ j, f0 ≤ x N j :=
    sharePath_floor γ lam κ x0 (fun t => (hγ t).le) hl0 hl1.le hκ hx0 N0
  have b_lo : ∀ j, f0 * ss j ≤ x N j := fun j =>
    le_trans (mul_le_of_le_one_right hf0.le (ManySaverConverge.le_one_of_simplex ss hss j))
      (hxN j)
  have b_hi : ∀ j, x N j ≤ (1 / fs) * ss j := fun j => by
    have h1 : 1 ≤ (1 / fs) * ss j := by
      rw [one_div, ← div_eq_inv_mul, one_le_div hfs]; exact hssf j
    exact (ManySaverConverge.le_one_of_simplex _ (hxs N) j).trans h1
  set cs : ℕ → ℝ := fun n => c (n + N)
  set u := uSeq ((1 / fs) / f0 - 1) η cs
  -- the bounds propagate
  have bounds : ∀ n, ∃ lo hi : ℝ, 0 < lo ∧ (∀ j, lo * ss j ≤ x (n + N) j) ∧
      (∀ j, x (n + N) j ≤ hi * ss j) ∧ hi / lo - 1 ≤ u n := by
    intro n
    induction n with
    | zero => exact ⟨f0, 1 / fs, hf0, by simpa using b_lo, by simpa using b_hi, by simp [u, uSeq]⟩
    | succ n ih =>
      obtain ⟨lo, hi, hlo, h1, h2, hr⟩ := ih
      set t := n + N with ht_def
      obtain ⟨⟨hγ1, hγ2⟩, het, -⟩ := hN t (by omega)
      obtain ⟨lo', hi', hlo', h3, h4, hr'⟩ := ManySaverForget.pair_step (γ t) lam κ (x t) ss
        (hγ t).le hl0 hκ (hxs t) hss η hη0.le hη1.le
        (fun j => eta_bound (γ t) γmin γmax lam kmin kmax κ ss hγ1.le hγ2.le hγmin
          hl1.le hk0 hklo hkhi hss j) lo hi hlo h1 h2
      have hxt : ∀ j, x (n + 1 + N) j = stepK (γ t) lam κ (x t) j := fun j => by
        rw [show n + 1 + N = t + 1 by omega]
        rfl
      have hzlo : ∀ j, (1 - e t) * ss j ≤ z t j := fun j => by
        have := (abs_le.1 (hze t j)).1
        linarith
      have hzhi : ∀ j, z t j ≤ (1 + e t) * ss j := fun j => by
        have := (abs_le.1 (hze t j)).2
        linarith
      have he1 : 0 < 1 - e t := by linarith
      have hzp : 0 < z t i := lt_of_lt_of_le (mul_pos he1 (hssp i)) (hzlo i)
      have hhi' : 0 ≤ hi' := by
        by_contra hneg
        have hneg := lt_of_not_ge hneg
        have := h4 i
        have hx0' : 0 ≤ stepK (γ t) lam κ (x t) i := by rw [← hxt]; exact (hxs _).1 i
        nlinarith
      refine ⟨lo' * (1 - e t), hi' * (1 + e t), mul_pos hlo' he1, fun j => ?_, fun j => ?_, ?_⟩
      · rw [hxt]
        calc lo' * (1 - e t) * ss j = lo' * ((1 - e t) * ss j) := by ring
          _ ≤ lo' * z t j := mul_le_mul_of_nonneg_left (hzlo j) hlo'.le
          _ ≤ _ := h3 j
      · rw [hxt]
        calc stepK (γ t) lam κ (x t) j ≤ hi' * z t j := h4 j
          _ ≤ hi' * ((1 + e t) * ss j) := mul_le_mul_of_nonneg_left (hzhi j) hhi'
          _ = hi' * (1 + e t) * ss j := by ring
      · have e1 : hi' * (1 + e t) / (lo' * (1 - e t)) = hi' / lo' * c t := by
          rw [mul_div_mul_comm]
        have hct : 0 < c t := div_pos (by linarith [he0 t]) he1
        have hu : u (n + 1) = ((1 - η) * u n + 1) * c t - 1 := rfl
        rw [e1, hu]
        have h5 : hi' / lo' ≤ (1 - η) * u n + 1 := by
          have := mul_le_mul_of_nonneg_left hr (by linarith : (0 : ℝ) ≤ 1 - η)
          linarith
        have := mul_le_mul_of_nonneg_right h5 hct.le
        linarith
  -- the bound tends to zero
  have hv : Tendsto (fun n => |u n|) atTop (𝓝 0) := by
    have hd : Tendsto (fun n => |cs n - 1|) atTop (𝓝 0) := by
      have h := ((hc.comp (tendsto_add_atTop_nat N)).sub_const 1).abs
      simpa using h
    refine contract_tendsto (fun n => |u n|) (fun n => |cs n - 1|) q (fun n => abs_nonneg _)
      (by rw [hq]; linarith) (by rw [hq]; linarith) hd (fun n => ?_)
    obtain ⟨-, het, hq⟩ := hN (n + N) (by omega)
    have hct : 0 ≤ cs n := div_nonneg (by linarith [he0 (n + N)]) (by linarith)
    have hu : u (n + 1) = (1 - η) * cs n * u n + (cs n - 1) := by
      show ((1 - η) * u n + 1) * cs n - 1 = _
      ring
    have hk : 0 ≤ (1 - η) * cs n := mul_nonneg (by linarith) hct
    rw [hu]
    calc |(1 - η) * cs n * u n + (cs n - 1)| ≤ |(1 - η) * cs n * u n| + |cs n - 1| :=
          abs_add_le _ _
      _ = (1 - η) * cs n * |u n| + |cs n - 1| := by rw [abs_mul, abs_of_nonneg hk]
      _ ≤ q * |u n| + |cs n - 1| := by
          have : (1 - η) * cs n ≤ q := hq.le
          nlinarith [abs_nonneg (u n)]
  -- conclude
  rw [← tendsto_add_atTop_iff_nat N]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hv
  obtain ⟨lo, hi, hlo, h1, h2, hr⟩ := bounds n
  rw [Real.norm_eq_abs]
  have herr := ManySaverStable.err_le ss (x (n + N)) hss (hxs _) lo hi hlo h1 h2 i
  have hg0 : 0 ≤ hi / lo - 1 := by
    by_contra hneg
    have hneg := lt_of_not_ge hneg
    have := mul_neg_of_neg_of_pos hneg (hssp i)
    linarith [abs_nonneg (x (n + N) i - ss i)]
  have hssi := ManySaverConverge.le_one_of_simplex ss hss i
  calc |x (n + N) i - ss i| ≤ (hi / lo - 1) * ss i := herr
    _ ≤ (hi / lo - 1) * 1 := mul_le_mul_of_nonneg_left hssi hg0
    _ ≤ |u n| := by rw [mul_one]; exact hr.trans (le_abs_self _)

/-! ## The integrated economy converges -/

section Integrated
variable {μ m φ κ : I → ℝ} {A α s δ lam : ℝ} {i0 : I}
variable {K L w r γ : ℝ} {ℓ x : I → ℝ}

omit [Fintype I] [Nonempty I] in
theorem output_tendsto {Kt Lt : ℕ → ℝ} (hK : Tendsto Kt atTop (𝓝 K))
    (hL : Tendsto Lt atTop (𝓝 L)) (hK0 : 0 < K) (hL0 : 0 < L) :
    Tendsto (fun t => output A α (Kt t) (Lt t)) atTop (𝓝 (output A α K L)) :=
  (tendsto_const_nhds.mul (hK.rpow_const (Or.inl hK0.ne'))).mul
    (hL.rpow_const (Or.inl hL0.ne'))

omit [Fintype I] [Nonempty I] in
theorem wage_tendsto {Kt Lt : ℕ → ℝ} (hK : Tendsto Kt atTop (𝓝 K))
    (hL : Tendsto Lt atTop (𝓝 L)) (hK0 : 0 < K) (hL0 : 0 < L) :
    Tendsto (fun t => wage A α (Kt t) (Lt t)) atTop (𝓝 (wage A α K L)) :=
  (tendsto_const_nhds.mul (hK.rpow_const (Or.inl hK0.ne'))).mul
    (hL.rpow_const (Or.inl hL0.ne'))

omit [Fintype I] [Nonempty I] in
theorem rent_tendsto {Kt Lt : ℕ → ℝ} (hK : Tendsto Kt atTop (𝓝 K))
    (hL : Tendsto Lt atTop (𝓝 L)) (hK0 : 0 < K) (hL0 : 0 < L) :
    Tendsto (fun t => rent A α (Kt t) (Lt t)) atTop (𝓝 (rent A α K L)) :=
  (tendsto_const_nhds.mul (hK.rpow_const (Or.inl hK0.ne'))).mul
    (hL.rpow_const (Or.inl hL0.ne'))

omit [Nonempty I] in
/-- **Capital, labour, prices and the issuance rate converge to the stationary state.** -/
theorem aggregates_converge (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) {K0 : ℝ} (h0 : 0 < K0) :
    Tendsto (Kp μ m φ A α s δ K0) atTop (𝓝 K) ∧ Tendsto (Lp μ m φ A α s δ K0) atTop (𝓝 L) ∧
      Tendsto (wp μ m φ A α s δ K0) atTop (𝓝 w) ∧ Tendsto (rp μ m φ A α s δ K0) atTop (𝓝 r) ∧
      Tendsto (γp μ m φ A α s δ K0) atTop (𝓝 γ) := by
  obtain ⟨hK, hL, -, -⟩ := converge H hs hδ hδ1.le S.K_pos (next_fixed H S) h0
  rw [← L_eq_Leq H S] at hL
  have hK' : Tendsto (Kp μ m φ A α s δ K0) atTop (𝓝 K) := hK
  have hL' : Tendsto (Lp μ m φ A α s δ K0) atTop (𝓝 L) := hL
  refine ⟨hK', hL', ?_, ?_, ?_⟩
  · rw [S.wage_eq]
    exact wage_tendsto hK' hL' S.K_pos S.L_pos
  · rw [S.rent_eq]
    exact rent_tendsto hK' hL' S.K_pos S.L_pos
  · have e : ∀ t, γp μ m φ A α s δ K0 t =
        s * output A α (Kp μ m φ A α s δ K0 t) (Lp μ m φ A α s δ K0 t) /
          ((1 - δ) * Kp μ m φ A α s δ K0 t) := fun t => by
      unfold γp
      rw [invest_eq]
      rfl
    have hV : (1 - δ) * K ≠ 0 := (mul_pos (by linarith) S.K_pos).ne'
    have h := ((output_tendsto (A := A) (α := α) hK' hL' S.K_pos S.L_pos).const_mul s).div
      (hK'.const_mul (1 - δ)) hV
    have hlimit : s * output A α K L / ((1 - δ) * K) = γ := by
      have hγ : γ = issueRate δ K (invest δ K K) :=
        (eq_issueRate_iff _ _ _ _ hδ1 S.K_pos).2 S.issue
      rw [hγ, invest_self, ← (invest_stationary S).2]
      rfl
    rw [hlimit] at h
    exact h.congr (fun t => (e t).symm)

/-- **The shares converge to the stationary split.** -/
theorem shares_converge (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) {K0 : ℝ} (h0 : 0 < K0) {x0 : I → ℝ}
    (hx0 : Simplex x0) (i : I) :
    Tendsto (fun t => xp μ m φ κ A α s δ lam K0 x0 t i) atTop (𝓝 (x i)) := by
  have hlim := (aggregates_converge H hs hδ hδ1 S h0).2.2.2.2
  rw [gamma_eq hδ1 S] at hlim
  obtain ⟨hxs, hf⟩ := shares_manySaver hδ1 S
  exact varying_converge _ lam _ κ x x0 (γp_pos H hs hδ hδ1 h0) hlim
    (gamma_star_pos δ hδ hδ1) hl0 hl1 hκ hxs hf hx0 i

/-- **Global convergence of the integrated economy.** From every `K₀ > 0` and every starting
split, the equilibrium path of Stage 1014 converges to the stationary equilibrium of Stage 1015,
in capital, labour, both prices, the issuance rate and every share. -/
theorem integrated_converge (H : Hyp μ m φ A α i0) (hs : 0 < s) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hκ : ∀ i, 0 < κ i)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) {K0 : ℝ} (h0 : 0 < K0) {x0 : I → ℝ}
    (hx0 : Simplex x0) :
    Tendsto (Kp μ m φ A α s δ K0) atTop (𝓝 K) ∧ Tendsto (Lp μ m φ A α s δ K0) atTop (𝓝 L) ∧
      Tendsto (wp μ m φ A α s δ K0) atTop (𝓝 w) ∧ Tendsto (rp μ m φ A α s δ K0) atTop (𝓝 r) ∧
      Tendsto (γp μ m φ A α s δ K0) atTop (𝓝 γ) ∧
      ∀ i, Tendsto (fun t => xp μ m φ κ A α s δ lam K0 x0 t i) atTop (𝓝 (x i)) :=
  let h := aggregates_converge H hs hδ hδ1 S h0
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2,
    fun i => shares_converge H hs hδ hδ1 hl0 hl1 hκ S h0 hx0 i⟩

end Integrated

/-! ## Failure cases -/

section Failures
variable {μ m φ κ : I → ℝ} {A α s δ lam : ℝ} {i0 : I}
variable {K L w r γ : ℝ} {ℓ x : I → ℝ}

omit [Nonempty I] in
/-- **No depreciation: no stationary state, and capital grows without bound.** -/
theorem delta_zero_fails (H : Hyp μ m φ A α i0) (hs : 0 < s) {K0 : ℝ} (h0 : 0 < K0) :
    (¬ IsStationary μ m φ κ A α s 0 lam K L w r γ ℓ x) ∧
      Tendsto (Kp μ m φ A α s 0 K0) atTop atTop := by
  refine ⟨fun S => ?_, no_depreciation_diverges H hs h0⟩
  have hY := output_pos (α := α) H.hA S.K_pos S.L_pos
  have := S.accum
  have := mul_pos hs hY
  linarith

omit [Nonempty I] in
/-- **The wrong saving share: the limit is not the patient Ramsey intensity.** -/
theorem wrong_saving_limit (H : Hyp μ m φ A α i0) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hs : 0 < s) (hδ : 0 < δ) (hne : s ≠ sstar α β δ)
    (S : IsStationary μ m φ κ A α s δ lam K L w r γ ℓ x) : K / L ≠ kstar_d α A β δ := by
  rw [L_eq_Leq H S]
  exact wrong_saving H hβ hβ1 hs hδ hne S.K_pos (next_fixed H S)

omit [Nonempty I] in
/-- **`λ = 1` with equal saving fractions: every split is stationary.** -/
theorem lambda_one_continuum (γ' c : ℝ) (hγ : 0 ≤ γ') (hc : 0 < c) (y : I → ℝ)
    (hy : Simplex y) : stepK γ' 1 (fun _ => c) y = y := by
  rw [stepK_one γ' _ y hγ]
  funext i
  unfold saveStep
  have hsum : ∑ j, (fun _ : I => c) j * y j = c := by
    show ∑ j, c * y j = c
    rw [← mul_sum, hy.2, mul_one]
  rw [hsum]
  field_simp

omit [Nonempty I] in
/-- So with `λ = 1` and equal fractions the stationary equilibrium is not unique: its shares can
be replaced by any split. -/
theorem lambda_one_not_unique {c : ℝ} (hc : 0 < (c : ℝ)) (hδ : 0 < δ) (hδ1 : δ < 1)
    (S : IsStationary μ m φ (fun _ => c) A α s δ 1 K L w r γ ℓ x) {y : I → ℝ}
    (hy : Simplex y) : IsStationary μ m φ (fun _ => c) A α s δ 1 K L w r γ ℓ y :=
  { S with
    shares := by
      rw [gamma_eq hδ1 S]
      exact lambda_one_continuum _ c (gamma_star_pos δ hδ hδ1).le hc y hy
    simplex := hy }

/-- **`λ = 1` with distinct fractions: the less patient household's share vanishes.** -/
theorem lambda_one_vanishes (γ' : ℕ → ℝ) (κ x0 : I → ℝ) (hγ : ∀ t, 0 ≤ γ' t)
    (hκ : ∀ i, 0 < κ i) (hx0 : Simplex x0) {h k : I} (hlt : κ k < κ h) (hx0h : 0 < x0 h) :
    Tendsto (fun t => sharePath γ' 1 κ x0 t k) atTop (𝓝 0) := by
  set y := sharePath γ' 1 κ x0 with hy_def
  have hy : ∀ t, Simplex (y t) := sharePath_simplex γ' 1 κ x0 hγ zero_le_one le_rfl hκ hx0
  have key : ∀ t, 0 < y t h ∧ y t k / y t h = (κ k / κ h) ^ t * (x0 k / x0 h) := by
    intro t
    induction t with
    | zero => exact ⟨hx0h, by simp [y, sharePath]⟩
    | succ t ih =>
      have e : y (t + 1) = saveStep κ (y t) := stepK_one (γ' t) κ (y t) (hγ t)
      have hM := mass_pos κ (y t) hκ (hy t)
      have hpos : 0 < y (t + 1) h := by
        rw [e]
        exact div_pos (mul_pos (hκ h) ih.1) hM
      refine ⟨hpos, ?_⟩
      rw [e]
      unfold saveStep
      have hyh := ih.1
      have hkh := hκ h
      rw [pow_succ, mul_comm ((κ k / κ h) ^ t) (κ k / κ h), mul_assoc, ← ih.2]
      field_simp
  have hq0 : 0 ≤ κ k / κ h := div_nonneg (hκ k).le (hκ h).le
  have hq1 : κ k / κ h < 1 := (div_lt_one (hκ h)).2 hlt
  have hlim : Tendsto (fun t : ℕ => (κ k / κ h) ^ t * (x0 k / x0 h)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (x0 k / x0 h)
  refine squeeze_zero (fun t => (hy t).1 k) (fun t => ?_) hlim
  obtain ⟨hp, hr⟩ := key t
  have hyh1 := ManySaverConverge.le_one_of_simplex _ (hy t) h
  have hr0 : 0 ≤ y t k / y t h := div_nonneg ((hy t).1 k) hp.le
  calc y t k = y t k / y t h * y t h := by field_simp
    _ ≤ y t k / y t h * 1 := mul_le_mul_of_nonneg_left hyh1 hr0
    _ = _ := by rw [mul_one, hr]

/-- **Equal saving fractions.** Each share moves toward `1/n` by the factor
`(1 + λ γ_t)/(1 + γ_t)`. With `λ = 1` that factor is one and the split never moves. -/
theorem equal_kappa_step (γ' : ℕ → ℝ) (lam c : ℝ) (x0 : I → ℝ) (hc : 0 < c) (t : ℕ)
    (hx : Simplex (sharePath γ' lam (fun _ => c) x0 t)) (hγ : 0 ≤ γ' t) (i : I) :
    sharePath γ' lam (fun _ => c) x0 (t + 1) i - 1 / (Fintype.card I : ℝ) =
      (1 + lam * γ' t) / (1 + γ' t) *
        (sharePath γ' lam (fun _ => c) x0 t i - 1 / (Fintype.card I : ℝ)) := by
  have hb : (0 : ℝ) < 1 + γ' t := by linarith
  rw [sharePath_succ, step_eq]
  have hsum : ∑ j, (fun _ : I => c) j * sharePath γ' lam (fun _ => c) x0 t j = c := by
    show ∑ j, c * sharePath γ' lam (fun _ => c) x0 t j = c
    rw [← mul_sum, hx.2, mul_one]
  rw [hsum]
  have hn := card_pos_real (I := I)
  unfold cc
  field_simp
  ring

end Failures

end IntegratedStability

#print axioms IntegratedStability.contract_tendsto
#print axioms IntegratedStability.etaU_mem
#print axioms IntegratedStability.eta_bound
#print axioms IntegratedStability.step_tendsto
#print axioms IntegratedStability.varying_converge
#print axioms IntegratedStability.output_tendsto
#print axioms IntegratedStability.wage_tendsto
#print axioms IntegratedStability.rent_tendsto
#print axioms IntegratedStability.aggregates_converge
#print axioms IntegratedStability.shares_converge
#print axioms IntegratedStability.integrated_converge
#print axioms IntegratedStability.delta_zero_fails
#print axioms IntegratedStability.wrong_saving_limit
#print axioms IntegratedStability.lambda_one_continuum
#print axioms IntegratedStability.lambda_one_not_unique
#print axioms IntegratedStability.lambda_one_vanishes
#print axioms IntegratedStability.equal_kappa_step
