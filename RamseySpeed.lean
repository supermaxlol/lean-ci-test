/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RamseyConverge
import RamseyStationary

/-!
# Comparative statics of the stationary stock and the speed of convergence (Stage 1000)

Resources `f(K) = A K^α + (1-δ)K` (Stage 979), log utility, `0 < β < 1`,
`K*_δ = (α β A / (1 - β(1-δ)))^(1/(1-α))` (Stage 922).

**Where the stationary stock moves.**

* `kstar_d_mono_A`: higher productivity raises `K*_δ`.
* `kstar_d_mono_beta`: more patience raises `K*_δ`.
* `kstar_d_anti_delta`: faster wear lowers `K*_δ` (Stage 922's `kstar_d_anti`).
* `kstar_d_mono_alpha`: a larger capital share `α` raises `K*_δ` when
  `α β A / (1 - β(1-δ)) ≥ 1` at the smaller share.
* `kstar_alpha_not_mono` (negative): without that condition the claim fails. With `A = 1`,
  `β = 1/2`, `δ = 1`, raising `α` from `1/2` to `2/3` lowers `K*_δ` from `1/16` to `1/27`.

**How fast the path converges, `δ = 1`, log utility (exact, global).** Along the optimal path
`k_{t+1} = α β A k_t^α` of Stages 945-948:

* `log_gap_abs`: `|log k_t - log K*| = α^t |log K_0 - log K*|`.
* `log_gap_ratio`: for `K_0 ≠ K*` the ratio `(log k_t - log K*)/(log K_0 - log K*)` is
  exactly `α^t`. The speed depends on curvature alone, not on `β`, `A` or `K_0`.
* `slower_with_curvature`: a larger `α` never shrinks the gap faster.
* `path_order`: a larger `K_0` gives a larger stock at every date.

**The local rate for every `δ` (linearised).** Linearise `c_{t+1} = β R(k_{t+1}) c_t`,
`k_{t+1} = f(k_t) - c_t` at `(K*_δ, c*)`. With `f'(K*) = 1/β` and `q = -c* R'(K*) > 0` the
deviations evolve by the matrix `M = [[1/β, -1], [-q, 1 + β q]]`.

* `rgross_hasDerivAt`: `R'(K) = α A (α - 1) K^(α - 2)`, the slope of the gross return.
* `lin_char`: the characteristic polynomial of `M` is `λ² - b λ + 1/β`, `b = 1 + 1/β + β q`.
* `qlin_pos`, `lin_b_gt`: `q > 0`, so `b > 1 + 1/β`, for every `δ ≥ 0`.
* `stable_root_eq`, `stable_root_pos`, `stable_root_lt_one`: `λ_s = (b - √(b² - 4/β))/2` is
  a root in `(0, 1)`.
* `root_unique`: it is the only root below one (the other root is `1/(β λ_s) > 1`).
* `faster_with_b`: a larger `b` gives a smaller stable root, so faster local convergence.
* `q_one`, `alpha_root`, `delta_one_rate`: for `δ = 1`, `q = (1-αβ)(1-α)/(αβ²)` and the
  stable root is exactly `α`, the global rate above.

Status: comparative statics of `K*_δ`: **PROVED** in `A`, `β`, `δ`; in `α`, **PROVED** under
the stated condition with a **NEGATIVE** example without it. Speed: **PROVED** exactly and
globally for `δ = 1` with log utility. For `δ < 1` only the linearised rate is identified;
that the optimal path follows the stable root is **OPEN** here (no stable-manifold theorem
and no optimal policy for `δ < 1` in this library).

**Not claimed here.** The sign of the change of `λ_s` with `β`, `A` or `δ` for `δ < 1`.
Any global convergence rate for `δ < 1`. Comparative statics of the whole path for `δ < 1`.
-/

noncomputable section
open Filter Topology Set

namespace RamseySpeed
open ModifiedGoldenRule DepreciationGolden RamseyConcave RamseySufficient TransitionPath
  RamseyConverge RamseyStationary

/-! ## The stationary stock -/

/-- **Higher productivity raises the stationary stock.** -/
theorem kstar_d_mono_A (α A1 A2 β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA1 : 0 < A1)
    (h12 : A1 < A2) (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    kstar_d α A1 β δ < kstar_d α A2 β δ := by
  have hD := D_pos β δ hβ hβ1 hδ0
  have hnum : α * A1 * β < α * A2 * β :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h12 hα) hβ
  have hb : α * A1 * β / (1 - β * (1 - δ)) < α * A2 * β / (1 - β * (1 - δ)) :=
    div_lt_div_of_pos_right hnum hD
  have hexp : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  unfold kstar_d
  exact Real.rpow_lt_rpow (div_pos (by positivity) hD).le hb hexp

/-- **More patience raises the stationary stock.** -/
theorem kstar_d_mono_beta (α A β1 β2 δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ1 : 0 < β1) (h12 : β1 < β2) (hβ2 : β2 < 1) (hδ0 : 0 ≤ δ) :
    kstar_d α A β1 δ < kstar_d α A β2 δ := by
  have hD1 := D_pos β1 δ hβ1 (h12.trans hβ2) hδ0
  have hD2 := D_pos β2 δ (hβ1.trans h12) hβ2 hδ0
  have hαA : 0 < α * A := mul_pos hα hA
  have hb : α * A * β1 / (1 - β1 * (1 - δ)) < α * A * β2 / (1 - β2 * (1 - δ)) := by
    rw [div_lt_div_iff₀ hD1 hD2]
    have e : α * A * β1 * (1 - β2 * (1 - δ)) - α * A * β2 * (1 - β1 * (1 - δ)) =
        α * A * (β1 - β2) := by ring
    have : α * A * (β1 - β2) < 0 := mul_neg_of_pos_of_neg hαA (by linarith)
    linarith
  have hexp : 0 < 1 / (1 - α) := div_pos one_pos (by linarith)
  unfold kstar_d
  exact Real.rpow_lt_rpow (div_pos (by positivity) hD1).le hb hexp

/-- **Faster wear lowers the stationary stock** (Stage 922). -/
theorem kstar_d_anti_delta (α A β δ1 δ2 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 < β) (hβ1 : β < 1) (h0 : 0 ≤ δ1) (h12 : δ1 < δ2) :
    kstar_d α A β δ2 < kstar_d α A β δ1 :=
  kstar_d_anti α A β δ1 δ2 hα hα1 hA hβ hβ1 h0 h12

/-- **A larger capital share raises the stationary stock when the base is at least one.** -/
theorem kstar_d_mono_alpha (α1 α2 A β δ : ℝ) (hα1 : 0 < α1) (h12 : α1 < α2) (hα2 : α2 < 1)
    (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1) (hδ0 : 0 ≤ δ)
    (hbase : 1 ≤ α1 * A * β / (1 - β * (1 - δ))) :
    kstar_d α1 A β δ < kstar_d α2 A β δ := by
  have hD := D_pos β δ hβ hβ1 hδ0
  have hx : α1 * A * β / (1 - β * (1 - δ)) < α2 * A * β / (1 - β * (1 - δ)) :=
    div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h12 hA) hβ) hD
  have he : 1 / (1 - α1) < 1 / (1 - α2) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have he2 : 0 < 1 / (1 - α2) := div_pos one_pos (by linarith)
  unfold kstar_d
  calc (α1 * A * β / (1 - β * (1 - δ))) ^ (1 / (1 - α1))
      ≤ (α1 * A * β / (1 - β * (1 - δ))) ^ (1 / (1 - α2)) :=
        Real.rpow_le_rpow_of_exponent_le hbase he.le
    _ < (α2 * A * β / (1 - β * (1 - δ))) ^ (1 / (1 - α2)) :=
        Real.rpow_lt_rpow (by linarith) hx he2

/-- **Negative: the stationary stock can fall when the capital share rises.** -/
theorem kstar_alpha_not_mono :
    kstar_d (2 / 3) 1 (1 / 2) 1 < kstar_d (1 / 2) 1 (1 / 2) 1 := by
  have h1 : kstar_d (1 / 2) 1 (1 / 2) 1 = (1 / 4 : ℝ) ^ ((2 : ℕ) : ℝ) := by
    unfold kstar_d
    congr 1 <;> norm_num
  have h2 : kstar_d (2 / 3) 1 (1 / 2) 1 = (1 / 3 : ℝ) ^ ((3 : ℕ) : ℝ) := by
    unfold kstar_d
    congr 1 <;> norm_num
  rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

/-! ## Speed with full depreciation and log utility -/

/-- **The log gap shrinks by exactly the factor `α` each date.** -/
theorem log_gap_abs (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hK0 : 0 < K0) (t : ℕ) :
    |Real.log (kpath α A β K0 t) - Real.log (kstar_d α A β 1)| =
      α ^ t * |Real.log K0 - Real.log (kstar_d α A β 1)| := by
  rw [log_gap α A β K0 hα hα1 hA hβ hK0 t, abs_mul, abs_of_nonneg (pow_nonneg hα.le t)]

/-- **The relative log gap is exactly `α^t`, whatever `β`, `A` and `K_0`.** -/
theorem log_gap_ratio (α A β K0 : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hK0 : 0 < K0) (hne : K0 ≠ kstar_d α A β 1) (t : ℕ) :
    (Real.log (kpath α A β K0 t) - Real.log (kstar_d α A β 1)) /
      (Real.log K0 - Real.log (kstar_d α A β 1)) = α ^ t := by
  have hks := kstar_one_pos α A β hα hA hβ hβ1
  have hlog : Real.log K0 - Real.log (kstar_d α A β 1) ≠ 0 := fun h =>
    hne (Real.log_injOn_pos (mem_Ioi.2 hK0) (mem_Ioi.2 hks) (sub_eq_zero.1 h))
  rw [log_gap α A β K0 hα hα1 hA hβ hK0 t, mul_div_assoc, div_self hlog, mul_one]

/-- **More curvature (a larger `α`) never speeds up convergence.** -/
theorem slower_with_curvature (α1 α2 : ℝ) (hα1 : 0 < α1) (h12 : α1 ≤ α2) (t : ℕ) :
    α1 ^ t ≤ α2 ^ t :=
  pow_le_pow_left₀ hα1.le h12 t

/-- **A larger starting stock gives a larger stock at every date.** -/
theorem path_order (α A β K0 K0' : ℝ) (hα : 0 < α) (hA : 0 < A) (hβ : 0 < β) (hK0 : 0 < K0)
    (h : K0 < K0') (t : ℕ) : kpath α A β K0 t < kpath α A β K0' t := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [kpath_step, kpath_step]
    exact g1_strict α A β hα hA hβ _ _ (path_pos α A β K0 hα hA hβ hK0 t) ih

/-! ## The linearised rate for every depreciation rate -/

/-- The slope of the gross return: `R'(K) = α A (α - 1) K^(α - 2)`. -/
theorem rgross_hasDerivAt (α A δ K : ℝ) (hK : 0 < K) :
    HasDerivAt (rgross α A δ) (α * A * ((α - 1) * K ^ (α - 1 - 1))) K := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (α - 1)) ((α - 1) * K ^ (α - 1 - 1)) K :=
    Real.hasDerivAt_rpow_const (Or.inl hK.ne')
  have h2 := (h1.const_mul (α * A)).const_add (1 - δ)
  exact h2

/-- `q = -c* R'(K*)`, with `c* = f(K*) - K*`. -/
def qlin (α A β δ : ℝ) : ℝ :=
  (fK α A δ (kstar_d α A β δ) - kstar_d α A β δ) *
    (α * A * ((1 - α) * kstar_d α A β δ ^ (α - 1 - 1)))

/-- The trace of the linearised map. -/
def lin_b (β q : ℝ) : ℝ := 1 + 1 / β + β * q

/-- The stable root of `λ² - b λ + 1/β`. -/
def lamS (b β : ℝ) : ℝ := (b - Real.sqrt (b ^ 2 - 4 / β)) / 2

/-- **The characteristic polynomial of the linearised map.** -/
theorem lin_char (β q l : ℝ) (hβ : β ≠ 0) :
    (1 / β - l) * (1 + β * q - l) - (-1) * (-q) = l ^ 2 - lin_b β q * l + 1 / β := by
  unfold lin_b
  field_simp
  ring

theorem qlin_pos (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) : 0 < qlin α A β δ := by
  have hc := cstar_pos α A β δ hα hα1 hA hβ hβ1 hδ0
  have hk := kstar_d_pos α A β δ hα hA hβ hβ1 hδ0
  have hp := Real.rpow_pos_of_pos hk (α - 1 - 1)
  have h1 : 0 < 1 - α := by linarith
  unfold qlin
  exact mul_pos hc (mul_pos (mul_pos hα hA) (mul_pos h1 hp))

theorem lin_b_gt (β q : ℝ) (hβ : 0 < β) (hq : 0 < q) : 1 + 1 / β < lin_b β q := by
  unfold lin_b
  have := mul_pos hβ hq
  linarith

theorem disc_pos (b β : ℝ) (hβ : 0 < β) (hb : 1 + 1 / β < b) : 0 < b ^ 2 - 4 / β := by
  have hs : 0 < 1 / β := by positivity
  have e : 4 / β = 4 * (1 / β) := by ring
  have h1 : (1 + 1 / β) ^ 2 < b ^ 2 := pow_lt_pow_left₀ hb (by positivity) two_ne_zero
  have h2 : 4 * (1 / β) ≤ (1 + 1 / β) ^ 2 := by nlinarith [sq_nonneg (1 - 1 / β)]
  linarith

theorem stable_root_eq (b β : ℝ) (hβ : 0 < β) (hb : 1 + 1 / β < b) :
    lamS b β ^ 2 - b * lamS b β + 1 / β = 0 := by
  have hr := Real.sq_sqrt (disc_pos b β hβ hb).le
  unfold lamS
  linear_combination (1 / 4) * hr

theorem stable_root_pos (b β : ℝ) (hβ : 0 < β) (hb : 1 + 1 / β < b) : 0 < lamS b β := by
  have hs : 0 < 1 / β := by positivity
  have hb0 : 0 < b := by linarith
  have h4 : 0 < 4 / β := by positivity
  have hlt : Real.sqrt (b ^ 2 - 4 / β) < b := (Real.sqrt_lt' hb0).2 (by linarith)
  unfold lamS
  linarith

theorem stable_root_lt_one (b β : ℝ) (hb : 1 + 1 / β < b) : lamS b β < 1 := by
  have hr := Real.sqrt_nonneg (b ^ 2 - 4 / β)
  have key : b - 2 < Real.sqrt (b ^ 2 - 4 / β) := by
    rcases lt_or_ge (b - 2) 0 with h | h
    · linarith
    · rw [Real.lt_sqrt h]
      have e1 : (b - 2) ^ 2 = b ^ 2 - 4 * b + 4 := by ring
      have e2 : 4 / β = 4 * (1 / β) := by ring
      rw [e1, e2]
      linarith
  unfold lamS
  linarith

/-- **There is only one root below one** (so only one in `(0, 1)`). -/
theorem root_unique (b β l m : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hb : 1 + 1 / β < b)
    (hl1 : l < 1) (hm1 : m < 1)
    (hl : l ^ 2 - b * l + 1 / β = 0) (hm : m ^ 2 - b * m + 1 / β = 0) : l = m := by
  have h : (l - m) * (l + m - b) = 0 := by linear_combination hl - hm
  rcases mul_eq_zero.1 h with h1 | h1
  · linarith
  · exfalso
    have hinv : 1 < 1 / β := by
      rw [lt_div_iff₀ hβ]
      linarith
    linarith

/-- **A larger trace gives a smaller stable root: faster local convergence.** -/
theorem faster_with_b (b1 b2 β l1 l2 : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hb : b1 < b2)
    (hl10 : 0 < l1) (hl11 : l1 < 1) (hl20 : 0 < l2) (hl21 : l2 < 1)
    (h1 : l1 ^ 2 - b1 * l1 + 1 / β = 0) (h2 : l2 ^ 2 - b2 * l2 + 1 / β = 0) : l2 < l1 := by
  by_contra hle
  have hle' : l1 ≤ l2 := not_lt.1 hle
  have e : (b2 - b1) * (l1 * l2) = (l2 - l1) * (l1 * l2 - 1 / β) := by
    linear_combination l2 * h1 - l1 * h2
  have hpos : 0 < (b2 - b1) * (l1 * l2) := mul_pos (by linarith) (mul_pos hl10 hl20)
  have hinv : 1 < 1 / β := by
    rw [lt_div_iff₀ hβ]
    linarith
  have hprod : l1 * l2 < 1 := by nlinarith
  have hnp : (l2 - l1) * (l1 * l2 - 1 / β) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- **For every `δ ≥ 0` the linearised map has a unique stable root in `(0, 1)`.** -/
theorem stable_root_delta (α A β δ : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    let b := lin_b β (qlin α A β δ)
    0 < lamS b β ∧ lamS b β < 1 ∧ lamS b β ^ 2 - b * lamS b β + 1 / β = 0 ∧
      ∀ m, 0 < m → m < 1 → m ^ 2 - b * m + 1 / β = 0 → m = lamS b β := by
  intro b
  have hb : 1 + 1 / β < b := lin_b_gt β _ hβ (qlin_pos α A β δ hα hα1 hA hβ hβ1 hδ0)
  refine ⟨stable_root_pos b β hβ hb, stable_root_lt_one b β hb,
    stable_root_eq b β hβ hb, fun m hm0 hm1 hm => ?_⟩
  exact root_unique b β m (lamS b β) hβ hβ1 hb hm1 (stable_root_lt_one b β hb) hm
    (stable_root_eq b β hβ hb)

/-- With `δ = 1`, `q = (1 - αβ)(1 - α)/(αβ²)`. -/
theorem q_one (α A β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) : qlin α A β 1 = (1 - α * β) * (1 - α) / (α * β ^ 2) := by
  have hK := kstar_one_pos α A β hα hA hβ hβ1
  have hg := golden_rule_d α A β 1 hα hα1 hA hβ hβ1 zero_le_one
  unfold rgross mpk at hg
  unfold qlin fK
  set K := kstar_d α A β 1 with hKdef
  have hK0 : K ≠ 0 := hK.ne'
  have hP : α * A * β * K ^ (α - 1) = 1 := by linear_combination hg
  have hKa : K ^ α = K ^ (α - 1) * K := by
    rw [Real.rpow_sub_one hK0, div_mul_cancel₀ _ hK0]
  have hK2 : K ^ (α - 1 - 1) = K ^ (α - 1) / K := Real.rpow_sub_one hK0 (α - 1)
  rw [hKa, hK2]
  set P := K ^ (α - 1) with hPdef
  have e1 : (A * (P * K) + (1 - 1) * K - K) * (α * A * ((1 - α) * (P / K))) =
      (A * P - 1) * (α * A * P) * (1 - α) := by
    linear_combination (α * A * (1 - α) * (A * P - 1)) * (div_mul_cancel₀ P hK0)
  have h2 : α * A * P = 1 / β := by
    rw [eq_div_iff hβ.ne']
    linear_combination hP
  have h3 : A * P = 1 / (α * β) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hP
  rw [e1, h2, h3]
  field_simp

/-- With `δ = 1`, `α` is a root of the characteristic polynomial. -/
theorem alpha_root (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    α ^ 2 - lin_b β ((1 - α * β) * (1 - α) / (α * β ^ 2)) * α + 1 / β = 0 := by
  unfold lin_b
  field_simp
  ring

/-- **With `δ = 1` the linearised rate is exactly `α`, the global rate of Stage 945.** -/
theorem delta_one_rate (α A β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) : lamS (lin_b β (qlin α A β 1)) β = α := by
  obtain ⟨-, -, -, huniq⟩ := stable_root_delta α A β 1 hα hα1 hA hβ hβ1 zero_le_one
  have hr := alpha_root α β hα hβ
  rw [← q_one α A β hα hα1 hA hβ hβ1] at hr
  exact (huniq α hα hα1 hr).symm

end RamseySpeed

#print axioms RamseySpeed.kstar_d_mono_A
#print axioms RamseySpeed.kstar_d_mono_beta
#print axioms RamseySpeed.kstar_d_anti_delta
#print axioms RamseySpeed.kstar_d_mono_alpha
#print axioms RamseySpeed.kstar_alpha_not_mono
#print axioms RamseySpeed.log_gap_abs
#print axioms RamseySpeed.log_gap_ratio
#print axioms RamseySpeed.slower_with_curvature
#print axioms RamseySpeed.path_order
#print axioms RamseySpeed.rgross_hasDerivAt
#print axioms RamseySpeed.lin_char
#print axioms RamseySpeed.qlin_pos
#print axioms RamseySpeed.lin_b_gt
#print axioms RamseySpeed.disc_pos
#print axioms RamseySpeed.stable_root_eq
#print axioms RamseySpeed.stable_root_pos
#print axioms RamseySpeed.stable_root_lt_one
#print axioms RamseySpeed.root_unique
#print axioms RamseySpeed.faster_with_b
#print axioms RamseySpeed.stable_root_delta
#print axioms RamseySpeed.q_one
#print axioms RamseySpeed.alpha_root
#print axioms RamseySpeed.delta_one_rate
