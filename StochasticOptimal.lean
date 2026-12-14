/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import StochasticProduction
import SaverOptimalityAll

/-!
# Saving `α β` is optimal under shocks, against every plan (Stage 1118)

Setting: Stage 1108. Finitely many Markov states with kernel `P` (Stage 1040's `Stochastic`),
productivity `Z s > 0`, output `Z s k^α` with `0 < α < 1`, full depreciation, log utility with
`0 < β < 1`. In state `s` with capital `k` a plan saves the fraction `σ h ∈ (0, 1)` of output,
where `h` is the history of states so far; it consumes the rest.

Stage 1108 showed that saving `α β` meets the stochastic Euler equation and transversality. Here
it is shown optimal against every history-dependent plan.

**Results.**
* `log_step`: `log (Y - x) + c log x ≤ (1 + c) log Y - log (1 + c) + c log (c / (1 + c))`,
  with equality at `x = c Y / (1 + c)`.
* `B_exists`: the state part `B` of the value solves `B s = g s + β E[B]` and exists uniquely
  (Stage 258's Blackwell theorem, through the copy that Stage 277 carries).
* `bellman_le`, `bellman_eq`: with `V s k = α / (1 - α β) · log k + B s`, no saving choice beats
  `V` in the Bellman equation, and saving `α β Y` attains it.
* `val_le`: for every history-dependent plan, every horizon, every history and state, expected
  utility plus the discounted terminal `V` is at most `V`.
* `limit_le`: a plan meeting transversality has limiting utility at most `V`.
* `policy_tail`, `policy_attains`: the `α β` rule meets transversality (its terminal part is at
  most `β^n M`), and its expected utility converges to `V`.

So `V` is the value and saving `α β` is optimal among all plans meeting transversality.

**What this closes.** Stage 1108's open item: optimality against every history-dependent plan.

**Built on.** Stage 1108 (`output_one`, the setting), Stage 1040 (`Stochastic`, `expect`),
Stage 258 (`blackwell_fixed_point`, through Stage 277's copy), Stage 1114 (the `val`, `tail`, `split` argument, here for
production).

Status: **PROVED.**

**Not claimed here.** Plans that violate transversality. Partial depreciation `δ < 1`, which has
no closed form. Other CRRA levels.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology StochasticEconomy

namespace StochasticOptimal

variable {S : Type*} [Fintype S]

/-- Output in state `s` at capital `k`. -/
def Yo (Z : S → ℝ) (α : ℝ) (s : S) (k : ℝ) : ℝ := Z s * k ^ α

/-- Weight of log capital in the value. -/
def a (α β : ℝ) : ℝ := α / (1 - α * β)

def C0 (α β : ℝ) : ℝ := Real.log (1 - α * β) + α * β / (1 - α * β) * Real.log (α * β)

def g (Z : S → ℝ) (α β : ℝ) (s : S) : ℝ := Real.log (Z s) / (1 - α * β) + C0 α β

/-- The operator whose fixed point is the state part of the value. -/
def TB (P : S → S → ℝ) (Z : S → ℝ) (α β : ℝ) (B : S → ℝ) : S → ℝ :=
  fun s => g Z α β s + β * expect P B s

/-- The value. -/
def V (α β : ℝ) (B : S → ℝ) (s : S) (k : ℝ) : ℝ := a α β * Real.log k + B s

omit [Fintype S] in
theorem Yo_pos {Z : S → ℝ} (hZ : ∀ s, 0 < Z s) (α : ℝ) (s : S) {k : ℝ} (hk : 0 < k) :
    0 < Yo Z α s k :=
  mul_pos (hZ s) (Real.rpow_pos_of_pos hk α)

/-- **The one-step log inequality.** -/
theorem log_step {Y x c : ℝ} (hY : 0 < Y) (hx : 0 < x) (hxY : x < Y) (hc : 0 < c) :
    Real.log (Y - x) + c * Real.log x ≤
      (1 + c) * Real.log Y - Real.log (1 + c) + c * Real.log (c / (1 + c)) := by
  have h1c : 0 < 1 + c := by linarith
  have hp : 0 < Y / (1 + c) := div_pos hY h1c
  have hq : 0 < c / (1 + c) * Y := mul_pos (div_pos hc h1c) hY
  have e1 : Real.log (Y - x) - Real.log (Y / (1 + c)) ≤ (Y - x) / (Y / (1 + c)) - 1 := by
    rw [← Real.log_div (by linarith) hp.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hp)
  have e2 : Real.log x - Real.log (c / (1 + c) * Y) ≤ x / (c / (1 + c) * Y) - 1 := by
    rw [← Real.log_div hx.ne' hq.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hq)
  have e2' := mul_le_mul_of_nonneg_left e2 hc.le
  have e3 : (Y - x) / (Y / (1 + c)) + c * (x / (c / (1 + c) * Y)) = 1 + c := by
    field_simp
    ring
  have l1 : Real.log (Y / (1 + c)) = Real.log Y - Real.log (1 + c) :=
    Real.log_div hY.ne' h1c.ne'
  have l2 : Real.log (c / (1 + c) * Y) = Real.log (c / (1 + c)) + Real.log Y :=
    Real.log_mul (div_pos hc h1c).ne' hY.ne'
  have hz : ((Y - x) / (Y / (1 + c)) - 1) + c * (x / (c / (1 + c) * Y) - 1) = 0 := by
    rw [mul_sub, mul_one]; linarith
  calc Real.log (Y - x) + c * Real.log x
      = (Real.log (Y - x) - Real.log (Y / (1 + c))) +
          c * (Real.log x - Real.log (c / (1 + c) * Y)) +
          (Real.log (Y / (1 + c)) + c * Real.log (c / (1 + c) * Y)) := by ring
    _ ≤ ((Y - x) / (Y / (1 + c)) - 1) + c * (x / (c / (1 + c) * Y) - 1) +
          (Real.log (Y / (1 + c)) + c * Real.log (c / (1 + c) * Y)) := by linarith
    _ = _ := by rw [hz, l1, l2]; ring

/-- **The state part exists and is unique.** -/
theorem B_exists {P : S → S → ℝ} (hP : Stochastic P) (Z : S → ℝ) (α : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β < 1) :
    ∃ B : S → ℝ, TB P Z α β B = B ∧ ∀ B', TB P Z α β B' = B' → B' = B := by
  obtain ⟨B, hB, hU, -⟩ := BellmanContraction.blackwell_fixed_point (TB P Z α β) β hβ hβ1
    (fun v w hvw s => by
      unfold TB
      have := expect_mono hP hvw s
      nlinarith)
    (fun v c _ s => by
      unfold TB
      have : expect P (fun y => v y + c) s = expect P v s + c := by
        rw [expect_add, expect_const hP]
      rw [this]; ring_nf; rfl)
  exact ⟨B, hB, hU⟩

theorem expect_V {P : S → S → ℝ} (hP : Stochastic P) (α β : ℝ) (B : S → ℝ) (s : S) (x : ℝ) :
    expect P (fun s' => V α β B s' x) s = a α β * Real.log x + expect P B s := by
  unfold V
  rw [expect_add P (fun _ => a α β * Real.log x) B, expect_const hP]

theorem c1 {α β : ℝ} (hab : α * β < 1) : 1 + β * a α β = 1 / (1 - α * β) := by
  have hd : (1 - α * β) ≠ 0 := by linarith
  unfold a
  rw [eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]
  ring

theorem c2 {α β : ℝ} (hab : α * β < 1) : β * a α β / (1 + β * a α β) = α * β := by
  have hd : (1 - α * β) ≠ 0 := by linarith
  rw [c1 hab]
  unfold a
  rw [div_div_eq_mul_div, div_one, mul_div_assoc', div_mul_cancel₀ _ hd]
  ring

omit [Fintype S] in
theorem log_Yo {Z : S → ℝ} (hZ : ∀ s, 0 < Z s) (α : ℝ) (s : S) {k : ℝ} (hk : 0 < k) :
    Real.log (Yo Z α s k) = Real.log (Z s) + α * Real.log k := by
  unfold Yo
  rw [Real.log_mul (hZ s).ne' (Real.rpow_pos_of_pos hk α).ne', Real.log_rpow hk]

section
variable {P : S → S → ℝ} {Z : S → ℝ} {α β : ℝ} {B : S → ℝ}

omit [Fintype S] in
theorem key (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1) (hβ1 : β < 1)
    (s : S) {k : ℝ} (hk : 0 < k) :
    (1 + β * a α β) * Real.log (Yo Z α s k) - Real.log (1 + β * a α β) +
        β * a α β * Real.log (β * a α β / (1 + β * a α β)) =
      a α β * Real.log k + g Z α β s := by
  have hab : α * β < 1 := by nlinarith
  have hd : (1 - α * β) ≠ 0 := by linarith
  rw [c2 hab, c1 hab, log_Yo hZ α s hk, one_div, Real.log_inv]
  unfold a g C0
  field_simp
  ring

/-- **The Bellman inequality.** -/
theorem bellman_le (hP : Stochastic P) (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hB : TB P Z α β B = B) {s : S} {k x : ℝ} (hk : 0 < k)
    (hx : 0 < x) (hxY : x < Yo Z α s k) :
    Real.log (Yo Z α s k - x) + β * expect P (fun s' => V α β B s' x) s ≤ V α β B s k := by
  have ha : 0 < a α β := div_pos hα (by nlinarith)
  have hst := log_step (Yo_pos hZ α s hk) hx hxY (mul_pos hβ ha)
  rw [key hZ hα hα1 hβ1 s hk] at hst
  have hBs : B s = g Z α β s + β * expect P B s := (congrFun hB s).symm
  rw [expect_V hP]
  unfold V
  rw [hBs]
  nlinarith

/-- **Attainment.** Saving `α β` of output meets the bound with equality. -/
theorem bellman_eq (hP : Stochastic P) (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hB : TB P Z α β B = B) {s : S} {k : ℝ} (hk : 0 < k) :
    Real.log ((1 - α * β) * Yo Z α s k) +
        β * expect P (fun s' => V α β B s' (α * β * Yo Z α s k)) s = V α β B s k := by
  have hab : α * β < 1 := by nlinarith
  have hd : (1 - α * β) ≠ 0 := by linarith
  have hY := Yo_pos hZ α s hk
  have hBs : B s = g Z α β s + β * expect P B s := (congrFun hB s).symm
  rw [expect_V hP]
  unfold V
  rw [hBs, Real.log_mul (by linarith) hY.ne', Real.log_mul (by positivity) hY.ne',
    log_Yo hZ α s hk]
  unfold g C0 a
  field_simp
  ring

end

/-! ## Every history-dependent plan -/

/-- Expected utility of `n` periods of the plan `σ` plus discounted terminal value `f`. -/
def val (P : S → S → ℝ) (Z : S → ℝ) (α β : ℝ) (σ : List S → ℝ) (f : S → ℝ → ℝ) :
    ℕ → List S → S → ℝ → ℝ
  | 0, _, s, k => f s k
  | n + 1, h, s, k => Real.log ((1 - σ h) * Yo Z α s k) +
      β * ∑ s', P s s' * val P Z α β σ f n (s' :: h) s' (σ h * Yo Z α s k)

/-- The discounted expected terminal value alone. -/
def tail (P : S → S → ℝ) (Z : S → ℝ) (α β : ℝ) (σ : List S → ℝ) (f : S → ℝ → ℝ) :
    ℕ → List S → S → ℝ → ℝ
  | 0, _, s, k => f s k
  | n + 1, h, s, k => β * ∑ s', P s s' * tail P Z α β σ f n (s' :: h) s' (σ h * Yo Z α s k)

section
variable {P : S → S → ℝ} {Z : S → ℝ} {α β : ℝ} {B : S → ℝ}

theorem split (σ : List S → ℝ) (f : S → ℝ → ℝ) :
    ∀ n h s k, val P Z α β σ f n h s k =
      val P Z α β σ (fun _ _ => 0) n h s k + tail P Z α β σ f n h s k := by
  intro n
  induction n with
  | zero => intro h s k; simp [val, tail]
  | succ n ih =>
    intro h s k
    simp only [val, tail]
    rw [Finset.sum_congr rfl fun s' _ => by rw [ih]]
    simp only [mul_add, Finset.sum_add_distrib]
    ring

/-- **No plan beats `V`.** -/
theorem val_le (hP : Stochastic P) (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hB : TB P Z α β B = B) {σ : List S → ℝ}
    (hσ : ∀ h, 0 < σ h ∧ σ h < 1) :
    ∀ n h s k, 0 < k → val P Z α β σ (V α β B) n h s k ≤ V α β B s k := by
  intro n
  induction n with
  | zero => intro h s k _; simp [val]
  | succ n ih =>
    intro h s k hk
    simp only [val]
    have hY := Yo_pos hZ α s hk
    have hx : 0 < σ h * Yo Z α s k := mul_pos (hσ h).1 hY
    have hstep : ∑ s', P s s' * val P Z α β σ (V α β B) n (s' :: h) s' (σ h * Yo Z α s k) ≤
        ∑ s', P s s' * V α β B s' (σ h * Yo Z α s k) :=
      Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih _ _ _ hx) (hP.1 s s')
    have hb := bellman_le hP hZ hα hα1 hβ hβ1 hB hk hx
      (by nlinarith [(hσ h).2] : σ h * Yo Z α s k < Yo Z α s k)
    have e : Yo Z α s k - σ h * Yo Z α s k = (1 - σ h) * Yo Z α s k := by ring
    rw [e] at hb
    unfold StochasticEconomy.expect at hb
    nlinarith

/-- **Plans meeting transversality.** -/
theorem limit_le (hP : Stochastic P) (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hB : TB P Z α β B = B) {σ : List S → ℝ}
    (hσ : ∀ h, 0 < σ h ∧ σ h < 1) {h : List S} {s : S} {k L : ℝ} (hk : 0 < k)
    (hL : Tendsto (fun n => val P Z α β σ (fun _ _ => 0) n h s k) atTop (𝓝 L))
    (htv : Tendsto (fun n => tail P Z α β σ (V α β B) n h s k) atTop (𝓝 0)) :
    L ≤ V α β B s k := by
  have hsum := hL.add htv
  rw [add_zero] at hsum
  refine le_of_tendsto' hsum fun n => ?_
  rw [← split]
  exact val_le hP hZ hα hα1 hβ hβ1 hB hσ n h s k hk

/-- The `α β` rule. -/
def pol (α β : ℝ) : List S → ℝ := fun _ => α * β

theorem pol_val (hP : Stochastic P) (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hB : TB P Z α β B = B) :
    ∀ n h s k, 0 < k → val P Z α β (pol α β) (V α β B) n h s k = V α β B s k := by
  intro n
  induction n with
  | zero => intro h s k _; simp [val]
  | succ n ih =>
    intro h s k hk
    simp only [val, pol]
    have hx : 0 < α * β * Yo Z α s k := by have := Yo_pos hZ α s hk; positivity
    rw [Finset.sum_congr rfl fun s' _ => by rw [ih _ _ _ hx]]
    exact bellman_eq hP hZ hα hα1 hβ hβ1 hB hk

/-- Bound on the log of capital along the `α β` rule. -/
def Lb (Z : S → ℝ) (α β : ℝ) : ℝ := ∑ s, |Real.log (α * β * Z s)|

omit [Fintype S] in
theorem log_next {Z : S → ℝ} (hZ : ∀ s, 0 < Z s) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (s : S) {k : ℝ} (hk : 0 < k) :
    Real.log (α * β * Yo Z α s k) = Real.log (α * β * Z s) + α * Real.log k := by
  unfold Yo
  rw [← mul_assoc, Real.log_mul (mul_pos (mul_pos hα hβ) (hZ s)).ne'
    (Real.rpow_pos_of_pos hk α).ne', Real.log_rpow hk]

theorem invariant (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) {Kb : ℝ}
    (hKb : Lb Z α β / (1 - α) ≤ Kb) (s : S) {k : ℝ} (hk : 0 < k)
    (hkb : |Real.log k| ≤ Kb) : |Real.log (α * β * Yo Z α s k)| ≤ Kb := by
  rw [log_next hZ hα hβ s hk]
  have hL : |Real.log (α * β * Z s)| ≤ Lb Z α β :=
    Finset.single_le_sum (f := fun t => |Real.log (α * β * Z t)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ s)
  have h1 : 0 < 1 - α := by linarith
  have hLK : Lb Z α β ≤ (1 - α) * Kb := by rwa [div_le_iff₀ h1, mul_comm] at hKb
  calc |Real.log (α * β * Z s) + α * Real.log k|
      ≤ |Real.log (α * β * Z s)| + |α * Real.log k| := abs_add_le _ _
    _ = |Real.log (α * β * Z s)| + α * |Real.log k| := by rw [abs_mul, abs_of_pos hα]
    _ ≤ Lb Z α β + α * Kb := by nlinarith
    _ ≤ Kb := by linarith

/-- **The `α β` rule meets transversality.** Its terminal part is at most `β^n M`. -/
theorem policy_tail (hP : Stochastic P) (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) {Kb : ℝ} (hKb : Lb Z α β / (1 - α) ≤ Kb) :
    ∀ n h s k, 0 < k → |Real.log k| ≤ Kb →
      |tail P Z α β (pol α β) (V α β B) n h s k| ≤
        β ^ n * (|a α β| * Kb + ∑ t, |B t|) := by
  intro n
  induction n with
  | zero =>
    intro h s k _ hkb
    simp only [tail, V, pow_zero, one_mul]
    have hBs : |B s| ≤ ∑ t, |B t| :=
      Finset.single_le_sum (f := fun t => |B t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
    calc |a α β * Real.log k + B s| ≤ |a α β * Real.log k| + |B s| := abs_add_le _ _
      _ ≤ |a α β| * Kb + ∑ t, |B t| := by
          rw [abs_mul]
          have := mul_le_mul_of_nonneg_left hkb (abs_nonneg (a α β))
          linarith
  | succ n ih =>
    intro h s k hk hkb
    simp only [tail, pol]
    have hx : 0 < α * β * Yo Z α s k := by have := Yo_pos hZ α s hk; positivity
    have hinv := invariant hZ hα hα1 hβ hKb s hk hkb
    set M := |a α β| * Kb + ∑ t, |B t|
    have hs : |∑ s', P s s' * tail P Z α β (pol α β) (V α β B) n (s' :: h) s'
        (α * β * Yo Z α s k)| ≤ β ^ n * M := by
      calc _ ≤ ∑ s', |P s s' * tail P Z α β (pol α β) (V α β B) n (s' :: h) s'
            (α * β * Yo Z α s k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s', P s s' * (β ^ n * M) := Finset.sum_le_sum fun s' _ => by
            rw [abs_mul, abs_of_nonneg (hP.1 s s')]
            exact mul_le_mul_of_nonneg_left (ih _ _ _ hx hinv) (hP.1 s s')
        _ = β ^ n * M := by rw [← Finset.sum_mul, hP.2 s, one_mul]
    rw [abs_mul, abs_of_pos hβ, pow_succ]
    nlinarith [abs_nonneg (∑ s', P s s' * tail P Z α β (pol α β) (V α β B) n (s' :: h) s'
        (α * β * Yo Z α s k))]

/-- **The `α β` rule attains `V`.** From every state and every `k0 > 0`, it meets
transversality and its expected utility converges to `V`. -/
theorem policy_attains (hP : Stochastic P) (hZ : ∀ s, 0 < Z s) (hα : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hβ1 : β < 1) (hB : TB P Z α β B = B) (s0 : S) {k0 : ℝ} (hk0 : 0 < k0) :
    Tendsto (fun n => tail P Z α β (pol α β) (V α β B) n [] s0 k0) atTop (𝓝 0) ∧
    Tendsto (fun n => val P Z α β (pol α β) (fun _ _ => 0) n [] s0 k0) atTop
      (𝓝 (V α β B s0 k0)) := by
  set Kb := |Real.log k0| + Lb Z α β / (1 - α)
  have hKb : Lb Z α β / (1 - α) ≤ Kb := by simp only [Kb]; linarith [abs_nonneg (Real.log k0)]
  have hk0b : |Real.log k0| ≤ Kb := by
    simp only [Kb]
    have : 0 ≤ Lb Z α β / (1 - α) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
    linarith
  set M := |a α β| * Kb + ∑ t, |B t|
  have hbd := fun n => policy_tail (B := B) hP hZ hα hα1 hβ hKb n [] s0 k0 hk0 hk0b
  have hg : Tendsto (fun n => β ^ n * M) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const M
    rwa [zero_mul] at this
  have htv : Tendsto (fun n => tail P Z α β (pol α β) (V α β B) n [] s0 k0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun n => abs_nonneg _) hbd
  refine ⟨htv, ?_⟩
  have hv : ∀ n, val P Z α β (pol α β) (fun _ _ => 0) n [] s0 k0 =
      V α β B s0 k0 - tail P Z α β (pol α β) (V α β B) n [] s0 k0 := by
    intro n
    have h1 := split (P := P) (Z := Z) (α := α) (β := β) (pol α β) (V α β B) n [] s0 k0
    rw [pol_val hP hZ hα hα1 hβ hβ1 hB n [] s0 k0 hk0] at h1
    linarith
  simp_rw [hv]
  have := (tendsto_const_nhds (x := V α β B s0 k0)).sub htv
  rwa [sub_zero] at this

end

end StochasticOptimal

#print axioms StochasticOptimal.log_step
#print axioms StochasticOptimal.B_exists
#print axioms StochasticOptimal.bellman_le
#print axioms StochasticOptimal.bellman_eq
#print axioms StochasticOptimal.val_le
#print axioms StochasticOptimal.limit_le
#print axioms StochasticOptimal.policy_attains
