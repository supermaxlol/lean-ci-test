/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CRRATree
import CRRAValueIteration

/-!
# The Bellman equation of a CRRA tree holder (Stage 1114)

Setting: Stage 1112's tree. Finitely many Markov states, transition weights `π s s'`, output
`Y s > 0`, CRRA utility `u c = c^{1-γ}/(1-γ)` with `γ > 0`, `γ ≠ 1`, and the price-dividend ratio
`q` with `q s = ∑ M s s' (q s' + 1)`. A household with wealth `W` in state `s` consumes
`(1 - σ) W` and puts `σ W` into the tree. The gross return from `s` to `s'` is
`R s s' = (q s' + 1) Y s' / (q s Y s)`.

**Results.**
* `K_eq`: the effective weight `K s = β ∑ π s s' (1 + q s')^γ R s s'^{1-γ}` equals `q s ^ γ`.
  This is the pricing equation of Stage 1112 in another form.
* `bellman_le`: with `V s W = (1 + q s)^γ u W`, every saving fraction `σ ∈ (0, 1)` gives
  `u ((1 - σ) W) + β ∑ π s s' V s' (R s s' σ W) ≤ V s W`.
* `bellman_eq`: equality holds at `σ = q s / (1 + q s)`.
* `holding_attains`: that fraction is exactly holding the share. With `W = θ (q s + 1) Y s` the
  household consumes `θ Y s` and has wealth `θ (q s' + 1) Y s'` in every next state.
* `ratio_pos`: the ratio is positive in any state with a positive transition weight, when
  `β > 0`.
* `val_le`: for every history-dependent saving plan, every horizon and every state, the plan's
  expected utility plus the discounted terminal value `V` is at most `V`.
* `util_le`: for `γ < 1`, every plan's `n`-period expected utility is at most `V`, at every
  horizon.
* `split`, `limit_le`: for any `γ ≠ 1`, a plan whose discounted expected terminal value tends to
  zero (transversality) has limiting utility at most `V`.
* `hold_attains`: the holding plan meets transversality, and its `n`-period expected utility
  converges to `V`. Its terminal part is `M^n (1 + q)`, which shrinks like `b^n`.

So `V` is the value of the holder's problem, and holding the share is optimal: for `γ < 1`
against every plan, for `γ > 1` against every plan meeting transversality.

* `K_eq_needs_fixed_point_NEGATIVE` (NEGATIVE): without the pricing fixed point, the
  effective weight `K` need not equal `q ^ γ`.

**What this closes.** Stage 1112 left open the optimality of holding for `γ ≠ 1`: it had only the
Euler equation. Stage 286 has the Bellman inequality for log utility. This stage gives the same
Bellman inequality, with attainment by holding, for every CRRA level.

**Built on.** Stage 1112 (`T`, `M`, `Hyp`, `ratio_nonneg`), Stage 768 (`bound`, `attain`),
Stage 769 (`val_le`, `limit_le`, `greedy_attains`, here with Markov states), Stage 286 (the
log case, through Stage 1112's `log_case`).

Status: **PROVED.**

**Not claimed here.** For `γ > 1`, plans that violate transversality, as in Stage 769. The
ratio is assumed positive in every state (`ratio_pos` gives this when `β > 0` and every state
has a positive transition weight). Households with different `γ`.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace CRRATreeBellman

open CRRATree

variable {S : Type*} [Fintype S]
variable {β γ b : ℝ} {π : S → S → ℝ} {Y : S → ℝ}

/-- CRRA utility. -/
def u (γ c : ℝ) : ℝ := c ^ (1 - γ) / (1 - γ)

/-- Value coefficient in state `s`. -/
def B (γ : ℝ) (q : S → ℝ) (s : S) : ℝ := (1 + q s) ^ γ

/-- Candidate value of wealth `W` in state `s`. -/
def V (γ : ℝ) (q : S → ℝ) (s : S) (W : ℝ) : ℝ := B γ q s * u γ W

/-- Gross return on the tree from `s` to `s'`. -/
def ret (q Y : S → ℝ) (s s' : S) : ℝ := (q s' + 1) / q s * (Y s' / Y s)

/-- Effective weight on saving in state `s`. -/
def K (β γ : ℝ) (π : S → S → ℝ) (q Y : S → ℝ) (s : S) : ℝ :=
  β * ∑ s', π s s' * B γ q s' * ret q Y s s' ^ (1 - γ)

theorem ret_nonneg (H : Hyp β γ π Y b) {q : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) (s s' : S) :
    0 ≤ ret q Y s s' :=
  mul_nonneg (div_nonneg (by linarith [hq0 s']) (hq0 s)) (div_pos (H.hY s') (H.hY s)).le

theorem term_eq (H : Hyp β γ π Y b) {q : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) {s : S} (hqs : 0 < q s)
    (s' : S) :
    π s s' * B γ q s' * ret q Y s s' ^ (1 - γ) * q s ^ (1 - γ) =
      π s s' * (Y s' / Y s) ^ (1 - γ) * (q s' + 1) := by
  have h1 : 0 < q s' + 1 := by linarith [hq0 s']
  have hY : 0 ≤ Y s' / Y s := (div_pos (H.hY s') (H.hY s)).le
  unfold B ret
  rw [Real.mul_rpow (div_nonneg h1.le hqs.le) hY, Real.div_rpow h1.le hqs.le]
  have hq1 : (q s) ^ (1 - γ) ≠ 0 := (Real.rpow_pos_of_pos hqs _).ne'
  have e : (1 + q s') ^ γ * (q s' + 1) ^ (1 - γ) = q s' + 1 := by
    rw [add_comm 1 (q s'), ← Real.rpow_add h1, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
  calc π s s' * (1 + q s') ^ γ * ((q s' + 1) ^ (1 - γ) / q s ^ (1 - γ) * (Y s' / Y s) ^ (1 - γ)) *
        q s ^ (1 - γ)
      = π s s' * ((1 + q s') ^ γ * (q s' + 1) ^ (1 - γ)) * (Y s' / Y s) ^ (1 - γ) *
          (q s ^ (1 - γ) / q s ^ (1 - γ)) := by ring
    _ = π s s' * (Y s' / Y s) ^ (1 - γ) * (q s' + 1) := by rw [e, div_self hq1]; ring

/-- **The effective weight is `q s ^ γ`.** -/
theorem K_eq (H : Hyp β γ π Y b) {q : S → ℝ} (hq : T β γ π Y q = q) (hq0 : ∀ s, 0 ≤ q s)
    {s : S} (hqs : 0 < q s) : K β γ π q Y s = q s ^ γ := by
  have hp : 0 < q s ^ (1 - γ) := Real.rpow_pos_of_pos hqs _
  have hfix : q s = ∑ s', M β γ π Y s s' * (q s' + 1) := by
    conv_lhs => rw [← hq]
    rfl
  have h1 : K β γ π q Y s * q s ^ (1 - γ) = q s := by
    unfold K
    rw [mul_assoc, Finset.sum_mul]
    conv_rhs => rw [hfix]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [term_eq H hq0 hqs s']
    unfold M
    ring
  have h2 : q s ^ γ * q s ^ (1 - γ) = q s := by
    rw [← Real.rpow_add hqs, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
  exact mul_right_cancel₀ hp.ne' (h1.trans h2.symm)

theorem K_pos (H : Hyp β γ π Y b) {q : S → ℝ} (hq : T β γ π Y q = q) (hq0 : ∀ s, 0 ≤ q s)
    {s : S} (hqs : 0 < q s) : 0 < K β γ π q Y s := by
  rw [K_eq H hq hq0 hqs]
  exact Real.rpow_pos_of_pos hqs _

theorem K_root (H : Hyp β γ π Y b) (hγ : 0 < γ) {q : S → ℝ} (hq : T β γ π Y q = q)
    (hq0 : ∀ s, 0 ≤ q s) {s : S} (hqs : 0 < q s) : K β γ π q Y s ^ (1 / γ) = q s := by
  rw [K_eq H hq hq0 hqs, one_div, Real.rpow_rpow_inv hqs.le hγ.ne']

/-- The left side of the Bellman equation, factored. -/
theorem lhs_eq (H : Hyp β γ π Y b) {q : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) (s : S) {W σ : ℝ}
    (hW : 0 < W) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    u γ ((1 - σ) * W) + β * ∑ s', π s s' * V γ q s' (ret q Y s s' * (σ * W)) =
      W ^ (1 - γ) * (((1 - σ) ^ (1 - γ) + K β γ π q Y s * σ ^ (1 - γ)) / (1 - γ)) := by
  have hterm : ∀ s', π s s' * V γ q s' (ret q Y s s' * (σ * W)) =
      π s s' * B γ q s' * ret q Y s s' ^ (1 - γ) * (σ ^ (1 - γ) * W ^ (1 - γ)) / (1 - γ) := by
    intro s'
    unfold V u
    rw [Real.mul_rpow (ret_nonneg H hq0 s s') (mul_pos hσ0 hW).le,
      Real.mul_rpow hσ0.le hW.le]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_div, ← Finset.sum_mul]
  unfold u K
  rw [Real.mul_rpow (by linarith) hW.le]
  ring

/-- **The Bellman inequality.** No saving fraction beats `V`. -/
theorem bellman_le (H : Hyp β γ π Y b) (hγ : 0 < γ) (hγ1 : γ ≠ 1) {q : S → ℝ}
    (hq : T β γ π Y q = q) (hq0 : ∀ s, 0 ≤ q s) {s : S} (hqs : 0 < q s) {W σ : ℝ}
    (hW : 0 < W) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    u γ ((1 - σ) * W) + β * ∑ s', π s s' * V γ q s' (ret q Y s s' * (σ * W)) ≤ V γ q s W := by
  rw [lhs_eq H hq0 s hW hσ0 hσ1]
  have hb := CRRAValueIteration.bound hγ hγ1 (K_pos H hq hq0 hqs) hσ0 hσ1
  rw [K_root H hγ hq hq0 hqs] at hb
  have hWp : 0 < W ^ (1 - γ) := Real.rpow_pos_of_pos hW _
  calc W ^ (1 - γ) * (((1 - σ) ^ (1 - γ) + K β γ π q Y s * σ ^ (1 - γ)) / (1 - γ))
      ≤ W ^ (1 - γ) * ((1 + q s) ^ γ / (1 - γ)) := mul_le_mul_of_nonneg_left hb hWp.le
    _ = V γ q s W := by unfold V B u; ring

/-- **Attainment.** Saving the fraction `q s / (1 + q s)` meets the bound with equality. -/
theorem bellman_eq (H : Hyp β γ π Y b) (hγ : 0 < γ) {q : S → ℝ}
    (hq : T β γ π Y q = q) (hq0 : ∀ s, 0 ≤ q s) {s : S} (hqs : 0 < q s) {W : ℝ} (hW : 0 < W) :
    0 < q s / (1 + q s) ∧ q s / (1 + q s) < 1 ∧
      u γ ((1 - q s / (1 + q s)) * W) +
        β * ∑ s', π s s' * V γ q s' (ret q Y s s' * (q s / (1 + q s) * W)) = V γ q s W := by
  have ha := CRRAValueIteration.attain hγ (K_pos H hq hq0 hqs)
  rw [K_root H hγ hq hq0 hqs] at ha
  obtain ⟨h0, h1, he⟩ := ha
  refine ⟨h0, h1, ?_⟩
  rw [lhs_eq H hq0 s hW h0 h1, he]
  unfold V B u
  ring

/-- **The optimal fraction is holding the share.** -/
theorem holding_attains (H : Hyp β γ π Y b) {q : S → ℝ} {s : S}
    (hqs : 0 < q s) (θ : ℝ) :
    (1 - q s / (1 + q s)) * (θ * (q s + 1) * Y s) = θ * Y s ∧
      ∀ s', ret q Y s s' * (q s / (1 + q s) * (θ * (q s + 1) * Y s)) =
        θ * (q s' + 1) * Y s' := by
  have h1 : 0 < 1 + q s := by linarith
  have hY := H.hY s
  constructor
  · field_simp
    ring
  · intro s'
    unfold ret
    field_simp
    ring

/-- The ratio is positive in a state with a positive transition weight. -/
theorem ratio_pos (H : Hyp β γ π Y b) (hβ : 0 < β) {q : S → ℝ} (hq : T β γ π Y q = q)
    (hq0 : ∀ s, 0 ≤ q s) {s s' : S} (hπ : 0 < π s s') : 0 < q s := by
  have hfix : q s = ∑ s', M β γ π Y s s' * (q s' + 1) := by
    conv_lhs => rw [← hq]
    rfl
  have hM : 0 < M β γ π Y s s' :=
    mul_pos (mul_pos hβ hπ) (Real.rpow_pos_of_pos (div_pos (H.hY s') (H.hY s)) _)
  have hle : M β γ π Y s s' * (q s' + 1) ≤ ∑ t, M β γ π Y s t * (q t + 1) :=
    Finset.single_le_sum (f := fun t => M β γ π Y s t * (q t + 1))
      (fun t _ => mul_nonneg (M_nonneg H s t) (by linarith [hq0 t])) (Finset.mem_univ s')
  rw [hfix]
  nlinarith [hq0 s']

/-! ## Every history-dependent plan, every horizon -/

/-- `val σ f n h s W`: expected utility of `n` periods of the plan `σ` (a saving fraction after
every history `h`), from state `s` and wealth `W`, plus the discounted terminal value `f`. -/
def val (β γ : ℝ) (π : S → S → ℝ) (q Y : S → ℝ) (σ : List S → ℝ) (f : S → ℝ → ℝ) :
    ℕ → List S → S → ℝ → ℝ
  | 0, _, s, W => f s W
  | n + 1, h, s, W => u γ ((1 - σ h) * W) +
      β * ∑ s', π s s' * val β γ π q Y σ f n (s' :: h) s' (ret q Y s s' * (σ h * W))

theorem ret_pos (H : Hyp β γ π Y b) {q : S → ℝ} (hq : ∀ s, 0 < q s) (s s' : S) :
    0 < ret q Y s s' :=
  mul_pos (div_pos (by linarith [hq s']) (hq s)) (div_pos (H.hY s') (H.hY s))

/-- The value of a plan is monotone in the terminal value. -/
theorem val_mono (H : Hyp β γ π Y b) {q : S → ℝ} (hq : ∀ s, 0 < q s) {σ : List S → ℝ}
    (hσ : ∀ h, 0 < σ h) {f g : S → ℝ → ℝ} (hfg : ∀ s W, 0 < W → f s W ≤ g s W) :
    ∀ n h s W, 0 < W → val β γ π q Y σ f n h s W ≤ val β γ π q Y σ g n h s W := by
  intro n
  induction n with
  | zero => intro h s W hW; exact hfg s W hW
  | succ n ih =>
    intro h s W hW
    simp only [val]
    have : ∑ s', π s s' * val β γ π q Y σ f n (s' :: h) s' (ret q Y s s' * (σ h * W)) ≤
        ∑ s', π s s' * val β γ π q Y σ g n (s' :: h) s' (ret q Y s s' * (σ h * W)) :=
      Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left
        (ih _ _ _ (mul_pos (ret_pos H hq s s') (mul_pos (hσ h) hW))) (H.hπ s s')
    nlinarith [H.hβ]

/-- **No plan beats `V`.** For every history-dependent plan, every horizon, every history and
state, the plan's value with terminal value `V` is at most `V`. -/
theorem val_le (H : Hyp β γ π Y b) (hγ : 0 < γ) (hγ1 : γ ≠ 1) {q : S → ℝ}
    (hT : T β γ π Y q = q) (hq : ∀ s, 0 < q s) {σ : List S → ℝ}
    (hσ : ∀ h, 0 < σ h ∧ σ h < 1) :
    ∀ n h s W, 0 < W → val β γ π q Y σ (V γ q) n h s W ≤ V γ q s W := by
  have hq0 : ∀ s, 0 ≤ q s := fun s => (hq s).le
  intro n
  induction n with
  | zero => intro h s W _; simp [val]
  | succ n ih =>
    intro h s W hW
    simp only [val]
    have hstep : ∑ s', π s s' * val β γ π q Y σ (V γ q) n (s' :: h) s' (ret q Y s s' * (σ h * W)) ≤
        ∑ s', π s s' * V γ q s' (ret q Y s s' * (σ h * W)) :=
      Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left
        (ih _ _ _ (mul_pos (ret_pos H hq s s') (mul_pos (hσ h).1 hW))) (H.hπ s s')
    have hb := bellman_le H hγ hγ1 hT hq0 (hq s) hW (hσ h).1 (hσ h).2
    nlinarith [H.hβ]

omit [Fintype S] in
/-- `V` is nonnegative when `γ < 1`. -/
theorem V_nonneg (hγ1 : γ < 1) {q : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) (s : S) {W : ℝ} (hW : 0 < W) :
    0 ≤ V γ q s W := by
  unfold V B u
  exact mul_nonneg (Real.rpow_nonneg (by linarith [hq0 s]) _)
    (div_nonneg (Real.rpow_nonneg hW.le _) (by linarith))

/-- **For `γ < 1` every plan's `n`-period utility is at most `V`.** -/
theorem util_le (H : Hyp β γ π Y b) (hγ : 0 < γ) (hγ1 : γ < 1) {q : S → ℝ}
    (hT : T β γ π Y q = q) (hq : ∀ s, 0 < q s) {σ : List S → ℝ}
    (hσ : ∀ h, 0 < σ h ∧ σ h < 1) (n : ℕ) (h : List S) (s : S) {W : ℝ} (hW : 0 < W) :
    val β γ π q Y σ (fun _ _ => 0) n h s W ≤ V γ q s W :=
  (val_mono H hq (fun h => (hσ h).1) (fun s _ hW => V_nonneg hγ1 (fun s => (hq s).le) s hW)
    n h s W hW).trans (val_le H hγ hγ1.ne hT hq hσ n h s W hW)

/-! ## Transversality and attainment -/

/-- The discounted expected terminal value alone. -/
def tail (β : ℝ) (π : S → S → ℝ) (q Y : S → ℝ) (σ : List S → ℝ) (f : S → ℝ → ℝ) :
    ℕ → List S → S → ℝ → ℝ
  | 0, _, s, W => f s W
  | n + 1, h, s, W =>
      β * ∑ s', π s s' * tail β π q Y σ f n (s' :: h) s' (ret q Y s s' * (σ h * W))

/-- Expected utility splits into the utility part and the terminal part. -/
theorem split (σ : List S → ℝ) (f : S → ℝ → ℝ) :
    ∀ n h s W, val β γ π q Y σ f n h s W =
      val β γ π q Y σ (fun _ _ => 0) n h s W + tail β π q Y σ f n h s W := by
  intro n
  induction n with
  | zero => intro h s W; simp [val, tail]
  | succ n ih =>
    intro h s W
    simp only [val, tail]
    rw [Finset.sum_congr rfl fun s' _ => by rw [ih]]
    simp only [mul_add, Finset.sum_add_distrib]
    ring

/-- **Plans meeting transversality.** If a plan's discounted expected terminal value `V` tends to
zero and its `n`-period utility converges to `L`, then `L ≤ V`. Any `γ ≠ 1`. -/
theorem limit_le (H : Hyp β γ π Y b) (hγ : 0 < γ) (hγ1 : γ ≠ 1) {q : S → ℝ}
    (hT : T β γ π Y q = q) (hq : ∀ s, 0 < q s) {σ : List S → ℝ}
    (hσ : ∀ h, 0 < σ h ∧ σ h < 1) {h : List S} {s : S} {W L : ℝ} (hW : 0 < W)
    (hL : Tendsto (fun n => val β γ π q Y σ (fun _ _ => 0) n h s W) atTop (𝓝 L))
    (htv : Tendsto (fun n => tail β π q Y σ (V γ q) n h s W) atTop (𝓝 0)) :
    L ≤ V γ q s W := by
  have hsum := hL.add htv
  rw [add_zero] at hsum
  refine le_of_tendsto' hsum fun n => ?_
  rw [← split]
  exact val_le H hγ hγ1 hT hq hσ n h s W hW

/-- The holding plan from state `s0`: save `q s / (1 + q s)` in the current state. -/
def hold (q : S → ℝ) (s0 : S) : List S → ℝ
  | [] => q s0 / (1 + q s0)
  | s' :: _ => q s' / (1 + q s')

/-- Wealth of a holder of share `θ` in state `s`. -/
def wealth (q Y : S → ℝ) (θ : ℝ) (s : S) : ℝ := θ * (q s + 1) * Y s

/-- Iterates of the pricing weights applied to `1 + q`. -/
def e (β γ : ℝ) (π : S → S → ℝ) (q Y : S → ℝ) : ℕ → S → ℝ
  | 0, s => 1 + q s
  | n + 1, s => ∑ s', M β γ π Y s s' * e β γ π q Y n s'

theorem e_bounds (H : Hyp β γ π Y b) {q : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) :
    ∀ n s, 0 ≤ e β γ π q Y n s ∧ e β γ π q Y n s ≤ b ^ n * ∑ t, (1 + q t) := by
  intro n
  induction n with
  | zero =>
    intro s
    refine ⟨by simp only [e]; linarith [hq0 s], ?_⟩
    simp only [e, pow_zero, one_mul]
    exact Finset.single_le_sum (f := fun t => 1 + q t) (fun t _ => by linarith [hq0 t])
      (Finset.mem_univ s)
  | succ n ih =>
    intro s
    simp only [e]
    refine ⟨Finset.sum_nonneg fun s' _ => mul_nonneg (M_nonneg H s s') (ih s').1, ?_⟩
    calc ∑ s', M β γ π Y s s' * e β γ π q Y n s'
        ≤ ∑ s', M β γ π Y s s' * (b ^ n * ∑ t, (1 + q t)) :=
          Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (ih s').2 (M_nonneg H s s')
      _ = (∑ s', M β γ π Y s s') * (b ^ n * ∑ t, (1 + q t)) := by rw [Finset.sum_mul]
      _ ≤ b * (b ^ n * ∑ t, (1 + q t)) := by
          apply mul_le_mul_of_nonneg_right (H.hrow s)
          exact mul_nonneg (pow_nonneg H.hb0 _)
            (Finset.sum_nonneg fun t _ => by linarith [hq0 t])
      _ = b ^ (n + 1) * ∑ t, (1 + q t) := by ring

theorem e_tendsto (H : Hyp β γ π Y b) {q : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) (s : S) :
    Tendsto (fun n => e β γ π q Y n s) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => b ^ n * ∑ t, (1 + q t)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one H.hb0 H.hb1).mul_const (∑ t, (1 + q t))
    rwa [zero_mul] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun n => (e_bounds H hq0 n s).1) (fun n => (e_bounds H hq0 n s).2)

theorem V_wealth {q : S → ℝ} (hq0 : ∀ s, 0 ≤ q s) (H : Hyp β γ π Y b) {θ : ℝ} (hθ : 0 < θ)
    (s : S) :
    V γ q s (wealth q Y θ s) = θ ^ (1 - γ) * Y s ^ (1 - γ) / (1 - γ) * (1 + q s) := by
  have h1 : 0 < q s + 1 := by linarith [hq0 s]
  unfold V B u wealth
  rw [Real.mul_rpow (mul_pos hθ h1).le (H.hY s).le, Real.mul_rpow hθ.le h1.le]
  have e2 : (1 + q s) ^ γ * (q s + 1) ^ (1 - γ) = 1 + q s := by
    rw [add_comm 1 (q s), ← Real.rpow_add h1, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
  calc (1 + q s) ^ γ * (θ ^ (1 - γ) * (q s + 1) ^ (1 - γ) * Y s ^ (1 - γ) / (1 - γ))
      = ((1 + q s) ^ γ * (q s + 1) ^ (1 - γ)) * θ ^ (1 - γ) * Y s ^ (1 - γ) / (1 - γ) := by ring
    _ = _ := by rw [e2]; ring

/-- Under the holding plan, wealth moves from `wealth θ s` to `wealth θ s'`. -/
theorem hold_next (H : Hyp β γ π Y b) {q : S → ℝ} (hq : ∀ s, 0 < q s) {θ : ℝ} (s s' : S) :
    ret q Y s s' * (q s / (1 + q s) * wealth q Y θ s) = wealth q Y θ s' :=
  (holding_attains H (hq s) θ).2 s'

/-- The holding plan's terminal part is `θ^{1-γ} Y s^{1-γ} e n s / (1-γ)`. -/
theorem hold_tail (H : Hyp β γ π Y b) {q : S → ℝ} (hq : ∀ s, 0 < q s) {θ : ℝ} (hθ : 0 < θ)
    {σ : List S → ℝ} (hσ : ∀ h s', σ (s' :: h) = q s' / (1 + q s')) :
    ∀ n h s, σ h = q s / (1 + q s) →
      tail β π q Y σ (V γ q) n h s (wealth q Y θ s) =
        θ ^ (1 - γ) * Y s ^ (1 - γ) / (1 - γ) * e β γ π q Y n s := by
  have hq0 : ∀ s, 0 ≤ q s := fun s => (hq s).le
  intro n
  induction n with
  | zero => intro h s _; simp only [tail, e]; exact V_wealth hq0 H hθ s
  | succ n ih =>
    intro h s hs
    simp only [tail, e]
    rw [hs]
    rw [Finset.sum_congr rfl fun s' _ => by rw [hold_next H hq s s', ih (s' :: h) s' (hσ h s')]]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    unfold M
    rw [Real.div_rpow (H.hY s').le (H.hY s).le]
    have hYs : Y s ^ (1 - γ) ≠ 0 := (Real.rpow_pos_of_pos (H.hY s) _).ne'
    field_simp

/-- Under the holding plan, expected utility plus terminal `V` is exactly `V`. -/
theorem hold_val (H : Hyp β γ π Y b) (hγ : 0 < γ) {q : S → ℝ} (hT : T β γ π Y q = q)
    (hq : ∀ s, 0 < q s) {θ : ℝ} (hθ : 0 < θ) {σ : List S → ℝ}
    (hσ : ∀ h s', σ (s' :: h) = q s' / (1 + q s')) :
    ∀ n h s, σ h = q s / (1 + q s) →
      val β γ π q Y σ (V γ q) n h s (wealth q Y θ s) = V γ q s (wealth q Y θ s) := by
  have hq0 : ∀ s, 0 ≤ q s := fun s => (hq s).le
  intro n
  induction n with
  | zero => intro h s _; simp [val]
  | succ n ih =>
    intro h s hs
    simp only [val]
    rw [hs]
    have hW : 0 < wealth q Y θ s :=
      mul_pos (mul_pos hθ (by linarith [hq s])) (H.hY s)
    have heq := (bellman_eq H hγ hT hq0 (hq s) hW).2.2
    rw [← heq]
    congr 2
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [hold_next H hq s s', ih (s' :: h) s' (hσ h s')]

/-- **Holding attains `V`.** From state `s0` with share `θ > 0`, the holding plan's `n`-period
expected utility converges to `V s0 (wealth θ s0)`, and it meets transversality. -/
theorem hold_attains (H : Hyp β γ π Y b) (hγ : 0 < γ) {q : S → ℝ} (hT : T β γ π Y q = q)
    (hq : ∀ s, 0 < q s) {θ : ℝ} (hθ : 0 < θ) (s0 : S) :
    Tendsto (fun n => tail β π q Y (hold q s0) (V γ q) n [] s0 (wealth q Y θ s0)) atTop (𝓝 0) ∧
    Tendsto (fun n => val β γ π q Y (hold q s0) (fun _ _ => 0) n [] s0 (wealth q Y θ s0)) atTop
      (𝓝 (V γ q s0 (wealth q Y θ s0))) := by
  have hq0 : ∀ s, 0 ≤ q s := fun s => (hq s).le
  have hσ : ∀ h s', hold q s0 (s' :: h) = q s' / (1 + q s') := fun _ _ => rfl
  have ht : ∀ n, tail β π q Y (hold q s0) (V γ q) n [] s0 (wealth q Y θ s0) =
      θ ^ (1 - γ) * Y s0 ^ (1 - γ) / (1 - γ) * e β γ π q Y n s0 :=
    fun n => hold_tail H hq hθ hσ n [] s0 rfl
  have htv : Tendsto (fun n => tail β π q Y (hold q s0) (V γ q) n [] s0 (wealth q Y θ s0))
      atTop (𝓝 0) := by
    simp_rw [ht]
    have := (e_tendsto H hq0 s0).const_mul (θ ^ (1 - γ) * Y s0 ^ (1 - γ) / (1 - γ))
    rwa [mul_zero] at this
  refine ⟨htv, ?_⟩
  have hv : ∀ n, val β γ π q Y (hold q s0) (fun _ _ => 0) n [] s0 (wealth q Y θ s0) =
      V γ q s0 (wealth q Y θ s0) -
        tail β π q Y (hold q s0) (V γ q) n [] s0 (wealth q Y θ s0) := by
    intro n
    have h1 := split (β := β) (γ := γ) (π := π) (q := q) (Y := Y) (hold q s0) (V γ q) n [] s0
      (wealth q Y θ s0)
    rw [hold_val H hγ hT hq hθ hσ n [] s0 rfl] at h1
    linarith
  simp_rw [hv]
  have := (tendsto_const_nhds (x := V γ q s0 (wealth q Y θ s0))).sub htv
  rwa [sub_zero] at this

/-- NEGATIVE. Drop the pricing fixed point in `K_eq`.
There is one state. Take `β = 1 / 2`, `γ = 2`, `π = Y = 1` and `q = 1 / 10`.
The hypotheses hold with `b = 1 / 2`. The ratio is positive.
It is not a fixed point. The effective weight is `11 / 200`, not `q ^ γ = 1 / 100`. -/
theorem K_eq_needs_fixed_point_NEGATIVE :
    Hyp (1 / 2) 2 (fun _ _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ)) (1 / 2) ∧
      (∀ s : Unit, 0 ≤ (fun _ : Unit => (1 / 10 : ℝ)) s) ∧
      0 < (fun _ : Unit => (1 / 10 : ℝ)) () ∧
      ¬ T (1 / 2) 2 (fun _ _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 : ℝ))
          (fun _ : Unit => (1 / 10 : ℝ)) = (fun _ : Unit => (1 / 10 : ℝ)) ∧
      K (1 / 2) 2 (fun _ _ : Unit => (1 : ℝ)) (fun _ : Unit => (1 / 10 : ℝ))
          (fun _ : Unit => (1 : ℝ)) () ≠
        ((fun _ : Unit => (1 / 10 : ℝ)) ()) ^ (2 : ℝ) := by
  have hK : K (1 / 2) 2 (fun _ _ : Unit => (1 : ℝ))
      (fun _ : Unit => (1 / 10 : ℝ)) (fun _ : Unit => (1 : ℝ)) () = 11 / 200 := by
    norm_num [K, B, ret, Real.rpow_two, Real.rpow_neg_one,
      show (1 : ℝ) - 2 = -1 by norm_num]
  refine ⟨⟨by norm_num, fun s s' => by norm_num, fun s => one_pos, by norm_num,
    by norm_num, fun s => by simp [M]⟩, fun s => by norm_num, by norm_num, ?_, ?_⟩
  · intro h
    have h' := congrFun h ()
    norm_num [T, M] at h'
  · rw [hK, Real.rpow_two]
    norm_num

end CRRATreeBellman

#print axioms CRRATreeBellman.K_eq_needs_fixed_point_NEGATIVE
#print axioms CRRATreeBellman.K_eq
#print axioms CRRATreeBellman.bellman_le
#print axioms CRRATreeBellman.bellman_eq
#print axioms CRRATreeBellman.holding_attains
#print axioms CRRATreeBellman.ratio_pos
#print axioms CRRATreeBellman.val_le
#print axioms CRRATreeBellman.util_le
#print axioms CRRATreeBellman.limit_le
#print axioms CRRATreeBellman.hold_attains
