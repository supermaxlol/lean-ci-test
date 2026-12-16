/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import RamseyDecentral
import NonStationaryEquilibrium

/-!
# Decentralising the optimum with any concave utility (Stage 1119)

Stage 1002 decentralised the optimal path through ownership, wages and returns, but only for
log utility. Stage 1038's Class B (bounded, strictly concave, nondecreasing utility) gave a
unique, generally non-stationary planner optimum, and left it a planner's optimum only. This
stage replaces the log argument by one that uses only a supergradient of the utility at each
date, so it covers every concave utility, differentiable or not.

**Results.**
* `tele_eq`, `gain_tele`: for any prices `R_t, w_t`, any concave `u` with supergradients `d_t ≥ 0`
  at the plan's consumption meeting the Euler equation `d_t = β R_{t+1} d_{t+1}`, every other
  plan (whose consumption is at most its budget) gains at most `β^T d_T (a_{T+1} - a'_{T+1})`
  in discounted utility up to date `T`.
* `household_optimal`: with transversality `β^T d_T a_{T+1} → 0`, no plan with nonnegative
  holdings and convergent utility beats it. The household's problem at given prices is solved.
* `planner_budget`: by concavity of `f` (Stage 979's `fK_concave`), every feasible planner plan
  consumes at most the budget at the prices `R(k_t)`, `w(k_t)` of a positive path `k`.
* `planner_is_equilibrium`: a positive path with such Euler supergradients and transversality
  is optimal for the household that holds it, at the prices it generates; goods clear (Stage
  1002's `household_cons_eq`). The optimum is a competitive equilibrium.
* `equilibrium_is_planner`: the same conditions make the path optimal for the planner among all
  feasible plans (Stage 996's `feasibleInf`, value `valueInf`).
* `equilibrium_is_optimum`: in Stage 1038's Class B, such an equilibrium is the unique optimum
  of Stage 1021, and it is non-stationary exactly when `g(K_0) ≠ K_0`.
* `convex_utility_not_optimal_NEGATIVE` (NEGATIVE): at the witness prices, with every other
  `planner_is_equilibrium` hypothesis kept and the supergradient hypothesis dropped, convex
  utility `u y = y ^ 2` makes a deviating household plan strictly better. Concavity, through
  the supergradient inequality, cannot be dropped.

**What this closes.** The decentralisation half of Stage 1038's Class B, and the extension of
Stage 1002 from log utility to any concave utility.

**Built on.** Stage 1002 (`hcons`, `budget_resources`, `household_cons_eq`, its telescoping
method), Stage 979 (`fK`, `fK_concave`), Stage 996 (`feasibleInf`, `valueInf`), Stage 1021
(`tendsto_partial`, `optimal_unique`), Stage 1038 (`optimal_nonstationary`).

Status: **PARTIAL.** Planner optimum and competitive equilibrium coincide whenever the Euler
supergradients and transversality hold. That the Class B optimum has such supergradients
(an envelope theorem at an interior optimum) is not proved here.
`planner_is_equilibrium_witness` inhabits the supergradient, Euler and transversality
hypotheses jointly at concrete numbers. Its utility is unbounded below, so it is not a
Class B utility and does not inhabit `equilibrium_is_optimum`.

**Not claimed here.** Existence of Euler supergradients for the Class B optimum. Interiority of
the optimum. The endogenous labour and share dynamics of Stages 1014-1021.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace ConcaveDecentral
open RamseyDecentral RamseyConcave RamseyBounded DepreciationGolden WageGrant ModifiedGoldenRule

/-! ## The household at given prices -/

/-- **The budget telescopes against Euler supergradients.** -/
theorem tele_eq (β : ℝ) (R w a a' d : ℕ → ℝ) (h0 : a' 0 = a 0)
    (heu : ∀ t, d t = β * R (t + 1) * d (t + 1)) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * d t * (hcons R w a' t - hcons R w a t) =
      β ^ T * d T * (a (T + 1) - a' (T + 1)) := by
  induction T with
  | zero => simp only [zero_add, range_one, sum_singleton, pow_zero, hcons, h0]; ring
  | succ T ih =>
    rw [sum_range_succ, ih, heu T]
    unfold hcons
    ring

theorem gain_tele (β : ℝ) (hβ : 0 ≤ β) (u : ℝ → ℝ) (R w a a' d c' : ℕ → ℝ) (h0 : a' 0 = a 0)
    (hle : ∀ t, c' t ≤ hcons R w a' t)
    (hsg : ∀ t, u (c' t) ≤ u (hcons R w a t) + d t * (c' t - hcons R w a t))
    (hd : ∀ t, 0 ≤ d t) (heu : ∀ t, d t = β * R (t + 1) * d (t + 1)) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * (u (c' t) - u (hcons R w a t)) ≤
      β ^ T * d T * (a (T + 1) - a' (T + 1)) := by
  rw [← tele_eq β R w a a' d h0 heu T]
  refine sum_le_sum fun t _ => ?_
  have hb : 0 ≤ β ^ t := pow_nonneg hβ t
  have h1 : d t * (c' t - hcons R w a t) ≤ d t * (hcons R w a' t - hcons R w a t) :=
    mul_le_mul_of_nonneg_left (by linarith [hle t]) (hd t)
  have h2 := hsg t
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hb

/-- **The household's optimum at given prices, for any concave utility.** -/
theorem household_optimal (β : ℝ) (hβ : 0 ≤ β) (u : ℝ → ℝ) (R w a a' d c' : ℕ → ℝ)
    (h0 : a' 0 = a 0) (ha' : ∀ t, 0 ≤ a' t) (hle : ∀ t, c' t ≤ hcons R w a' t)
    (hsg : ∀ t, u (c' t) ≤ u (hcons R w a t) + d t * (c' t - hcons R w a t))
    (hd : ∀ t, 0 ≤ d t) (heu : ∀ t, d t = β * R (t + 1) * d (t + 1))
    (htvc : Tendsto (fun T : ℕ => β ^ T * d T * a (T + 1)) atTop (𝓝 0)) (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * u (hcons R w a t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * u (c' t)) atTop (𝓝 U')) :
    U' ≤ U := by
  have hD : Tendsto (fun T : ℕ => ∑ t ∈ range (T + 1), β ^ t *
      (u (c' t) - u (hcons R w a t))) atTop (𝓝 (U' - U)) := by
    have h := (hU'.comp (tendsto_add_atTop_nat 1)).sub (hU.comp (tendsto_add_atTop_nat 1))
    refine h.congr (fun T => ?_)
    simp only [Function.comp, ← sum_sub_distrib, mul_sub]
  have := le_of_tendsto_of_tendsto' hD htvc fun T => by
    have hg := gain_tele β hβ u R w a a' d c' h0 hle hsg hd heu T
    have : β ^ T * d T * (a (T + 1) - a' (T + 1)) ≤ β ^ T * d T * a (T + 1) := by
      have := mul_nonneg (pow_nonneg hβ T) (hd T)
      nlinarith [ha' (T + 1)]
    linarith
  linarith

/-! ## Planner and market -/

/-- The prices a capital path generates. -/
def Rp (α A δ : ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ := rgross α A δ (k t)
def wp (α A : ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ := wage α A (k t)

/-- **A planner plan consumes at most its budget at the path's prices.** -/
theorem planner_budget {α A δ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) {k q : ℕ → ℝ}
    (hk : ∀ t, 0 < k t) (hq : ∀ t, 0 ≤ q t) (t : ℕ) :
    fK α A δ (q t) - q (t + 1) ≤ hcons (Rp α A δ k) (wp α A k) q t := by
  unfold hcons Rp wp
  rcases (hq t).lt_or_eq with h | h
  · have hc := fK_concave α A δ (q t) (k t) hα hα1 hA h (hk t)
    have hb := budget_resources α A δ (k t) (hk t)
    nlinarith
  · rw [← h]
    have hf : fK α A δ 0 = 0 := by unfold fK; rw [Real.zero_rpow hα.ne']; ring
    have hw : 0 ≤ wage α A (k t) := by
      unfold wage
      have := Real.rpow_pos_of_pos (hk t) α
      have : 0 ≤ 1 - α := by linarith
      positivity
    rw [hf]
    linarith

/-- **The optimum is a competitive equilibrium.** Holding the whole stock is the household's
optimal plan at the prices the path generates, and goods clear. -/
theorem planner_is_equilibrium {α A δ β : ℝ} (hβ : 0 ≤ β) (u : ℝ → ℝ) {k d : ℕ → ℝ}
    (hk : ∀ t, 0 < k t)
    (hsg : ∀ t x, 0 ≤ x → u x ≤ u (RamseySufficient.cons α A δ k t) + d t * (x - RamseySufficient.cons α A δ k t))
    (hd : ∀ t, 0 ≤ d t) (heu : ∀ t, d t = β * Rp α A δ k (t + 1) * d (t + 1))
    (htvc : Tendsto (fun T : ℕ => β ^ T * d T * k (T + 1)) atTop (𝓝 0))
    {a' : ℕ → ℝ} (h0 : a' 0 = k 0) (ha' : ∀ t, 0 ≤ a' t)
    (hc' : ∀ t, 0 ≤ hcons (Rp α A δ k) (wp α A k) a' t) (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * u (RamseySufficient.cons α A δ k t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n,
      β ^ t * u (hcons (Rp α A δ k) (wp α A k) a' t)) atTop (𝓝 U')) :
    U' ≤ U ∧ ∀ t, hcons (Rp α A δ k) (wp α A k) k t = RamseySufficient.cons α A δ k t := by
  have hce : ∀ t, hcons (Rp α A δ k) (wp α A k) k t = RamseySufficient.cons α A δ k t :=
    household_cons_eq α A δ k hk
  refine ⟨?_, hce⟩
  refine household_optimal β hβ u (Rp α A δ k) (wp α A k) k a' d
    (hcons (Rp α A δ k) (wp α A k) a') h0 ha' (fun t => le_rfl) (fun t => ?_) hd heu htvc
    U U' (by simpa only [hce] using hU) hU'
  rw [hce]
  exact hsg t _ (hc' t)

/-- **The equilibrium is the planner's optimum.** -/
theorem equilibrium_is_planner {α A δ β : ℝ} (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A)
    (hβ : 0 ≤ β) (u : ℝ → ℝ) {k d : ℕ → ℝ}
    (hk : ∀ t, 0 < k t)
    (hsg : ∀ t x, 0 ≤ x → u x ≤ u (RamseySufficient.cons α A δ k t) + d t * (x - RamseySufficient.cons α A δ k t))
    (hd : ∀ t, 0 ≤ d t) (heu : ∀ t, d t = β * Rp α A δ k (t + 1) * d (t + 1))
    (htvc : Tendsto (fun T : ℕ => β ^ T * d T * k (T + 1)) atTop (𝓝 0))
    {q : ℕ → ℝ} (h0 : q 0 = k 0) (hq : ∀ t, 0 ≤ q t)
    (hqf : ∀ t, q (t + 1) ≤ fK α A δ (q t)) (U U' : ℝ)
    (hU : Tendsto (fun n => ∑ t ∈ range n, β ^ t * u (RamseySufficient.cons α A δ k t)) atTop (𝓝 U))
    (hU' : Tendsto (fun n => ∑ t ∈ range n, β ^ t * u (RamseySufficient.cons α A δ q t)) atTop (𝓝 U')) :
    U' ≤ U := by
  have hce : ∀ t, hcons (Rp α A δ k) (wp α A k) k t = RamseySufficient.cons α A δ k t :=
    household_cons_eq α A δ k hk
  refine household_optimal β hβ u (Rp α A δ k) (wp α A k) k q d (RamseySufficient.cons α A δ q) h0 hq
    (fun t => planner_budget hα hα1 hA hk hq t) (fun t => ?_) hd heu htvc U U'
    (by simpa only [hce] using hU) hU'
  rw [hce]
  exact hsg t _ (by unfold RamseySufficient.cons; linarith [hqf t])

/-! ## Stage 1038's Class B -/

open InfiniteOptimal HorizonOptimal

/-- **In Class B, an equilibrium is the unique optimum.** A positive feasible path from `K_0`
with Euler supergradients and transversality is Stage 1021's unique optimum, and it is
non-stationary exactly when `g(K_0) ≠ K_0`. -/
theorem equilibrium_is_optimum (P : Model) (hα : 0 < P.α)
    (hconc : StrictConcaveOn ℝ (Set.Icc 0 P.M) P.u)
    (hmono : MonotoneOn P.u (Set.Icc 0 P.M)) (hβ : 0 < P.β) {k d : ℕ → ℝ}
    (hkf : k ∈ feasibleInf P.α P.A P.δ P.K0) (hk : ∀ t, 0 < k t)
    (hsg : ∀ t x, 0 ≤ x → P.u x ≤ P.u (RamseySufficient.cons P.α P.A P.δ k t) + d t * (x - RamseySufficient.cons P.α P.A P.δ k t))
    (hd : ∀ t, 0 ≤ d t) (heu : ∀ t, d t = P.β * Rp P.α P.A P.δ k (t + 1) * d (t + 1))
    (htvc : Tendsto (fun T : ℕ => P.β ^ T * d T * k (T + 1)) atTop (𝓝 0)) :
    (∀ q ∈ feasibleInf P.α P.A P.δ P.K0,
        valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u k) ∧
      (∀ p ∈ feasibleInf P.α P.A P.δ P.K0,
        (∀ q ∈ feasibleInf P.α P.A P.δ P.K0,
          valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u p) → p = k) ∧
      ((¬ ∀ t, k t = P.K0) ↔ InfiniteOptimal.pol P (P.proj P.K0) ≠ P.K0) := by
  have hopt : ∀ q ∈ feasibleInf P.α P.A P.δ P.K0,
      valueInf P.α P.A P.δ P.β P.u q ≤ valueInf P.α P.A P.δ P.β P.u k := by
    intro q hq
    have hq0 : ∀ t, 0 ≤ q t := by
      intro t
      cases t with
      | zero => rw [hq.1]; exact P.hK0
      | succ t => exact (hq.2 t).1
    exact equilibrium_is_planner hα P.hα1 P.hA P.hβ0 P.u hk hsg hd heu htvc
      (by rw [hq.1, hkf.1]) hq0 (fun t => (hq.2 t).2) _ _ (tendsto_partial P k)
      (tendsto_partial P q)
  obtain ⟨p, -, -, huniq, hiff⟩ := NonStationaryEquilibrium.optimal_nonstationary P hconc hmono hβ
  have hkp : k = p := huniq k hkf hopt
  subst hkp
  exact ⟨hopt, fun q hq hqopt => huniq q hq hqopt, hiff⟩

/-- **Non-vacuity witness.** The supergradient, Euler and transversality hypotheses hold
jointly. Capital share `α = 1 / 2`, productivity `A = 2`, depreciation `δ = 1 / 2`.
Discount factor `β = 2 / 3`. Capital path `k t = 1` at every date.
Consumption is `3 / 2` at every date. Utility is `u y = 4 y - y ^ 2`.
It is strictly concave. Its supergradient at `3 / 2` is `d t = 1`.
The gross return is `3 / 2`, so `β * R = 1` and the Euler equation holds.
Transversality holds since `(2 / 3) ^ T` tends to `0`.
The household alternative is the same constant path `a' t = 1`.
Both discounted utility sums equal `45 / 4`.
This utility is unbounded below. It is not a Class B bounded utility.
So this witness does not inhabit `equilibrium_is_optimum`.
Existence of Euler supergradients for the Class B optimum stays OPEN. -/
theorem planner_is_equilibrium_witness :
    ∃ U U' : ℝ,
      0 ≤ (2 / 3 : ℝ) ∧
      (∀ t, 0 < (fun _ : ℕ => (1 : ℝ)) t) ∧
      (∀ t x, 0 ≤ x →
        (fun y : ℝ => 4 * y - y ^ 2) x ≤
          (fun y : ℝ => 4 * y - y ^ 2)
              (RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t) +
            (fun _ : ℕ => (1 : ℝ)) t *
              (x - RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t)) ∧
      (∀ t, 0 ≤ (fun _ : ℕ => (1 : ℝ)) t) ∧
      (∀ t, (fun _ : ℕ => (1 : ℝ)) t =
        (2 / 3 : ℝ) * Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) (t + 1) *
          (fun _ : ℕ => (1 : ℝ)) (t + 1)) ∧
      Tendsto (fun T : ℕ => (2 / 3 : ℝ) ^ T * (fun _ : ℕ => (1 : ℝ)) T *
        (fun _ : ℕ => (1 : ℝ)) (T + 1)) atTop (𝓝 0) ∧
      (fun _ : ℕ => (1 : ℝ)) 0 = (fun _ : ℕ => (1 : ℝ)) 0 ∧
      (∀ t, 0 ≤ (fun _ : ℕ => (1 : ℝ)) t) ∧
      (∀ t, 0 ≤ hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
        (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ))) (fun _ : ℕ => (1 : ℝ)) t) ∧
      Tendsto (fun n => ∑ t ∈ range n, (2 / 3 : ℝ) ^ t *
        (fun y : ℝ => 4 * y - y ^ 2)
          (RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t))
        atTop (𝓝 U) ∧
      Tendsto (fun n => ∑ t ∈ range n, (2 / 3 : ℝ) ^ t *
        (fun y : ℝ => 4 * y - y ^ 2)
          (hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
            (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ))) (fun _ : ℕ => (1 : ℝ)) t))
        atTop (𝓝 U') ∧
      U' ≤ U ∧
      ∀ t, hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
          (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ))) (fun _ : ℕ => (1 : ℝ)) t =
        RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t := by
  have hconsVal : ∀ t, RamseySufficient.cons (1 / 2) 2 (1 / 2)
      (fun _ : ℕ => (1 : ℝ)) t = 3 / 2 := by
    intro t
    unfold RamseySufficient.cons fK
    norm_num
  have hRp : ∀ t, Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t = 3 / 2 := by
    intro t
    unfold Rp rgross mpk
    norm_num
  have hwp : ∀ t, wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ)) t = 1 := by
    intro t
    unfold wp wage
    norm_num
  have hhcons : ∀ t, hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
      (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ))) (fun _ : ℕ => (1 : ℝ)) t = 3 / 2 := by
    intro t
    unfold hcons
    rw [hRp t, hwp t]
    norm_num
  have hβ : 0 ≤ (2 / 3 : ℝ) := by norm_num
  have hk : ∀ t, 0 < (fun _ : ℕ => (1 : ℝ)) t := fun _ => by norm_num
  have hsg : ∀ t x, 0 ≤ x →
      (fun y : ℝ => 4 * y - y ^ 2) x ≤
        (fun y : ℝ => 4 * y - y ^ 2)
            (RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t) +
          (fun _ : ℕ => (1 : ℝ)) t *
            (x - RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t) := by
    intro t x _
    rw [hconsVal t]
    show 4 * x - x ^ 2 ≤ 4 * (3 / 2) - (3 / 2 : ℝ) ^ 2 + 1 * (x - 3 / 2)
    nlinarith [sq_nonneg (x - 3 / 2)]
  have hd : ∀ t, 0 ≤ (fun _ : ℕ => (1 : ℝ)) t := fun _ => by norm_num
  have heu : ∀ t, (fun _ : ℕ => (1 : ℝ)) t =
      (2 / 3 : ℝ) * Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) (t + 1) *
        (fun _ : ℕ => (1 : ℝ)) (t + 1) := by
    intro t
    rw [hRp (t + 1)]
    norm_num
  have htvc : Tendsto (fun T : ℕ => (2 / 3 : ℝ) ^ T * (fun _ : ℕ => (1 : ℝ)) T *
      (fun _ : ℕ => (1 : ℝ)) (T + 1)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (2 / 3 : ℝ) < 1 by norm_num)
    simpa using h
  have hgeo : Tendsto (fun n => ∑ t ∈ range n, (2 / 3 : ℝ) ^ t * (15 / 4 : ℝ))
      atTop (𝓝 (45 / 4)) := by
    have h := ((hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (2 / 3 : ℝ) < 1 by norm_num)).mul_right (15 / 4 : ℝ)).tendsto_sum_nat
    norm_num at h
    exact h
  have hU : Tendsto (fun n => ∑ t ∈ range n, (2 / 3 : ℝ) ^ t *
      (fun y : ℝ => 4 * y - y ^ 2)
        (RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t))
      atTop (𝓝 (45 / 4)) := by
    refine hgeo.congr fun n => ?_
    exact sum_congr rfl fun t _ => by rw [hconsVal t]; norm_num
  have hU' : Tendsto (fun n => ∑ t ∈ range n, (2 / 3 : ℝ) ^ t *
      (fun y : ℝ => 4 * y - y ^ 2)
        (hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
          (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ))) (fun _ : ℕ => (1 : ℝ)) t))
      atTop (𝓝 (45 / 4)) := by
    refine hgeo.congr fun n => ?_
    exact sum_congr rfl fun t _ => by rw [hhcons t]; norm_num
  have hc' : ∀ t, 0 ≤ hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
      (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ))) (fun _ : ℕ => (1 : ℝ)) t := by
    intro t
    rw [hhcons t]
    norm_num
  have hmain := planner_is_equilibrium (α := (1 / 2 : ℝ)) (A := (2 : ℝ))
    (δ := (1 / 2 : ℝ)) (β := (2 / 3 : ℝ)) hβ (fun y : ℝ => 4 * y - y ^ 2)
    (k := fun _ : ℕ => (1 : ℝ)) (d := fun _ : ℕ => (1 : ℝ)) hk hsg hd heu htvc
    (a' := fun _ : ℕ => (1 : ℝ)) rfl hd hc' (45 / 4) (45 / 4) hU hU'
  exact ⟨45 / 4, 45 / 4, hβ, hk, hsg, hd, heu, htvc, rfl, hd, hc', hU, hU',
    hmain.1, hmain.2⟩

/-- **NEGATIVE: without the supergradient inequality the path is not optimal.**
The numbers are the witness numbers. Capital share `α = 1 / 2`, productivity `A = 2`,
depreciation `δ = 1 / 2`, discounting `β = 2 / 3`, capital path `k t = 1`.
Consumption on the path is `3 / 2`. The gross return is `3 / 2`. The wage is `1`.
Utility is now convex, `u y = y ^ 2`. The candidate supergradient is `d t = 1`.
It meets the Euler equation. Transversality holds.
But the supergradient inequality fails at `x = 2`.
The household instead holds `1 / 2` from date `1` on. It consumes `2`, then `5 / 4`.
Its discounted utility is `57 / 8`. The path gives `27 / 4`.
So the deviating plan is strictly better. -/
theorem convex_utility_not_optimal_NEGATIVE :
    ∃ U U' : ℝ,
      0 ≤ (2 / 3 : ℝ) ∧
      (∀ t, 0 < (fun _ : ℕ => (1 : ℝ)) t) ∧
      ¬ (∀ t x, 0 ≤ x →
        (fun y : ℝ => y ^ 2) x ≤
          (fun y : ℝ => y ^ 2)
              (RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t) +
            (fun _ : ℕ => (1 : ℝ)) t *
              (x - RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t)) ∧
      (∀ t, 0 ≤ (fun _ : ℕ => (1 : ℝ)) t) ∧
      (∀ t, (fun _ : ℕ => (1 : ℝ)) t =
        (2 / 3 : ℝ) * Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) (t + 1) *
          (fun _ : ℕ => (1 : ℝ)) (t + 1)) ∧
      Tendsto (fun T : ℕ => (2 / 3 : ℝ) ^ T * (fun _ : ℕ => (1 : ℝ)) T *
        (fun _ : ℕ => (1 : ℝ)) (T + 1)) atTop (𝓝 0) ∧
      (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) 0 = (fun _ : ℕ => (1 : ℝ)) 0 ∧
      (∀ t, 0 ≤ (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) t) ∧
      (∀ t, 0 ≤ hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
        (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ)))
        (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) t) ∧
      Tendsto (fun n => ∑ t ∈ range n, (2 / 3 : ℝ) ^ t *
        (fun y : ℝ => y ^ 2)
          (RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t))
        atTop (𝓝 U) ∧
      Tendsto (fun n => ∑ t ∈ range n, (2 / 3 : ℝ) ^ t *
        (fun y : ℝ => y ^ 2)
          (hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
            (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ)))
            (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) t))
        atTop (𝓝 U') ∧
      U < U' := by
  have hconsVal : ∀ t, RamseySufficient.cons (1 / 2) 2 (1 / 2)
      (fun _ : ℕ => (1 : ℝ)) t = 3 / 2 := by
    intro t
    unfold RamseySufficient.cons fK
    norm_num
  have hRp : ∀ t, Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t = 3 / 2 := by
    intro t
    unfold Rp rgross mpk
    norm_num
  have hwp : ∀ t, wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ)) t = 1 := by
    intro t
    unfold wp wage
    norm_num
  have hhcons' : ∀ t, hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
      (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ)))
      (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) t =
      if t = 0 then 2 else 5 / 4 := by
    intro t
    unfold hcons
    rw [hRp t, hwp t]
    cases t <;> simp <;> norm_num
  have hβ : 0 ≤ (2 / 3 : ℝ) := by norm_num
  have hk : ∀ t, 0 < (fun _ : ℕ => (1 : ℝ)) t := fun _ => by norm_num
  have hsg : ¬ (∀ t x, 0 ≤ x →
      (fun y : ℝ => y ^ 2) x ≤
        (fun y : ℝ => y ^ 2)
            (RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t) +
          (fun _ : ℕ => (1 : ℝ)) t *
            (x - RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t)) := by
    intro hbad
    have h := hbad 0 2 (by norm_num)
    rw [hconsVal 0] at h
    norm_num at h
  have hd : ∀ t, 0 ≤ (fun _ : ℕ => (1 : ℝ)) t := fun _ => by norm_num
  have heu : ∀ t, (fun _ : ℕ => (1 : ℝ)) t =
      (2 / 3 : ℝ) * Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) (t + 1) *
        (fun _ : ℕ => (1 : ℝ)) (t + 1) := by
    intro t
    rw [hRp (t + 1)]
    norm_num
  have htvc : Tendsto (fun T : ℕ => (2 / 3 : ℝ) ^ T * (fun _ : ℕ => (1 : ℝ)) T *
      (fun _ : ℕ => (1 : ℝ)) (T + 1)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (2 / 3 : ℝ) < 1 by norm_num)
    simpa using h
  have ha' : ∀ t, 0 ≤ (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) t := by
    intro t
    cases t <;> simp
  have hc' : ∀ t, 0 ≤ hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
      (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ)))
      (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) t := by
    intro t
    rw [hhcons' t]
    cases t <;> norm_num
  have hgeo : Tendsto (fun n => ∑ t ∈ range n, (2 / 3 : ℝ) ^ t * (9 / 4 : ℝ))
      atTop (𝓝 (27 / 4)) := by
    have h := ((hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (2 / 3 : ℝ) < 1 by norm_num)).mul_right (9 / 4 : ℝ)).tendsto_sum_nat
    norm_num at h
    exact h
  have hU : Tendsto (fun n => ∑ t ∈ range n, (2 / 3 : ℝ) ^ t *
      (fun y : ℝ => y ^ 2)
        (RamseySufficient.cons (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)) t))
      atTop (𝓝 (27 / 4)) := by
    refine hgeo.congr fun n => ?_
    exact sum_congr rfl fun t _ => by rw [hconsVal t]; norm_num
  have htail : HasSum (fun t : ℕ => (2 / 3 : ℝ) ^ (t + 1) * (25 / 16)) (25 / 8) := by
    have h := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (2 / 3 : ℝ) < 1 by norm_num)).mul_right (25 / 24 : ℝ)
    convert h using 1
    · funext t
      rw [pow_succ]
      ring
    · norm_num
  have hsum' : HasSum (fun t => (2 / 3 : ℝ) ^ t *
      (fun y : ℝ => y ^ 2)
        (hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
          (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ)))
          (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) t)) (57 / 8) := by
    have htail' : HasSum (fun t => (2 / 3 : ℝ) ^ (t + 1) *
        (fun y : ℝ => y ^ 2)
          (hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
            (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ)))
            (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) (t + 1))) (25 / 8) := by
      convert htail using 1
      funext t
      rw [hhcons' (t + 1)]
      simp
      norm_num
    have h := (hasSum_nat_add_iff
      (f := fun t => (2 / 3 : ℝ) ^ t *
        (fun y : ℝ => y ^ 2)
          (hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
            (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ)))
            (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) t)) 1).1 htail'
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, hhcons' 0] at h
    norm_num at h
    exact h
  have hU' : Tendsto (fun n => ∑ t ∈ range n, (2 / 3 : ℝ) ^ t *
      (fun y : ℝ => y ^ 2)
        (hcons (Rp (1 / 2) 2 (1 / 2) (fun _ : ℕ => (1 : ℝ)))
          (wp (1 / 2) 2 (fun _ : ℕ => (1 : ℝ)))
          (fun t : ℕ => if t = 0 then (1 : ℝ) else 1 / 2) t))
      atTop (𝓝 (57 / 8)) :=
    hsum'.tendsto_sum_nat
  exact ⟨27 / 4, 57 / 8, hβ, hk, hsg, hd, heu, htvc, by norm_num, ha', hc', hU, hU',
    by norm_num⟩

end ConcaveDecentral

#print axioms ConcaveDecentral.tele_eq
#print axioms ConcaveDecentral.gain_tele
#print axioms ConcaveDecentral.household_optimal
#print axioms ConcaveDecentral.planner_budget
#print axioms ConcaveDecentral.planner_is_equilibrium
#print axioms ConcaveDecentral.equilibrium_is_planner
#print axioms ConcaveDecentral.equilibrium_is_optimum
#print axioms ConcaveDecentral.planner_is_equilibrium_witness
#print axioms ConcaveDecentral.convex_utility_not_optimal_NEGATIVE
