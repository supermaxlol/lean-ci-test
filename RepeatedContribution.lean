/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RiskAverseContribution
import DynamicContribution

/-!
# Contributions chosen cycle by cycle against ownership returns (Stage 1029)

Stages 442, 452 and 454 gave one-shot contribution choices. Stage 455 let contributions buy
units, with contributions fixed. Stage 458 let contributions depend on holdings by an assumed
rule. Here the contribution of every cycle is a best response to the household's current
ownership share, and the units it buys change the shares that the next cycle responds to.

**Setting.** Household `i` (out of `n`) holds `u_i(t)` units, share `s_i = u_i / N`,
`N = Σ u`. Each unit contributed yields `θ > 0`. The output of the cycle is paid out: the
fraction `λ ∈ [0, 1]` pro rata to contribution, the rest by ownership share. With cost
`κ c² / 2` household `i`'s payoff is `θ α_i c - κ c² / 2` plus a term free of its own `c`,
where `α_i = λ + (1 - λ) s_i` (`alphaOwn`). Each unit contributed buys one new unit.

**One cycle.**

* `cycle_payoff`, `cycle_best`: the payoff is Stage 454's `pay` with `v = 0` and `α = α_i`
  plus a constant, so the unique best contribution is `c_i = θ α_i / κ`
  (from `RiskAverseContribution.ra_best_unique`). `cycle_best_risk`: with risk aversion the
  best response is Stage 454's `best`, and it is at most `θ α_i / κ`.
* `alphaOwn_equal`: at equal shares `α_i` is Stage 452's `alpha λ n`.
* `total_contrib`: whatever the shares, total contribution is
  `C = (θ / κ) (n λ + 1 - λ)`. `cTot_alpha`: this is `n (θ / κ) alpha λ n`.
* `free_ride_bound`: for `λ < 1`, `n > 1`, the total is strictly below the efficient total
  `n θ / κ` of Stage 452, by the factor `alpha λ n`, in every cycle and for every
  distribution of ownership. Concentration does not change the aggregate free-riding loss.

**Repeated cycles.** `units θ κ λ u₀ t` is the path of holdings.

* `total_eq`: `N_t = N₀ + t C`.
* `share_step`: exactly, `s_i(t+1) - 1/n = (s_i(t) - 1/n) (N_t + (θ/κ)(1 - λ)) / (N_t + C)`.
* `stationary_iff`: for `λ > 0` a share profile `s` with `s_i = c_i(s) / C` for all `i` is
  exactly the equal profile. Its contributions are Stage 452's equal-split best response
  (`stationary_contrib`).
* `gap_sign`, `gap_shrink`: the distance to `1/n` keeps its sign and never grows.
* `share_limit`: for `λ > 0`, every share tends to `1/n`. The proof bounds the gap by
  `|g₀| exp(-(θ n λ / κ C)(log N_{t+1} - log N₁))`.
* `ownership_preserves`: for `λ = 0` (all output paid by ownership share) every share stays
  at its starting value. This is Stage 458's `proportional_preserves`, now with the
  proportional contributions chosen by the households.
* `pro_rata_455`, `pro_rata_limit`: for `λ = 1` the path is Stage 455's path with equal
  contributions `θ / κ`, and Stage 455's `equal_costs_equalize` applies.

Status: **PROVED** for the claims above.

**Not claimed here.** Forward-looking contributions. Each cycle's choice is a best response to
the current payout only. It ignores that units bought now raise the household's ownership
share, and so its payout, in later cycles. A forward-looking household would weigh that
effect, which this stage leaves **OPEN**. Heterogeneous costs `κ_i` in the dynamics, and risk
aversion in the dynamics (`cycle_best_risk` covers one cycle only).
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace RepeatedContribution

/-- The fraction of the return on its own contribution that a household with ownership share
`s` receives, when the fraction `λ` is paid pro rata to contribution and the rest by share. -/
def alphaOwn (lam s : ℝ) : ℝ := lam + (1 - lam) * s

/-! ## One cycle -/

/-- **The cycle payoff.** Pro-rata part, ownership part, cost; `O` is the others' total. -/
theorem cycle_payoff (θ κ lam s c O : ℝ) :
    lam * θ * c + (1 - lam) * θ * (c + O) * s - κ * c ^ 2 / 2 =
      RiskAverseContribution.pay θ κ 0 (alphaOwn lam s) c + (1 - lam) * θ * O * s := by
  unfold RiskAverseContribution.pay alphaOwn
  ring

theorem best_zero (θ κ α : ℝ) : RiskAverseContribution.best θ κ 0 α = θ * α / κ := by
  unfold RiskAverseContribution.best
  ring_nf

/-- **The unique best contribution of a cycle.** -/
theorem cycle_best (θ κ lam s c O : ℝ) (hκ : 0 < κ) (hc : c ≠ θ * alphaOwn lam s / κ) :
    lam * θ * c + (1 - lam) * θ * (c + O) * s - κ * c ^ 2 / 2 <
      lam * θ * (θ * alphaOwn lam s / κ) + (1 - lam) * θ * (θ * alphaOwn lam s / κ + O) * s -
        κ * (θ * alphaOwn lam s / κ) ^ 2 / 2 := by
  rw [cycle_payoff, cycle_payoff]
  have hc' : c ≠ RiskAverseContribution.best θ κ 0 (alphaOwn lam s) := by rw [best_zero]; exact hc
  have := RiskAverseContribution.ra_best_unique (θ := θ) hκ le_rfl (alphaOwn lam s) c hc'
  rw [best_zero] at this
  linarith

/-- With risk aversion `v`, one cycle's best response is Stage 454's, and it is lower. -/
theorem cycle_best_risk (θ κ v lam s c : ℝ) (hθ : 0 ≤ θ) (hκ : 0 < κ) (hv : 0 ≤ v)
    (hl1 : lam ≤ 1) (hs : 0 ≤ s) (hl0 : 0 ≤ lam)
    (hc : c ≠ RiskAverseContribution.best θ κ v (alphaOwn lam s)) :
    RiskAverseContribution.pay θ κ v (alphaOwn lam s) c <
        RiskAverseContribution.pay θ κ v (alphaOwn lam s)
          (RiskAverseContribution.best θ κ v (alphaOwn lam s)) ∧
      RiskAverseContribution.best θ κ v (alphaOwn lam s) ≤ θ * alphaOwn lam s / κ := by
  refine ⟨RiskAverseContribution.ra_best_unique hκ hv _ c hc, ?_⟩
  have hα : 0 ≤ alphaOwn lam s := by
    unfold alphaOwn
    have : 0 ≤ (1 - lam) * s := mul_nonneg (by linarith) hs
    linarith
  exact RiskAverseContribution.risk_lowers hθ hκ hv hα

/-- At equal shares the fraction is Stage 452's `alpha`. -/
theorem alphaOwn_equal (lam n : ℝ) : alphaOwn lam (1 / n) = ConvexContribution.alpha lam n := by
  unfold alphaOwn ConvexContribution.alpha
  ring

variable {I : Type*} [Fintype I]

/-- Ownership share. -/
def share (u : I → ℝ) (i : I) : ℝ := u i / ∑ j, u j

/-- The best contribution of household `i` given holdings `u`. -/
def contrib (θ κ lam : ℝ) (u : I → ℝ) (i : I) : ℝ := θ * alphaOwn lam (share u i) / κ

/-- The total contribution, `(θ / κ) (n λ + 1 - λ)`. -/
def cTot (θ κ lam n : ℝ) : ℝ := θ / κ * (n * lam + 1 - lam)

theorem share_sum (u : I → ℝ) (hU : ∑ j, u j ≠ 0) : ∑ i, share u i = 1 := by
  unfold share
  rw [← sum_div, div_self hU]

theorem contrib_eq (θ κ lam : ℝ) (u : I → ℝ) (i : I) :
    contrib θ κ lam u i = θ / κ * lam + θ / κ * (1 - lam) * share u i := by
  unfold contrib alphaOwn
  ring

/-- **Total contribution does not depend on the distribution of ownership.** -/
theorem total_contrib (θ κ lam : ℝ) (u : I → ℝ) (hU : ∑ j, u j ≠ 0) :
    ∑ i, contrib θ κ lam u i = cTot θ κ lam (Fintype.card I : ℝ) := by
  simp only [contrib_eq]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, share_sum u hU, sum_const, card_univ,
    nsmul_eq_mul]
  unfold cTot
  ring

theorem cTot_alpha (θ κ lam n : ℝ) (hn : n ≠ 0) :
    cTot θ κ lam n = n * (θ / κ) * ConvexContribution.alpha lam n := by
  unfold cTot ConvexContribution.alpha
  field_simp
  ring

theorem cTot_pos (θ κ lam n : ℝ) (hθ : 0 < θ) (hκ : 0 < κ) (hl0 : 0 ≤ lam) (hn : 1 ≤ n) : 0 < cTot θ κ lam n := by
  unfold cTot
  have : 0 < n * lam + 1 - lam := by nlinarith
  positivity

/-- **The aggregate free-riding bound, in every cycle.** -/
theorem free_ride_bound (θ κ lam n : ℝ) (hθ : 0 < θ) (hκ : 0 < κ) (hl1 : lam < 1)
    (hn : 1 < n) : cTot θ κ lam n < n * (θ / κ) := by
  rw [cTot_alpha θ κ lam n (by linarith)]
  have h1 := ConvexContribution.alpha_lt_one hl1 hn
  have h2 : 0 < n * (θ / κ) := by have : 0 < θ / κ := div_pos hθ hκ; nlinarith
  nlinarith

/-! ## Repeated cycles -/

/-- Holdings after `t` cycles: each cycle every household adds its best contribution. -/
def units (θ κ lam : ℝ) (u0 : I → ℝ) : ℕ → I → ℝ
  | 0 => u0
  | t + 1 => fun i => units θ κ lam u0 t i + contrib θ κ lam (units θ κ lam u0 t) i

theorem units_succ (θ κ lam : ℝ) (u0 : I → ℝ) (t : ℕ) (i : I) :
    units θ κ lam u0 (t + 1) i = units θ κ lam u0 t i + contrib θ κ lam (units θ κ lam u0 t) i :=
  rfl

/-- **Total units grow linearly.** -/
theorem total_eq [Nonempty I] (θ κ lam : ℝ) (u0 : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hN : 0 < ∑ j, u0 j) (t : ℕ) :
    ∑ j, units θ κ lam u0 t j = ∑ j, u0 j + t * cTot θ κ lam (Fintype.card I : ℝ) := by
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hC := cTot_pos θ κ lam _ hθ hκ hl0 hn
  induction t with
  | zero => simp [units]
  | succ t ih =>
    have hpos : 0 < ∑ j, units θ κ lam u0 t j := by
      rw [ih]; positivity
    simp only [units_succ]
    rw [sum_add_distrib, total_contrib θ κ lam _ hpos.ne', ih]
    push_cast
    ring

theorem total_pos [Nonempty I] (θ κ lam : ℝ) (u0 : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hN : 0 < ∑ j, u0 j) (t : ℕ) :
    0 < ∑ j, units θ κ lam u0 t j := by
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hC := cTot_pos θ κ lam _ hθ hκ hl0 hn
  rw [total_eq θ κ lam u0 hθ hκ hl0 hN t]
  positivity

omit [Fintype I] in
/-- The algebra behind `share_step`. -/
theorem step_algebra (x N n q lam : ℝ) (hN : N ≠ 0) (hn : n ≠ 0)
    (hD : N + q * (n * lam + 1 - lam) ≠ 0) :
    (x + (q * lam + q * (1 - lam) * (x / N))) / (N + q * (n * lam + 1 - lam)) - 1 / n =
      (x / N - 1 / n) * ((N + q * (1 - lam)) / (N + q * (n * lam + 1 - lam))) := by
  rw [div_sub_div _ _ hD hn, div_sub_div _ _ hN hn, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hD hn) (mul_ne_zero (mul_ne_zero hN hn) hD)]
  field_simp
  ring

/-- **The exact one-cycle law of the distance to equal shares.** -/
theorem share_step [Nonempty I] (θ κ lam : ℝ) (u0 : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hN : 0 < ∑ j, u0 j) (t : ℕ) (i : I) :
    share (units θ κ lam u0 (t + 1)) i - 1 / (Fintype.card I : ℝ) =
      (share (units θ κ lam u0 t) i - 1 / (Fintype.card I : ℝ)) *
        ((∑ j, u0 j + t * cTot θ κ lam (Fintype.card I : ℝ) + θ / κ * (1 - lam)) /
          (∑ j, u0 j + t * cTot θ κ lam (Fintype.card I : ℝ) +
            cTot θ κ lam (Fintype.card I : ℝ))) := by
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hn0 : (0 : ℝ) < Fintype.card I := by linarith
  have hC := cTot_pos θ κ lam _ hθ hκ hl0 hn
  have hT := total_eq θ κ lam u0 hθ hκ hl0 hN t
  have hT1 := total_eq θ κ lam u0 hθ hκ hl0 hN (t + 1)
  set N := ∑ j, u0 j + t * cTot θ κ lam (Fintype.card I : ℝ) with hNdef
  have hNpos : 0 < N := by rw [hNdef]; positivity
  have hT1' : ∑ j, units θ κ lam u0 (t + 1) j = N + cTot θ κ lam (Fintype.card I : ℝ) := by
    rw [hT1, hNdef]; push_cast; ring
  have hD : 0 < N + cTot θ κ lam (Fintype.card I : ℝ) := by linarith
  have e1 : share (units θ κ lam u0 (t + 1)) i =
      (units θ κ lam u0 t i + (θ / κ * lam + θ / κ * (1 - lam) * (units θ κ lam u0 t i / N))) /
        (N + cTot θ κ lam (Fintype.card I : ℝ)) := by
    unfold share
    rw [hT1', units_succ, contrib_eq]
    unfold share
    rw [hT]
  have e0 : share (units θ κ lam u0 t) i = units θ κ lam u0 t i / N := by
    unfold share; rw [hT]
  rw [e1, e0]
  unfold cTot at hD ⊢
  exact step_algebra _ N _ (θ / κ) lam hNpos.ne' hn0.ne' hD.ne'

/-- The one-cycle factor `(N_t + (θ/κ)(1 - λ)) / (N_t + C)`. -/
def factor (θ κ lam N C : ℝ) : ℝ := (N + θ / κ * (1 - lam)) / (N + C)

theorem factor_mem (θ κ lam N C : ℝ) (hθ : 0 < θ) (hκ : 0 < κ) (hl1 : lam ≤ 1) (hN : 0 < N)
    (hC : θ / κ * (1 - lam) ≤ C) : 0 < factor θ κ lam N C ∧ factor θ κ lam N C ≤ 1 := by
  unfold factor
  have hq : 0 ≤ θ / κ * (1 - lam) := mul_nonneg (div_pos hθ hκ).le (by linarith)
  refine ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem cTot_ge (θ κ lam n : ℝ) (hθ : 0 < θ) (hκ : 0 < κ) (hl0 : 0 ≤ lam) (hn : 0 ≤ n) :
    θ / κ * (1 - lam) ≤ cTot θ κ lam n := by
  unfold cTot
  have : 0 ≤ θ / κ * (n * lam) := mul_nonneg (div_pos hθ hκ).le (mul_nonneg hn hl0)
  nlinarith

/-- **The distance to equal shares keeps its sign and never grows.** -/
theorem gap_sign [Nonempty I] (θ κ lam : ℝ) (u0 : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hN : 0 < ∑ j, u0 j) (t : ℕ) (i : I) :
    (0 < share (units θ κ lam u0 t) i - 1 / (Fintype.card I : ℝ) →
        0 < share (units θ κ lam u0 (t + 1)) i - 1 / (Fintype.card I : ℝ)) ∧
      (share (units θ κ lam u0 t) i - 1 / (Fintype.card I : ℝ) < 0 →
        share (units θ κ lam u0 (t + 1)) i - 1 / (Fintype.card I : ℝ) < 0) := by
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hC := cTot_pos θ κ lam _ hθ hκ hl0 hn
  have hNt : 0 < ∑ j, u0 j + t * cTot θ κ lam (Fintype.card I : ℝ) := by positivity
  have hf := factor_mem θ κ lam _ (cTot θ κ lam (Fintype.card I : ℝ)) hθ hκ hl1 hNt
    (cTot_ge θ κ lam (Fintype.card I : ℝ) hθ hκ hl0 (by linarith))
  rw [share_step θ κ lam u0 hθ hκ hl0 hN t i]
  unfold factor at hf
  exact ⟨fun h => mul_pos h hf.1, fun h => mul_neg_of_neg_of_pos h hf.1⟩

theorem gap_shrink [Nonempty I] (θ κ lam : ℝ) (u0 : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hN : 0 < ∑ j, u0 j) (t : ℕ) (i : I) :
    |share (units θ κ lam u0 (t + 1)) i - 1 / (Fintype.card I : ℝ)| ≤
      |share (units θ κ lam u0 t) i - 1 / (Fintype.card I : ℝ)| := by
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hC := cTot_pos θ κ lam _ hθ hκ hl0 hn
  have hNt : 0 < ∑ j, u0 j + t * cTot θ κ lam (Fintype.card I : ℝ) := by positivity
  have hf := factor_mem θ κ lam _ (cTot θ κ lam (Fintype.card I : ℝ)) hθ hκ hl1 hNt
    (cTot_ge θ κ lam (Fintype.card I : ℝ) hθ hκ hl0 (by linarith))
  unfold factor at hf
  rw [share_step θ κ lam u0 hθ hκ hl0 hN t i, abs_mul, abs_of_pos hf.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hf.2

omit [Fintype I] in
/-- **The stationary share profile is the equal one.** -/
theorem stationary_iff (θ κ lam n : ℝ) (s : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ) (hl0 : 0 < lam)
    (hn : 1 ≤ n) :
    (∀ i, s i = θ * alphaOwn lam (s i) / κ / cTot θ κ lam n) ↔ ∀ i, s i = 1 / n := by
  have hC := cTot_pos θ κ lam n hθ hκ hl0.le hn
  have hq : 0 < θ / κ := div_pos hθ hκ
  have hn0 : 0 < n := by linarith
  constructor
  · intro h i
    have e := h i
    rw [eq_div_iff hC.ne'] at e
    unfold cTot alphaOwn at e
    rw [eq_div_iff hn0.ne']
    have e2 : θ / κ * lam * (s i * n) = θ / κ * lam * 1 := by
      have : θ * (lam + (1 - lam) * s i) / κ = θ / κ * (lam + (1 - lam) * s i) := by ring
      rw [this] at e
      linarith
    have hql : 0 < θ / κ * lam := mul_pos hq hl0
    exact mul_left_cancel₀ hql.ne' e2
  · intro h i
    rw [h i, eq_div_iff hC.ne']
    unfold cTot alphaOwn
    field_simp
    ring

/-- The stationary contributions are Stage 452's equal-split best response. -/
theorem stationary_contrib (θ κ lam n : ℝ) :
    θ * alphaOwn lam (1 / n) / κ = θ * ConvexContribution.alpha lam n / κ := by
  rw [alphaOwn_equal]

/-- A gap that shrinks by `1 - b / N_{t+1}`, with `N_t = N₀ + t C`, tends to zero. -/
theorem gap_tendsto_zero (g : ℕ → ℝ) (N0 C b : ℝ) (hN0 : 0 < N0) (hC : 0 < C) (hb : 0 < b)
    (hf : ∀ t : ℕ, 0 ≤ 1 - b / (N0 + (t + 1) * C))
    (hg : ∀ t : ℕ, g (t + 1) = g t * (1 - b / (N0 + (t + 1) * C))) :
    Tendsto g atTop (𝓝 0) := by
  set N : ℕ → ℝ := fun t => N0 + t * C with hNdef
  have hNpos : ∀ t, 0 < N t := fun t => by simp only [hNdef]; positivity
  have hNs : ∀ t : ℕ, N (t + 1) = N0 + (t + 1) * C := fun t => by simp only [hNdef]; push_cast; ring
  -- the bound
  have key : ∀ T : ℕ, |g T| ≤ |g 0| * Real.exp (-(b / C) * (Real.log (N (T + 1)) -
      Real.log (N 1))) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [hg T, abs_mul, abs_of_nonneg (hf T)]
      have hstep : 1 - b / (N0 + (T + 1) * C) ≤
          Real.exp (-(b / C) * (Real.log (N (T + 1 + 1)) - Real.log (N (T + 1)))) := by
        have h1 : 1 - b / (N0 + (T + 1) * C) ≤ Real.exp (-(b / (N0 + (T + 1) * C))) := by
          have := Real.add_one_le_exp (-(b / (N0 + (T + 1) * C)))
          linarith
        refine h1.trans (Real.exp_le_exp.2 ?_)
        have hA := hNpos (T + 1)
        have hB := hNpos (T + 1 + 1)
        have hlog : Real.log (N (T + 1 + 1)) - Real.log (N (T + 1)) ≤ C / N (T + 1) := by
          rw [← Real.log_div hB.ne' hA.ne']
          have := Real.log_le_sub_one_of_pos (div_pos hB hA)
          have e : N (T + 1 + 1) / N (T + 1) - 1 = C / N (T + 1) := by
            simp only [hNdef]; push_cast; field_simp; ring
          linarith
        have hbC : 0 < b / C := div_pos hb hC
        have h3 : b / C * (Real.log (N (T + 1 + 1)) - Real.log (N (T + 1))) ≤
            b / C * (C / N (T + 1)) := mul_le_mul_of_nonneg_left hlog hbC.le
        have hA' : 0 < N0 + (T + 1) * C := by positivity
        have e2 : b / C * (C / N (T + 1)) = b / (N0 + (T + 1) * C) := by
          rw [hNs T]; field_simp
        rw [e2] at h3
        linarith
      calc |g T| * (1 - b / (N0 + (T + 1) * C))
          ≤ |g 0| * Real.exp (-(b / C) * (Real.log (N (T + 1)) - Real.log (N 1))) *
              Real.exp (-(b / C) * (Real.log (N (T + 1 + 1)) - Real.log (N (T + 1)))) :=
            mul_le_mul ih hstep (hf T) (by positivity)
        _ = |g 0| * Real.exp (-(b / C) * (Real.log (N (T + 1 + 1)) - Real.log (N 1))) := by
            rw [mul_assoc, ← Real.exp_add]
            ring_nf
  -- the bound tends to zero
  have hNt : Tendsto (fun T : ℕ => N (T + 1)) atTop atTop := by
    have h1 : Tendsto (fun T : ℕ => ((T + 1 : ℕ) : ℝ) * C) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hC
    have h2 := tendsto_atTop_add_const_left _ N0 h1
    refine h2.congr (fun T => ?_)
    simp only [hNdef]
  have hlog : Tendsto (fun T : ℕ => b / C * (Real.log (N (T + 1)) - Real.log (N 1))) atTop
      atTop :=
    (tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp hNt)).const_mul_atTop
      (div_pos hb hC)
  have hexp : Tendsto (fun T : ℕ => Real.exp (-(b / C) * (Real.log (N (T + 1)) -
      Real.log (N 1)))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlog)
    refine this.congr (fun T => ?_)
    simp only [Function.comp]
    ring_nf
  have hbound : Tendsto (fun T : ℕ => |g 0| * Real.exp (-(b / C) * (Real.log (N (T + 1)) -
      Real.log (N 1)))) atTop (𝓝 0) := by
    simpa using hexp.const_mul |g 0|
  exact squeeze_zero_norm (fun T => by rw [Real.norm_eq_abs]; exact key T) hbound

/-- **With some pro-rata payout, every share tends to `1/n`.** -/
theorem share_limit [Nonempty I] (θ κ lam : ℝ) (u0 : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hN : 0 < ∑ j, u0 j) (i : I) :
    Tendsto (fun t => share (units θ κ lam u0 t) i) atTop
      (𝓝 (1 / (Fintype.card I : ℝ))) := by
  have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hC : 0 < cTot θ κ lam (Fintype.card I : ℝ) := cTot_pos θ κ lam _ hθ hκ hl0.le hn
  have hb : 0 < θ / κ * (Fintype.card I : ℝ) * lam := by
    have := div_pos hθ hκ; positivity
  have hfac : ∀ t : ℕ, factor θ κ lam (∑ j, u0 j + t * cTot θ κ lam (Fintype.card I : ℝ))
      (cTot θ κ lam (Fintype.card I : ℝ)) = 1 - θ / κ * (Fintype.card I : ℝ) * lam /
        (∑ j, u0 j + (t + 1) * cTot θ κ lam (Fintype.card I : ℝ)) := by
    intro t
    have hD : 0 < ∑ j, u0 j + (t + 1) * cTot θ κ lam (Fintype.card I : ℝ) := by positivity
    unfold factor
    rw [show ∑ j, u0 j + t * cTot θ κ lam (Fintype.card I : ℝ) +
        cTot θ κ lam (Fintype.card I : ℝ) =
          ∑ j, u0 j + (t + 1) * cTot θ κ lam (Fintype.card I : ℝ) by ring,
      eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hD.ne']
    unfold cTot
    ring
  have hrel : ∀ t : ℕ, (fun t => share (units θ κ lam u0 t) i - 1 / (Fintype.card I : ℝ))
      (t + 1) = (fun t => share (units θ κ lam u0 t) i - 1 / (Fintype.card I : ℝ)) t *
        (1 - θ / κ * (Fintype.card I : ℝ) * lam /
          (∑ j, u0 j + (t + 1) * cTot θ κ lam (Fintype.card I : ℝ))) := by
    intro t
    rw [← hfac t]
    exact share_step θ κ lam u0 hθ hκ hl0.le hN t i
  have hf : ∀ t : ℕ, 0 ≤ 1 - θ / κ * (Fintype.card I : ℝ) * lam /
      (∑ j, u0 j + (t + 1) * cTot θ κ lam (Fintype.card I : ℝ)) := by
    intro t
    have hNt : 0 < ∑ j, u0 j + t * cTot θ κ lam (Fintype.card I : ℝ) := by positivity
    have hfm := factor_mem θ κ lam _ (cTot θ κ lam (Fintype.card I : ℝ)) hθ hκ hl1 hNt
      (cTot_ge θ κ lam (Fintype.card I : ℝ) hθ hκ hl0.le (by linarith))
    rw [← hfac t]; exact hfm.1.le
  have hlim := gap_tendsto_zero (fun t => share (units θ κ lam u0 t) i - 1 / (Fintype.card I : ℝ))
    (∑ j, u0 j) _ _ hN hC hb hf hrel
  have := hlim.add_const (1 / (Fintype.card I : ℝ))
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- **With all output paid by ownership share, every share is preserved.** -/
theorem ownership_preserves [Nonempty I] (θ κ : ℝ) (u0 : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (hN : 0 < ∑ j, u0 j) (t : ℕ) (i : I) :
    share (units θ κ 0 u0 t) i = share u0 i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := share_step θ κ 0 u0 hθ hκ le_rfl hN t i
    have hn : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hC := cTot_pos θ κ 0 _ hθ hκ le_rfl hn
    have hNt : 0 < ∑ j, u0 j + t * cTot θ κ 0 (Fintype.card I : ℝ) := by positivity
    have e : (∑ j, u0 j + t * cTot θ κ 0 (Fintype.card I : ℝ) + θ / κ * (1 - 0)) /
        (∑ j, u0 j + t * cTot θ κ 0 (Fintype.card I : ℝ) + cTot θ κ 0 (Fintype.card I : ℝ)) =
          1 := by
      rw [div_eq_one_iff_eq (by linarith)]
      unfold cTot
      ring
    rw [e, mul_one] at h
    linarith

/-- **With all output paid pro rata, the path is Stage 455's with equal contributions.** -/
theorem pro_rata_455 (θ κ : ℝ) (u0 : I → ℝ) (t : ℕ) :
    units θ κ 1 u0 t = DynamicContribution.units u0 (fun _ => θ / κ) t := by
  induction t with
  | zero => funext i; simp [units, DynamicContribution.units]
  | succ t ih =>
    funext i
    rw [units_succ, ih, contrib_eq]
    unfold DynamicContribution.units
    push_cast
    ring

theorem pro_rata_limit [Nonempty I] (θ κ : ℝ) (u0 : I → ℝ) (hθ : 0 < θ) (hκ : 0 < κ)
    (hN : 0 < ∑ j, u0 j) (i : I) :
    Tendsto (fun t => share (units θ κ 1 u0 t) i) atTop (𝓝 (1 / (Fintype.card I : ℝ))) := by
  have h := DynamicContribution.equal_costs_equalize hN (div_pos hθ hκ) i
  refine h.congr (fun t => ?_)
  rw [pro_rata_455]
  rfl

end RepeatedContribution

#print axioms RepeatedContribution.cycle_payoff
#print axioms RepeatedContribution.best_zero
#print axioms RepeatedContribution.cycle_best
#print axioms RepeatedContribution.cycle_best_risk
#print axioms RepeatedContribution.alphaOwn_equal
#print axioms RepeatedContribution.share_sum
#print axioms RepeatedContribution.contrib_eq
#print axioms RepeatedContribution.total_contrib
#print axioms RepeatedContribution.cTot_alpha
#print axioms RepeatedContribution.cTot_pos
#print axioms RepeatedContribution.free_ride_bound
#print axioms RepeatedContribution.units_succ
#print axioms RepeatedContribution.total_eq
#print axioms RepeatedContribution.total_pos
#print axioms RepeatedContribution.step_algebra
#print axioms RepeatedContribution.share_step
#print axioms RepeatedContribution.factor_mem
#print axioms RepeatedContribution.cTot_ge
#print axioms RepeatedContribution.gap_sign
#print axioms RepeatedContribution.gap_shrink
#print axioms RepeatedContribution.stationary_iff
#print axioms RepeatedContribution.stationary_contrib
#print axioms RepeatedContribution.gap_tendsto_zero
#print axioms RepeatedContribution.share_limit
#print axioms RepeatedContribution.ownership_preserves
#print axioms RepeatedContribution.pro_rata_455
#print axioms RepeatedContribution.pro_rata_limit
