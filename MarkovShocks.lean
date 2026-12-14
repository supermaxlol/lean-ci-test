/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StochasticEconomy
import MarkovGrowth
import MarkovCoeff
import LogMarkov

/-!
# Markov shocks to productivity and depreciation (Stage 1041)

A two-state shock: a good state and a bad state. From the good state the economy moves to the bad
one with probability `p`; from the bad state it returns with probability `q`. The shock moves
productivity `A` and depreciation `δ` together.

* `two_state_stochastic`: the shock kernel is a Markov kernel in the sense of Stage 1040.
* `stationary`: the good-state probability `q / (p + q)` is stationary, and `stationary_unique`:
  it is the only one when `p + q > 0`.
* `iterate_gap`: after `n` periods the gap to it is `(1 - p - q)^n` times the starting gap, so
  `converges`: the law converges to it from every start when `0 < p + q < 2`.
* `stationary_mean`: the stationary mean of any shocked quantity (productivity, depreciation,
  output) is the probability-weighted average of its two values.
* `no_convergence_flip` (NEGATIVE): when `p = q = 1` the law flips each period and does not
  converge from any start but the stationary one.

Built on earlier stages: Stage 449's `persistence_raises_growth` (`persistence_449`): persistent
good shocks raise expected unit growth. Stage 733's `Bm_exact` (`markov_coeff_733`) and Stage
732's `Am_closed` (`log_markov_732`): closed-form value coefficients under Markov shocks.

**Not claimed here.** More than two states, or shocks with a continuous law.
-/

namespace MarkovShocks

/-- The two-state kernel: state `0` is good, state `1` is bad. -/
def kernel (p q : ℝ) : Fin 2 → Fin 2 → ℝ := ![![1 - p, p], ![q, 1 - q]]

theorem two_state_stochastic {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    StochasticEconomy.Stochastic (kernel p q) := by
  refine ⟨fun s s' => ?_, fun s => ?_⟩
  · fin_cases s <;> fin_cases s' <;> simp [kernel] <;> linarith
  · fin_cases s <;> simp [kernel, Fin.sum_univ_two]

/-- One step of the good-state probability. -/
def step (p q x : ℝ) : ℝ := x * (1 - p) + (1 - x) * q

/-- The stationary good-state probability. -/
noncomputable def pstar (p q : ℝ) : ℝ := q / (p + q)

theorem stationary {p q : ℝ} (h : 0 < p + q) : step p q (pstar p q) = pstar p q := by
  unfold step pstar
  field_simp
  ring

theorem stationary_unique {p q x : ℝ} (h : 0 < p + q) (hx : step p q x = x) : x = pstar p q := by
  unfold step at hx
  unfold pstar
  rw [eq_div_iff h.ne']
  linarith

theorem step_gap (p q x : ℝ) (h : 0 < p + q) :
    step p q x - pstar p q = (1 - p - q) * (x - pstar p q) := by
  have := stationary h
  unfold step at this ⊢
  linarith [this]

theorem iterate_gap {p q : ℝ} (h : 0 < p + q) (x : ℝ) (n : ℕ) :
    (step p q)^[n] x - pstar p q = (1 - p - q) ^ n * (x - pstar p q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step_gap _ _ _ h, ih, pow_succ]
    ring

theorem converges {p q : ℝ} (h0 : 0 < p + q) (h2 : p + q < 2) (x : ℝ) :
    Filter.Tendsto (fun n => (step p q)^[n] x) Filter.atTop (nhds (pstar p q)) := by
  have hr : |1 - p - q| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hg : Filter.Tendsto (fun n : ℕ => (1 - p - q) ^ n * (x - pstar p q)) Filter.atTop
      (nhds (0 * (x - pstar p q))) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).mul_const _
  rw [zero_mul] at hg
  have : (fun n => (step p q)^[n] x) =
      fun n : ℕ => (1 - p - q) ^ n * (x - pstar p q) + pstar p q := by
    funext n; rw [← iterate_gap h0]; ring
  rw [this]
  simpa using hg.add_const (pstar p q)

/-- The stationary mean of a quantity taking the value `a` in the good state and `b` in the bad. -/
noncomputable def mean (p q a b : ℝ) : ℝ := pstar p q * a + (1 - pstar p q) * b

theorem stationary_mean {p q a b : ℝ} (h : 0 < p + q) :
    mean p q a b = (q * a + p * b) / (p + q) := by
  unfold mean pstar
  field_simp
  ring

/-- **The flip chain does not converge (NEGATIVE).** -/
theorem no_convergence_flip {x : ℝ} (hx : x ≠ 1 / 2) :
    ¬ ∃ L, Filter.Tendsto (fun n => (step 1 1)^[n] x) Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  have hev : ∀ n, (step 1 1)^[2 * n] x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, Function.iterate_add_apply, ih]
      simp [step]
  have hodd : ∀ n, (step 1 1)^[2 * n + 1] x = 1 - x := by
    intro n
    rw [Function.iterate_succ_apply', hev]
    simp [step]
  have h1 : Filter.Tendsto (fun n => (step 1 1)^[2 * n] x) Filter.atTop (nhds L) :=
    hL.comp (f := fun n : ℕ => 2 * n) (Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩)
  have h2 : Filter.Tendsto (fun n => (step 1 1)^[2 * n + 1] x) Filter.atTop (nhds L) :=
    hL.comp (f := fun n : ℕ => 2 * n + 1) (Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩)
  simp only [hev] at h1
  simp only [hodd] at h2
  have e1 := tendsto_nhds_unique tendsto_const_nhds h1
  have e2 := tendsto_nhds_unique tendsto_const_nhds h2
  apply hx
  linarith

/-- Stage 449: persistent good shocks raise expected unit growth. -/
alias persistence_449 := MarkovGrowth.persistence_raises_growth
/-- Stage 733: the value coefficients under Markov shocks. -/
alias markov_coeff_733 := MarkovCoeff.Bm_exact
/-- Stage 732: the closed-form log value under Markov shocks. -/
alias log_markov_732 := LogMarkov.Am_closed

end MarkovShocks

#print axioms MarkovShocks.two_state_stochastic
#print axioms MarkovShocks.stationary
#print axioms MarkovShocks.stationary_unique
#print axioms MarkovShocks.step_gap
#print axioms MarkovShocks.iterate_gap
#print axioms MarkovShocks.converges
#print axioms MarkovShocks.stationary_mean
#print axioms MarkovShocks.no_convergence_flip
#print axioms MarkovShocks.persistence_449
#print axioms MarkovShocks.markov_coeff_733
#print axioms MarkovShocks.log_markov_732
