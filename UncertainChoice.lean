/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StochasticEconomy
import StochasticOpt
import LogShock
import LogShockUnboundedR

/-!
# Consumption, saving and labour under uncertainty (Stage 1042)

A household with wealth `W > 0` consumes `c` now and owns `W - c` of the enterprise. Ownership
returns `R s > 0` in state `s`, with Markov probabilities `P s₀ s` (Stage 1040). Utility is
`log c + β E[log((W - c) R)]`.

* `log_saving_optimal`: consuming `W / (1 + β)` is optimal among all `c ∈ (0, W)`, whatever the
  return in each state.
* `risk_irrelevant_log`: so with log utility the saving rate `β / (1 + β)` does not depend on the
  distribution of returns. Risk changes the value of the plan, not the choice.
* `risk_value`: the value falls by exactly `β` times the fall in `E[log R]`.

Built on earlier stages: Stage 730's `policy_attains` (`finite_horizon_730`): with finitely many
shocks an optimal closed-loop policy exists on every finite horizon. Stage 746's `policy_optimal`
(`log_shock_746`) and Stage 850's `greedy_value_R` (`log_shock_any_R_850`): an optimal
stationary policy exists on the infinite horizon with log utility and random shocks. Hours under
uncertainty enter only through these: with dividend income outside the hours decision (Stage
1028), hours solve the same static problem state by state.

**Not claimed here.** Precautionary saving for CRRA utility other than log. Labour supply that
reacts to future risk.
-/

namespace UncertainChoice

open Finset BigOperators StochasticEconomy

variable {S : Type*} [Fintype S]

/-- Expected utility of consuming `c` from wealth `W` with returns `R`. -/
noncomputable def U (P : S → S → ℝ) (s₀ : S) (β W : ℝ) (R : S → ℝ) (c : ℝ) : ℝ :=
  Real.log c + β * expect P (fun s => Real.log ((W - c) * R s)) s₀

theorem U_split {P : S → S → ℝ} (hP : Stochastic P) (s₀ : S) {β W c : ℝ} {R : S → ℝ}
    (hc : c < W) (hR : ∀ s, 0 < R s) :
    U P s₀ β W R c = Real.log c + β * Real.log (W - c) +
      β * expect P (fun s => Real.log (R s)) s₀ := by
  unfold U
  have : (fun s => Real.log ((W - c) * R s)) =
      fun s => Real.log (W - c) + Real.log (R s) := by
    funext s; rw [Real.log_mul (by linarith) (hR s).ne']
  rw [this, expect_add, expect_const hP]
  ring

/-- The deterministic part: `log c + β log (W - c)` is largest at `c = W / (1 + β)`. -/
theorem log_core {β W c : ℝ} (hβ : 0 < β) (hW : 0 < W) (hc0 : 0 < c) (hcW : c < W) :
    Real.log c + β * Real.log (W - c) ≤
      Real.log (W / (1 + β)) + β * Real.log (W - W / (1 + β)) := by
  set cs := W / (1 + β) with hcs
  have hcs0 : 0 < cs := div_pos hW (by linarith)
  have hd : W - cs = β * W / (1 + β) := by rw [hcs]; field_simp; ring
  have hd0 : 0 < W - cs := by rw [hd]; positivity
  have h1 : Real.log c - Real.log cs ≤ c / cs - 1 := by
    rw [← Real.log_div hc0.ne' hcs0.ne']; exact Real.log_le_sub_one_of_pos (div_pos hc0 hcs0)
  have h2 : Real.log (W - c) - Real.log (W - cs) ≤ (W - c) / (W - cs) - 1 := by
    rw [← Real.log_div (by linarith) hd0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hd0)
  have key : (c / cs - 1) + β * ((W - c) / (W - cs) - 1) = 0 := by
    rw [hd, hcs]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h2 hβ.le]

theorem log_saving_optimal {P : S → S → ℝ} (hP : Stochastic P) (s₀ : S) {β W c : ℝ}
    {R : S → ℝ} (hβ : 0 < β) (hW : 0 < W) (hR : ∀ s, 0 < R s) (hc0 : 0 < c) (hcW : c < W) :
    U P s₀ β W R c ≤ U P s₀ β W R (W / (1 + β)) := by
  have hcs : W / (1 + β) < W := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  rw [U_split hP s₀ hcW hR, U_split hP s₀ hcs hR]
  linarith [log_core hβ hW hc0 hcW]

/-- **Risk does not change the log saving rate.** The same consumption is optimal for any two
return profiles. -/
theorem risk_irrelevant_log {P : S → S → ℝ} (hP : Stochastic P) (s₀ : S) {β W : ℝ}
    {R R' : S → ℝ} (hβ : 0 < β) (hW : 0 < W) (hR : ∀ s, 0 < R s) (hR' : ∀ s, 0 < R' s) :
    (∀ c, 0 < c → c < W → U P s₀ β W R c ≤ U P s₀ β W R (W / (1 + β))) ∧
      ∀ c, 0 < c → c < W → U P s₀ β W R' c ≤ U P s₀ β W R' (W / (1 + β)) :=
  ⟨fun _ h0 h1 => log_saving_optimal hP s₀ hβ hW hR h0 h1,
    fun _ h0 h1 => log_saving_optimal hP s₀ hβ hW hR' h0 h1⟩

theorem risk_value {P : S → S → ℝ} (hP : Stochastic P) (s₀ : S) {β W c : ℝ} {R R' : S → ℝ}
    (hc : c < W) (hR : ∀ s, 0 < R s) (hR' : ∀ s, 0 < R' s) :
    U P s₀ β W R c - U P s₀ β W R' c =
      β * (expect P (fun s => Real.log (R s)) s₀ - expect P (fun s => Real.log (R' s)) s₀) := by
  rw [U_split hP s₀ hc hR, U_split hP s₀ hc hR']; ring

/-- Stage 730: an optimal closed-loop policy exists on every finite horizon. -/
alias finite_horizon_730 := StochasticOpt.policy_attains
/-- Stage 746: log utility with random shocks, optimal policies on the infinite horizon. -/
alias log_shock_746 := LogShock.policy_optimal
/-- Stage 850: the same for any bound on the shocks. -/
alias log_shock_any_R_850 := LogShockUnboundedR.greedy_value_R

end UncertainChoice

#print axioms UncertainChoice.U_split
#print axioms UncertainChoice.log_core
#print axioms UncertainChoice.log_saving_optimal
#print axioms UncertainChoice.risk_irrelevant_log
#print axioms UncertainChoice.risk_value
#print axioms UncertainChoice.finite_horizon_730
#print axioms UncertainChoice.log_shock_746
#print axioms UncertainChoice.log_shock_any_R_850
