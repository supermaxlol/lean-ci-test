import ValueCoeff

/-! Stage 732 (draft): log utility gives a closed form under ANY reaction, including random (Markov) reaction
(725's open item, log case).

(i)   `aeff_log`: at `ρ = 0` the effective discount factor is `β`, whatever the return `m`: reaction of returns to
      choices or states does not enter the coefficient.
(ii)  `Am`: with log utility and a Markov environment `e` (transition weights `P e e'`, rows summing to one), the
      wealth coefficient solves `A_{n+1}(e) = 1 + β Σ_{e'} P e e' A_n(e')`, `A_0 = 1` (on paper from 695: log value
      is `A_n(e) log W + h_n(e)`, the reaction only moves `h_n`).
      `Am_closed`: `A_n(e) = 1 + β + … + βⁿ` in EVERY state.
So under log utility the consumption share is `1 / (1 + β + … + β^{n+1})` for every environment process: the
closed form survives any reaction. For `ρ ≠ 0` with random reaction it stays OPEN.
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: closed by later stages: persistent Markov ρ≠0 (741, 743).
-/
noncomputable section
open scoped BigOperators
open Finset

namespace LogMarkov
open ValueCoeff

/-- (i) Log case: the effective discount factor is `β`. -/
lemma aeff_log (β m : ℝ) : aeff 0 β m = β := by
  unfold aeff; simp

variable {E : Type*} [Fintype E]

/-- (ii) The log wealth coefficient in a Markov environment. -/
def Am (β : ℝ) (P : E → E → ℝ) : ℕ → E → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun e => 1 + β * ∑ e', P e e' * Am β P n e'

/-- (ii) It does not depend on the state. -/
theorem Am_closed {β : ℝ} {P : E → E → ℝ} (hP : ∀ e, ∑ e', P e e' = 1) (n : ℕ) (e : E) :
    Am β P n e = ∑ k ∈ range (n + 1), β ^ k := by
  induction n generalizing e with
  | zero => simp [Am]
  | succ n ih =>
    show 1 + β * ∑ e', P e e' * Am β P n e' = _
    simp only [ih]
    rw [← sum_mul, hP e, one_mul, geom_succ]

end LogMarkov

end

#print axioms LogMarkov.Am_closed
