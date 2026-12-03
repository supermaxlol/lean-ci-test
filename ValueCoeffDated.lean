import ValueCoeff
import EZHorizonHist

/-! Stage 725 (draft): closed form of the value coefficient when the environment changes deterministically
(719's open item "closed form under reaction", deterministic part).

When the best certainty-equivalent return per unit spent moves along a known path `m n` (the environment reacts
to the household's scale-free choices, or changes by date, but without uncertainty), 680's dated coefficients
`AseqT` (EZHorizonHist) have a closed form:
(i)   `AseqT_closed`: `A_n = B_n^{1−ρ}` with `B_0 = 1`, `B_{n+1} = 1 + a_n B_n` and
      `a_n = (β m_n^ρ)^{1/(1−ρ)}` (the date-`n` effective discount factor): a LINEAR recursion, so
      `B_n = 1 + a_{n−1} + a_{n−1}a_{n−2} + … + a_{n−1}⋯a_0`.
(ii)  `c0T_closed`: optimal consumption out of wealth `y` with `n` periods of continuation is `y / B_{n+1}`.
(iii) `Bseq_mono`: higher effective discount factors at every date raise every `B_n`, so lower the consumption share:
      a date-by-date comparison with 719's constant case.
Not claimed: a closed form when the next environment state is random and depends on the state (Markov reaction);
there the continuation is a certainty equivalent over next states and the recursion for `B` is not linear unless
that certainty equivalent is (OPEN).
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: closed by later stages: Markov reaction: limit theorem (no closed form expected) (733, 741, 743).
-/
noncomputable section
open Finset

namespace ValueCoeffDated
open EISBox EZHorizon EZHorizonHist ValueCoeff

/-- The root coefficient along a path of effective discount factors. -/
def Bseq (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + a n * Bseq a n

lemma Bseq_pos {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (n : ℕ) : 0 < Bseq a n := by
  induction n with
  | zero => show (0 : ℝ) < 1; norm_num
  | succ n ih => show 0 < 1 + a n * Bseq a n; nlinarith [mul_nonneg (ha n) ih.le]

variable {ρ β : ℝ} {m : ℕ → ℝ}

/-- (i) Closed form of the dated value coefficient. -/
theorem AseqT_closed (hρ1 : ρ < 1) (hβ : 0 < β) (hm : ∀ n, 0 < m n) (n : ℕ) :
    AseqT ρ β m n = Bseq (fun k => aeff ρ β (m k)) n ^ (1 - ρ) := by
  have ha : ∀ k, 0 ≤ aeff ρ β (m k) := fun k => aeff_nonneg hβ (hm k)
  induction n with
  | zero => show (1 : ℝ) = (1 : ℝ) ^ (1 - ρ); rw [Real.one_rpow]
  | succ n ih =>
    show nextA ρ β (m n) (AseqT ρ β m n) = (1 + aeff ρ β (m n) * Bseq _ n) ^ (1 - ρ)
    rw [ih]
    unfold nextA
    rw [kap_split hρ1 hβ (hm n) (Bseq_pos ha n).le]

/-- (ii) Optimal consumption with a dated environment. -/
theorem c0T_closed (hρ1 : ρ < 1) (hβ : 0 < β) (hm : ∀ n, 0 < m n) (n : ℕ) (y : ℝ) :
    c0 ρ β (m n) (AseqT ρ β m n) y = y / Bseq (fun k => aeff ρ β (m k)) (n + 1) := by
  have ha : ∀ k, 0 ≤ aeff ρ β (m k) := fun k => aeff_nonneg hβ (hm k)
  unfold c0
  rw [AseqT_closed hρ1 hβ hm, kap_split hρ1 hβ (hm n) (Bseq_pos ha n).le]
  rfl

/-- (iii) Comparison: larger effective discount factors give larger coefficients. -/
theorem Bseq_mono {a a' : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (haa : ∀ n, a n ≤ a' n) (n : ℕ) :
    Bseq a n ≤ Bseq a' n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    show 1 + a n * Bseq a n ≤ 1 + a' n * Bseq a' n
    have := mul_le_mul (haa n) ih (Bseq_pos ha n).le ((ha n).trans (haa n))
    linarith

/-- The constant path reproduces 719's geometric sum. -/
lemma Bseq_const (a : ℝ) (n : ℕ) : Bseq (fun _ => a) n = ∑ k ∈ range (n + 1), a ^ k := by
  induction n with
  | zero => simp [Bseq]
  | succ n ih => show 1 + a * Bseq _ n = _; rw [ih, geom_succ]

end ValueCoeffDated

end

#print axioms ValueCoeffDated.AseqT_closed
#print axioms ValueCoeffDated.c0T_closed
