import Mathlib

/-! Stage 733 (draft): the value coefficient for `ρ ≠ 0` under RANDOM (Markov) reaction (719/725/732's open item).

With CRRA/EIS utility and a Markov environment `e`, the root coefficient (725's `Bseq`, `A_n = B_n^{1−ρ}`) obeys
`B_{n+1}(e) = 1 + M_e(B_n)`, where `M_e` is the discounted certainty equivalent of next period's coefficient
(on paper from 695/719: `M_e(B) = (β Σ_{e'} P e e' (m(e') B(e'))^{1−ρ})^{1/ρ'}`, a power mean, scaled). Two
properties of `M_e` are used: it is monotone, and on constants it lies between `alo·c` and `ahi·c`.
(i)   `Bm_bounds`: `1 + alo + … + aloⁿ ≤ B_n(e) ≤ 1 + ahi + … + ahiⁿ` in every state: two-sided geometric bounds
      for ANY monotone certainty equivalent, any sign of `ρ`.
(ii)  `Bm_exact`: if `M_e(c) = a·c` on constants for every state (e.g. i.i.d. environment, where `M_e` does not
      depend on `e`), then `B_n(e) = 1 + a + … + aⁿ` exactly: 719's closed form survives the random reaction.
Not claimed: an exact closed form for general (persistent) Markov reaction with `ρ ≠ 0` (only the bounds); the
derivation of the recursion from the Bellman equation is on paper.
Status: PROVED ON PAPER, Lean draft not yet compiled. 
Update 2026-12-02: closed by later stages: closed form replaced by limit theorem (closed form: none expected) (741, 743).
-/
noncomputable section
open scoped BigOperators
open Finset

namespace MarkovCoeff

lemma gs (a : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1 + 1), a ^ k = 1 + a * ∑ k ∈ range (n + 1), a ^ k := by
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

variable {E : Type*}

/-- The root coefficient under a state-dependent certainty equivalent. -/
def Bm (M : E → (E → ℝ) → ℝ) : ℕ → E → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun e => 1 + M e (Bm M n)

/-- (i) Two-sided geometric bounds. -/
theorem Bm_bounds {M : E → (E → ℝ) → ℝ} (hM : ∀ e (f g : E → ℝ), f ≤ g → M e f ≤ M e g)
    {alo ahi : ℝ} (h0 : 0 ≤ alo) (hle : alo ≤ ahi) (hlo : ∀ e c, 0 ≤ c → alo * c ≤ M e (fun _ => c))
    (hhi : ∀ e c, 0 ≤ c → M e (fun _ => c) ≤ ahi * c) :
    ∀ n e, ∑ k ∈ range (n + 1), alo ^ k ≤ Bm M n e ∧ Bm M n e ≤ ∑ k ∈ range (n + 1), ahi ^ k := by
  intro n
  induction n with
  | zero => intro e; simp [Bm]
  | succ n ih =>
    intro e
    have hL0 : 0 ≤ ∑ k ∈ range (n + 1), alo ^ k := Finset.sum_nonneg fun k _ => pow_nonneg h0 k
    have hU0 : 0 ≤ ∑ k ∈ range (n + 1), ahi ^ k :=
      Finset.sum_nonneg fun k _ => pow_nonneg (h0.trans hle) k
    have hML : alo * ∑ k ∈ range (n + 1), alo ^ k ≤ M e (Bm M n) :=
      (hlo e _ hL0).trans (hM e _ _ fun e' => (ih e').1)
    have hMU : M e (Bm M n) ≤ ahi * ∑ k ∈ range (n + 1), ahi ^ k :=
      (hM e _ _ fun e' => (ih e').2).trans (hhi e _ hU0)
    show _ ≤ 1 + M e (Bm M n) ∧ 1 + M e (Bm M n) ≤ _
    rw [gs, gs]
    exact ⟨by linarith, by linarith⟩

/-- (ii) Exact closed form when the certainty equivalent scales constants by a state-free factor. -/
theorem Bm_exact {M : E → (E → ℝ) → ℝ} (hM : ∀ e (f g : E → ℝ), f ≤ g → M e f ≤ M e g)
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ e c, 0 ≤ c → M e (fun _ => c) = a * c) (n : ℕ) (e : E) :
    Bm M n e = ∑ k ∈ range (n + 1), a ^ k := by
  have h := Bm_bounds hM ha le_rfl (fun e c h => (hc e c h).ge) (fun e c h => (hc e c h).le) n e
  exact le_antisymm h.2 h.1

end MarkovCoeff

end

#print axioms MarkovCoeff.Bm_bounds
#print axioms MarkovCoeff.Bm_exact
