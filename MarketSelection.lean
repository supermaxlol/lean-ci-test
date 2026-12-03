import BeliefGrowth

/-! Stage 535 (draft): which beliefs gain wealth.

In stage 528's log-utility market, wealth shares move by belief divided by the wealth-weighted belief. Let `q` be the
true probabilities of states.

(i) `ratio_step`: the wealth ratio of two households changes by the ratio of their beliefs in the realised state.
(ii) `log_ratio_step`: so the log wealth ratio changes by `log π h s − log π k s`.
(iii) `kl_nonneg`: Gibbs' inequality, `KL(q‖π) ≥ 0` for probability vectors.
(iv) `drift_eq_kl`: the expected change of the log ratio under `q` is `KL(q‖π k) − KL(q‖π h)`.
(v) `accurate_gains`: if `h` holds the true belief, the expected change is `KL(q‖π k) ≥ 0`, and strictly positive
    when `π k ≠ q`.

Status: (i)–(v) PROVED (algebra and expectation in one period). The almost-sure version (the accurate household's share
tends to one, states i.i.d.) is stage 545 (`SelectionAS`), via Mathlib's strong law. Nothing here says
which beliefs are morally or legally better; "accurate" means close to `q` in KL. -/
noncomputable section
open scoped BigOperators

namespace MarketSelection
open BeliefGrowth

variable {Hh Sx : Type*} [Fintype Hh] [Fintype Sx]

/-- Kullback–Leibler divergence of `π` from `q`. -/
def KL (q π : Sx → ℝ) : ℝ := ∑ s, q s * Real.log (q s / π s)

variable {S : Hh → ℝ} {π : Hh → Sx → ℝ}

omit [Fintype Sx] in
/-- (i) The wealth ratio moves by the belief ratio. -/
theorem ratio_step [Nonempty Hh] (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) {R : Sx → ℝ}
    (hR : ∀ s, 0 < R s) (h k : Hh) (s : Sx) :
    W R S π h s / W R S π k s = (S h / S k) * (π h s / π k s) := by
  unfold W
  have := P_pos hS hπ s
  have := hR s
  have := hS k
  have := hπ k s
  field_simp

omit [Fintype Sx] in
/-- (ii) The log wealth ratio moves by the log belief ratio. -/
theorem log_ratio_step [Nonempty Hh] (hS : ∀ h, 0 < S h) (hπ : ∀ h s, 0 < π h s) {R : Sx → ℝ}
    (hR : ∀ s, 0 < R s) (h k : Hh) (s : Sx) :
    Real.log (W R S π h s / W R S π k s) - Real.log (S h / S k)
      = Real.log (π h s) - Real.log (π k s) := by
  rw [ratio_step hS hπ hR, Real.log_mul (div_pos (hS h) (hS k)).ne' (div_pos (hπ h s) (hπ k s)).ne',
    Real.log_div (hπ h s).ne' (hπ k s).ne']
  ring

/-- (iii) Gibbs' inequality. -/
theorem kl_nonneg {q p : Sx → ℝ} (hq : ∀ s, 0 < q s) (hp : ∀ s, 0 < p s) (hq1 : ∑ s, q s = 1)
    (hp1 : ∑ s, p s = 1) : 0 ≤ KL q p := by
  have key : ∀ s, q s * Real.log (p s / q s) ≤ p s - q s := fun s => by
    have := Real.log_le_sub_one_of_pos (div_pos (hp s) (hq s))
    have e : q s * (p s / q s - 1) = p s - q s := by have := hq s; field_simp
    have m := mul_le_mul_of_nonneg_left this (hq s).le
    rw [e] at m; exact m
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => key s
  rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at hsum
  have e : ∀ s, q s * Real.log (q s / p s) = -(q s * Real.log (p s / q s)) := fun s => by
    rw [Real.log_div (hq s).ne' (hp s).ne', Real.log_div (hp s).ne' (hq s).ne']; ring
  unfold KL
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_neg_distrib]
  linarith

omit [Fintype Hh] in
/-- (iv) Expected drift of the log wealth ratio. -/
theorem drift_eq_kl {q : Sx → ℝ} (hq : ∀ s, 0 < q s) (hπ : ∀ h s, 0 < π h s) (h k : Hh) :
    ∑ s, q s * (Real.log (π h s) - Real.log (π k s)) = KL q (π k) - KL q (π h) := by
  unfold KL
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Real.log_div (hq s).ne' (hπ k s).ne', Real.log_div (hq s).ne' (hπ h s).ne']
  ring

omit [Fintype Hh] in
/-- (v) The household with the true belief gains in expectation, strictly if the other is wrong. -/
theorem accurate_gains {q : Sx → ℝ} (hq : ∀ s, 0 < q s) (hq1 : ∑ s, q s = 1)
    (hπ : ∀ h s, 0 < π h s) (hπ1 : ∀ h, ∑ s, π h s = 1) {h k : Hh} (htrue : π h = q) :
    0 ≤ ∑ s, q s * (Real.log (π h s) - Real.log (π k s)) ∧
      (π k ≠ q → 0 < ∑ s, q s * (Real.log (π h s) - Real.log (π k s))) := by
  have hKh : KL q (π h) = 0 := by
    unfold KL; rw [htrue]; simp [div_self (hq _).ne']
  rw [drift_eq_kl hq hπ h k, hKh, sub_zero]
  refine ⟨kl_nonneg hq (hπ k) hq1 (hπ1 k), fun hne => ?_⟩
  obtain ⟨s0, hs0⟩ : ∃ s, π k s ≠ q s := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have key : ∀ s, q s * Real.log (π k s / q s) ≤ π k s - q s := fun s => by
    have := Real.log_le_sub_one_of_pos (div_pos (hπ k s) (hq s))
    have e : q s * (π k s / q s - 1) = π k s - q s := by have := hq s; field_simp
    have m := mul_le_mul_of_nonneg_left this (hq s).le
    rw [e] at m; exact m
  have kstrict : q s0 * Real.log (π k s0 / q s0) < π k s0 - q s0 := by
    have hne1 : π k s0 / q s0 ≠ 1 := fun h1 => hs0 (by have := hq s0; field_simp at h1; linarith)
    have := Real.log_lt_sub_one_of_pos (div_pos (hπ k s0) (hq s0)) hne1
    have e : q s0 * (π k s0 / q s0 - 1) = π k s0 - q s0 := by have := hq s0; field_simp
    have m := mul_lt_mul_of_pos_left this (hq s0)
    rw [e] at m; exact m
  have hsum := Finset.sum_lt_sum (fun s (_ : s ∈ Finset.univ) => key s) ⟨s0, Finset.mem_univ _, kstrict⟩
  rw [Finset.sum_sub_distrib, hπ1 k, hq1, sub_self] at hsum
  have e : ∀ s, q s * Real.log (q s / π k s) = -(q s * Real.log (π k s / q s)) := fun s => by
    rw [Real.log_div (hq s).ne' (hπ k s).ne', Real.log_div (hπ k s).ne' (hq s).ne']; ring
  unfold KL
  rw [Finset.sum_congr rfl fun s _ => e s, Finset.sum_neg_distrib]
  linarith

end MarketSelection

end

#print axioms MarketSelection.ratio_step
#print axioms MarketSelection.log_ratio_step
#print axioms MarketSelection.kl_nonneg
#print axioms MarketSelection.drift_eq_kl
#print axioms MarketSelection.accurate_gains
