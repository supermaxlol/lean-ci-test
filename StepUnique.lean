import ForeseenSurplus

/-! Stage 665 (draft): uniqueness of the foreseen-surplus step (654's open item "uniqueness of the step").

In 654 household `h` facing anticipated aggregate `A` saves `σ_h(A)`, the unique maximiser over `[0, y_h)` of
`log(y − x) + γ Σ π_t log(a_t(A) x + c_t(A))`, and a step is a fixed point `A = Σ_h σ_h(A)`.

(i)   `log_gap_mono`: for `x ≤ x'`, the gain `log(a x' + c) − log(a x + c)` rises with `a` and falls with `c`
      (it reduces to `(x' − x)(a c' − a' c) ≥ 0`).
(ii)  `saving_anti`: if `a' ≤ a` and `c' ≥ c` statewise, the optimum under `(a', c')` is at most the optimum under
      `(a, c)` (a Topkis argument made elementary: a larger saving would also be optimal under `(a, c)`,
      contradicting 654's `opt_unique`).
(iii) `sigma_anti`: if, as aggregate saving rises, the pooled return per unit `a_t(A)` does not rise (dilution) and
      the lump-sum part `c_t(A)` (others' pooled savings, the foreseen surplus share) does not fall, then each
      `σ_h` is nonincreasing in `A`.
(iv)  `fixed_unique`: then `A ↦ Σ σ_h(A) − A` is strictly decreasing, so the step is unique. With 654's existence the
      step exists and is unique.

Not claimed: uniqueness when `a` rises with `A` (increasing returns to pooling); then multiple steps are possible.
No derivatives are used. Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset

namespace StepUnique
open ForeseenSurplus

variable {T : Type*} [Fintype T]

/-- (i) The gain from saving more rises with the return and falls with the lump sum. -/
lemma log_gap_mono {a a' c c' x x' : ℝ} (ha' : 0 < a') (haa : a' ≤ a) (hc : 0 < c) (hcc : c ≤ c')
    (hx : 0 ≤ x) (hxx : x ≤ x') :
    Real.log (a' * x' + c') - Real.log (a' * x + c') ≤ Real.log (a * x' + c) - Real.log (a * x + c) := by
  have ha : 0 < a := ha'.trans_le haa
  have hc' : 0 < c' := hc.trans_le hcc
  have p1 : 0 < a' * x' + c' := by nlinarith
  have p2 : 0 < a' * x + c' := by nlinarith
  have p3 : 0 < a * x' + c := by nlinarith
  have p4 : 0 < a * x + c := by nlinarith
  rw [← Real.log_div p1.ne' p2.ne', ← Real.log_div p3.ne' p4.ne']
  refine Real.log_le_log (div_pos p1 p2) ?_
  rw [div_le_div_iff₀ p2 p4]
  have hk : 0 ≤ a * c' - a' * c := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hxx) hk]

/-- (ii) Lower returns and higher lump sums lower the optimal saving. -/
theorem saving_anti {γ : ℝ} (hγ : 0 ≤ γ) {π a a' c c' : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (ha' : ∀ t, 0 < a' t)
    (haa : ∀ t, a' t ≤ a t) (hc : ∀ t, 0 < c t) (hcc : ∀ t, c t ≤ c' t) {y x x' : ℝ}
    (hx : x ∈ Ico (0 : ℝ) y) (hm : ∀ z ∈ Ico (0 : ℝ) y, V γ π a c y z ≤ V γ π a c y x)
    (hx' : x' ∈ Ico (0 : ℝ) y) (hm' : ∀ z ∈ Ico (0 : ℝ) y, V γ π a' c' y z ≤ V γ π a' c' y x') : x' ≤ x := by
  by_contra hlt
  push Not at hlt
  have ha : ∀ t, 0 < a t := fun t => (ha' t).trans_le (haa t)
  -- under (a, c), x' does at least as well as x
  have hgain : V γ π a' c' y x' - V γ π a' c' y x ≤ V γ π a c y x' - V γ π a c y x := by
    unfold V
    have : γ * ∑ t, π t * Real.log (a' t * x' + c' t) - γ * ∑ t, π t * Real.log (a' t * x + c' t)
        ≤ γ * ∑ t, π t * Real.log (a t * x' + c t) - γ * ∑ t, π t * Real.log (a t * x + c t) := by
      rw [← mul_sub, ← mul_sub, ← sum_sub_distrib, ← sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) hγ
      rw [← mul_sub, ← mul_sub]
      exact mul_le_mul_of_nonneg_left
        (log_gap_mono (ha' t) (haa t) (hc t) (hcc t) hx.1 hlt.le) (hπ t)
    linarith
  have h1 : 0 ≤ V γ π a' c' y x' - V γ π a' c' y x := sub_nonneg.2 (hm' x hx)
  have hopt' : ∀ z ∈ Ico (0 : ℝ) y, V γ π a c y z ≤ V γ π a c y x' := fun z hz => by
    have := hm z hz; linarith
  have := opt_unique hγ hπ ha hc hx hx' hm hopt'
  linarith

/-- (iii) Dilution plus non-falling lump sums: each household's saving is nonincreasing in the aggregate. -/
theorem sigma_anti {γ : ℝ} (hγ : 0 ≤ γ) {π : T → ℝ} (hπ : ∀ t, 0 ≤ π t) {a c : ℝ → T → ℝ}
    (ha : ∀ A t, 0 < a A t) (hc : ∀ A t, 0 < c A t) (hadil : ∀ A B, A ≤ B → ∀ t, a B t ≤ a A t)
    (hcup : ∀ A B, A ≤ B → ∀ t, c A t ≤ c B t) {y : ℝ} {σ : ℝ → ℝ}
    (hσ : ∀ A, σ A ∈ Ico (0 : ℝ) y)
    (hopt : ∀ A, ∀ z ∈ Ico (0 : ℝ) y, V γ π (a A) (c A) y z ≤ V γ π (a A) (c A) y (σ A)) :
    Antitone σ := fun A B hAB =>
  saving_anti hγ hπ (ha B) (hadil A B hAB) (hc A) (hcup A B hAB) (hσ A) (hopt A) (hσ B) (hopt B)

/-- (iv) Nonincreasing individual savings give at most one step. -/
theorem fixed_unique {Hh : Type*} [Fintype Hh] {σ : Hh → ℝ → ℝ} (hσ : ∀ h, Antitone (σ h)) {A B : ℝ}
    (hA : ∑ h, σ h A = A) (hB : ∑ h, σ h B = B) : A = B := by
  rcases lt_trichotomy A B with h | h | h
  · have : ∑ k, σ k B ≤ ∑ k, σ k A := sum_le_sum fun k _ => hσ k h.le
    linarith
  · exact h
  · have : ∑ k, σ k A ≤ ∑ k, σ k B := sum_le_sum fun k _ => hσ k h.le
    linarith

end StepUnique

end

#print axioms StepUnique.saving_anti
#print axioms StepUnique.sigma_anti
#print axioms StepUnique.fixed_unique
