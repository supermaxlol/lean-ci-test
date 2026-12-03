import SurplusPositive

/-! Stage 656 (draft): uniqueness of the stage 654 step (left OPEN by 654/655).

Next period's terms depend on the anticipated aggregate `A`: return per unit saved `a t A > 0`, lump sum `c t A > 0`.
The only thing that matters for the comparison is the ratio `r t A = c t A / a t A` (the lump sum measured in units of
saving). It rises with `A` when a larger aggregate lowers the return per unit (more projects, lower marginal
payoff) and/or raises the lump sum (pooled share of others' savings, surplus).

(i)   `diff_mono`: if `r t` is nondecreasing in `A`, the value gain from saving more, `V A x₁ − V A x₂` (`x₁ > x₂`),
      is nonincreasing in `A` (decreasing differences).
(ii)  `saving_antitone`: hence (Topkis, with the uniqueness of stage 654) the optimal saving is nonincreasing in `A`.
(iii) `step_unique`: so `A ↦ Σ_h σ h A − A` is strictly decreasing, and the step of stages 654/655 is unique.

With 654 (existence) and 655 (`A > 0`), the step with foreseen surplus exists, is positive and is unique when the
lump-sum-to-return ratio is nondecreasing in the aggregate. Not claimed: uniqueness without that monotonicity.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset

namespace SurplusUnique
open ForeseenSurplus

variable {T : Type*} [Fintype T]

/-- Optimal saving at parameter `A`. -/
def Opt (γ : ℝ) (π : T → ℝ) (a c : ℝ → T → ℝ) (y A x : ℝ) : Prop :=
  x ∈ Ico (0 : ℝ) y ∧ ∀ x' ∈ Ico (0 : ℝ) y, V γ π (a A) (c A) y x' ≤ V γ π (a A) (c A) y x

/-- One state's term: the gain ratio falls as `r = c/a` rises. -/
lemma ratio_le {a₁ c₁ a₂ c₂ x₁ x₂ : ℝ} (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hx₂ : 0 ≤ x₂) (hx : x₂ < x₁) (hr : c₁ / a₁ ≤ c₂ / a₂) :
    (a₂ * x₁ + c₂) / (a₂ * x₂ + c₂) ≤ (a₁ * x₁ + c₁) / (a₁ * x₂ + c₁) := by
  have p1 : 0 < a₁ * x₂ + c₁ := by nlinarith
  have p2 : 0 < a₂ * x₂ + c₂ := by nlinarith
  rw [div_le_div_iff₀ p2 p1]
  rw [div_le_div_iff₀ ha₁ ha₂] at hr
  nlinarith [mul_le_mul_of_nonneg_left hr (sub_nonneg.2 hx.le)]

/-- (i) Decreasing differences. -/
theorem diff_mono {γ : ℝ} (hγ : 0 ≤ γ) {π : T → ℝ} (hπ : ∀ t, 0 ≤ π t) {a c : ℝ → T → ℝ}
    (ha : ∀ A t, 0 < a A t) (hc : ∀ A t, 0 < c A t)
    (hr : ∀ t, Monotone fun A => c A t / a A t) {y x₁ x₂ A B : ℝ} (hx₂ : 0 ≤ x₂) (hx : x₂ < x₁)
    (hAB : A ≤ B) :
    V γ π (a B) (c B) y x₁ - V γ π (a B) (c B) y x₂ ≤ V γ π (a A) (c A) y x₁ - V γ π (a A) (c A) y x₂ := by
  unfold V
  have key : ∀ t, Real.log (a B t * x₁ + c B t) - Real.log (a B t * x₂ + c B t)
      ≤ Real.log (a A t * x₁ + c A t) - Real.log (a A t * x₂ + c A t) := fun t => by
    have q1 : 0 < a B t * x₂ + c B t := by nlinarith [ha B t, hc B t]
    have q2 : 0 < a A t * x₂ + c A t := by nlinarith [ha A t, hc A t]
    have q3 : 0 < a B t * x₁ + c B t := by nlinarith [ha B t, hc B t]
    have q4 : 0 < a A t * x₁ + c A t := by nlinarith [ha A t, hc A t]
    rw [← Real.log_div q3.ne' q1.ne', ← Real.log_div q4.ne' q2.ne']
    exact Real.log_le_log (div_pos q3 q1)
      (ratio_le (ha A t) (hc A t) (ha B t) (hc B t) hx₂ hx (hr t hAB))
  have hs : ∑ t, π t * Real.log (a B t * x₁ + c B t) - ∑ t, π t * Real.log (a B t * x₂ + c B t)
      ≤ ∑ t, π t * Real.log (a A t * x₁ + c A t) - ∑ t, π t * Real.log (a A t * x₂ + c A t) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_le_sum fun t _ => by
      rw [← mul_sub, ← mul_sub]; exact mul_le_mul_of_nonneg_left (key t) (hπ t)
  nlinarith [mul_le_mul_of_nonneg_left hs hγ]

/-- (ii) Optimal saving is nonincreasing in the anticipated aggregate. -/
theorem saving_antitone {γ : ℝ} (hγ : 0 ≤ γ) {π : T → ℝ} (hπ : ∀ t, 0 ≤ π t) {a c : ℝ → T → ℝ}
    (ha : ∀ A t, 0 < a A t) (hc : ∀ A t, 0 < c A t)
    (hr : ∀ t, Monotone fun A => c A t / a A t) {y A B xA xB : ℝ} (hAB : A ≤ B)
    (hA : Opt γ π a c y A xA) (hB : Opt γ π a c y B xB) : xB ≤ xA := by
  by_contra hlt
  push_neg at hlt
  have hd := diff_mono hγ hπ ha hc hr (y := y) hA.1.1 hlt hAB
  have h1 := hA.2 xB hB.1
  have hAopt : Opt γ π a c y B xA := ⟨hA.1, fun x' hx' => (hB.2 x' hx').trans (by linarith)⟩
  have := opt_unique hγ hπ (ha B) (hc B) hAopt.1 hB.1 hAopt.2 hB.2
  linarith

/-- (iii) The step is unique. -/
theorem step_unique {Hh : Type*} [Fintype Hh] {σ : Hh → ℝ → ℝ} {D : Set ℝ}
    (hσ : ∀ h, AntitoneOn (σ h) D) {A B : ℝ} (hA : A ∈ D) (hB : B ∈ D)
    (hfA : ∑ h, σ h A = A) (hfB : ∑ h, σ h B = B) : A = B := by
  rcases lt_trichotomy A B with h | h | h
  · have : ∑ k, σ k B ≤ ∑ k, σ k A := sum_le_sum fun k _ => hσ k hA hB h.le
    linarith
  · exact h
  · have : ∑ k, σ k A ≤ ∑ k, σ k B := sum_le_sum fun k _ => hσ k hB hA h.le
    linarith

end SurplusUnique

end

#print axioms SurplusUnique.saving_antitone
#print axioms SurplusUnique.step_unique
