import SurplusUnique

/-! Stage 765 (draft): without the monotone ratio the step of Stage 654 need NOT be unique (NEGATIVE; the
open item of Stage 656).

Stage 656 proved the step unique when, in every state, `c/a` (next period's lump sum over the return per unit
saved) does not fall as the anticipated aggregate `A` rises. Drop that condition. One household, one state,
`a = 1`, lump sum `c(A) = γ y − (1 + γ) A`, which falls in `A`. The first-order condition
`1/(y − x) = γ/(x + c(A))` gives optimal saving `x = A` at EVERY `A` with `0 < A < γ y/(1 + γ)`:
(i)  `opt_at`: saving `A` is optimal when the aggregate `A` is anticipated (the proof uses `log t ≤ t − 1`);
(ii) `continuum`: so every such `A` is a step (anticipated aggregate = aggregate saved), a continuum of steps.
Only `c/a` enters the household problem, so the same holds with a fixed lump sum and a return per unit
`a(A) = 1/c(A)` that rises with the aggregate (increasing returns to aggregate saving).
(iii) `opt_rate`, `rates_continuum`: the same holds for ANY positive return `a(A) = α(A)` with lump sum
     `c(A) = α(A)(γ y − (1 + γ) A)`, since `α` cancels from the comparison. With `α(A) = 1 + A`, every
     `A ∈ (0, γ y/(1+γ))` is a step and distinct steps carry distinct return rates: neither the step nor the
     equilibrium rate is unique.
So the monotone ratio cannot simply be dropped: uniqueness needs some such condition.
Status: draft. -/
noncomputable section
open Set

namespace StepMultiple
open ForeseenSurplus SurplusUnique

/-- The lump sum: falls as the anticipated aggregate rises. -/
def c (γ y : ℝ) (B : ℝ) (_ : Unit) : ℝ := γ * y - (1 + γ) * B

theorem opt_at {γ y A : ℝ} (hγ : 0 < γ) (hA0 : 0 < A) (hAy : (1 + γ) * A < γ * y) :
    Opt γ (fun _ : Unit => (1 : ℝ)) (fun _ _ => (1 : ℝ)) (c γ y) y A A := by
  have hy : A < y := by nlinarith
  refine ⟨⟨hA0.le, hy⟩, fun x hx => ?_⟩
  simp only [V, c, Fintype.univ_punit, Finset.sum_singleton, one_mul]
  have h1 : 0 < y - A := by linarith
  have h2 : 0 < A + (γ * y - (1 + γ) * A) := by linarith
  have hx1 : 0 < y - x := by linarith [hx.2]
  have hx2 : 0 < x + (γ * y - (1 + γ) * A) := by linarith [hx.1]
  have e1 := Real.log_le_sub_one_of_pos (div_pos hx1 h1)
  have e2 := Real.log_le_sub_one_of_pos (div_pos hx2 h2)
  rw [Real.log_div hx1.ne' h1.ne'] at e1
  rw [Real.log_div hx2.ne' h2.ne'] at e2
  have foc : A + (γ * y - (1 + γ) * A) = γ * (y - A) := by ring
  have key : (y - x) / (y - A) - 1 + γ * ((x + (γ * y - (1 + γ) * A)) / (A + (γ * y - (1 + γ) * A)) - 1)
      = 0 := by
    rw [foc]; field_simp; ring
  have e2' := mul_le_mul_of_nonneg_left e2 hγ.le
  nlinarith

/-- (ii) A continuum of steps. -/
theorem continuum {γ y : ℝ} (hγ : 0 < γ) :
    ∀ A ∈ Ioo (0 : ℝ) (γ * y / (1 + γ)),
      Opt γ (fun _ : Unit => (1 : ℝ)) (fun _ _ => (1 : ℝ)) (c γ y) y A A ∧
      ∑ _h : Unit, A = A ∧ ¬ Monotone fun B => c γ y B () / 1 := by
  intro A hA
  have h1 : 0 < 1 + γ := by linarith
  have hAy : (1 + γ) * A < γ * y := by
    have := hA.2; rw [lt_div_iff₀ h1] at this; linarith
  refine ⟨opt_at hγ hA.1 hAy, by simp, fun hm => ?_⟩
  have := hm (show (0 : ℝ) ≤ 1 by norm_num)
  simp only [c, div_one] at this
  linarith

/-- Lump sum scaled by a return function `α`. -/
def ca (γ y : ℝ) (α : ℝ → ℝ) (B : ℝ) (_ : Unit) : ℝ := α B * (γ * y - (1 + γ) * B)

/-- (iii) Saving `A` is optimal for any positive return `α A`. -/
theorem opt_rate {γ y A : ℝ} {α : ℝ → ℝ} (hγ : 0 < γ) (hα : 0 < α A) (hA0 : 0 < A)
    (hAy : (1 + γ) * A < γ * y) :
    Opt γ (fun _ : Unit => (1 : ℝ)) (fun B _ => α B) (ca γ y α) y A A := by
  have h0 := opt_at hγ hA0 hAy
  refine ⟨h0.1, fun x hx => ?_⟩
  have h := h0.2 x hx
  simp only [V, c, Fintype.univ_punit, Finset.sum_singleton, one_mul] at h
  simp only [V, ca, Fintype.univ_punit, Finset.sum_singleton, one_mul]
  have hx2 : 0 < x + (γ * y - (1 + γ) * A) := by linarith [hx.1]
  have hA2 : 0 < A + (γ * y - (1 + γ) * A) := by linarith
  rw [← mul_add, ← mul_add, Real.log_mul hα.ne' hx2.ne', Real.log_mul hα.ne' hA2.ne']
  nlinarith

/-- (iii) A continuum of steps with pairwise different return rates. -/
theorem rates_continuum {γ y : ℝ} (hγ : 0 < γ) :
    (∀ A ∈ Ioo (0 : ℝ) (γ * y / (1 + γ)),
      Opt γ (fun _ : Unit => (1 : ℝ)) (fun B _ => 1 + B) (ca γ y fun B => 1 + B) y A A) ∧
    ∀ A₁ A₂ : ℝ, A₁ ≠ A₂ → (1 + A₁) ≠ (1 + A₂) := by
  refine ⟨fun A hA => ?_, fun A₁ A₂ h e => h (by linarith)⟩
  have h1 : 0 < 1 + γ := by linarith
  have hAy : (1 + γ) * A < γ * y := by
    have := hA.2; rw [lt_div_iff₀ h1] at this; linarith
  exact opt_rate (α := fun B => 1 + B) hγ (by linarith [hA.1]) hA.1 hAy

end StepMultiple

end

#print axioms StepMultiple.opt_at
#print axioms StepMultiple.continuum
#print axioms StepMultiple.opt_rate
#print axioms StepMultiple.rates_continuum
