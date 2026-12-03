import OverlapUniqueness

/-! Stage 493 (draft): the saving rate is a household choice.

A household with resources `y > 0` consumes `c > 0` now and buys units `v ≥ 0` at prices `q`, with
`c + q·v ≤ y`. It values `log c + γ Σ_s π_s log W_s(v)`, where `γ > 0` weights the wealth it carries
into the next period.

(i) `joint_optimal`: consuming `y/(1+γ)` and holding a `Kelly` portfolio of size `γ y/(1+γ)` is
    optimal among all affordable plans, whatever the prices and payoffs.
(ii) `joint_unique`: every affordable plan that does as well has the same consumption and the same
     wealth in every state.

So the saving rate `γ/(1+γ)` of stage 491 is derived from preferences when wealth carried forward is
what the household values. The household does not foresee later transfers: with wealth valued
through future pooling or founders' surplus, the saving rate would not be constant. -/
noncomputable section
open scoped BigOperators

namespace SavingChoice
open OverlapUniqueness

variable {Sx J : Type*} [Fintype Sx] [Fintype J]

/-- Value of consuming `c` and carrying the portfolio `v`. -/
def U (γ : ℝ) (π : Sx → ℝ) (R : Sx → J → ℝ) (c : ℝ) (v : J → ℝ) : ℝ :=
  Real.log c + γ * EU π R v

/-- The gap to the candidate plan, split into nonnegative terms. -/
theorem gap {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} {R : Sx → J → ℝ}
    {q u v : J → ℝ} (hk : Kelly π R (γ * y / (1 + γ)) q u)
    (hπ1 : ∑ s, π s = 1) (hc : 0 < c)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y) :
    (c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ))))
      + γ * ∑ s, π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s))
      ≤ U γ π R (y / (1 + γ)) u - U γ π R c v := by
  have hg : 0 < 1 + γ := by linarith
  have hS : 0 < γ * y / (1 + γ) := div_pos (mul_pos hγ hy) hg
  have hcs : 0 < y / (1 + γ) := div_pos hy hg
  have h1 := spend_bound hk hS hv
  have hE : ∑ s, π s * Real.log (W R v s / W R u s) = EU π R v - EU π R u := by
    unfold EU
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.log_div (hWv s).ne' (hk.wpos s).ne', mul_sub]
  have hsum : ∑ s, π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s))
      = ∑ s, π s * (W R v s / W R u s) - 1 - (EU π R v - EU π R u) := by
    rw [← hE]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hπ1]
  have hbud : c / (y / (1 + γ)) + γ * ((∑ j, q j * v j) / (γ * y / (1 + γ))) ≤ 1 + γ := by
    have e : c / (y / (1 + γ)) + γ * ((∑ j, q j * v j) / (γ * y / (1 + γ)))
        = (1 + γ) * ((c + ∑ j, q j * v j) / y) := by
      field_simp
    rw [e]
    have : (c + ∑ j, q j * v j) / y ≤ 1 := (div_le_one hy).2 hb
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 hγ.le
  rw [hsum, Real.log_div hc.ne' hcs.ne']
  unfold U
  nlinarith

theorem log_gap {x : ℝ} (hx : 0 < x) : 0 ≤ x - 1 - Real.log x := by
  linarith [Real.log_le_sub_one_of_pos hx]

/-- (i) The candidate plan is optimal. -/
theorem joint_optimal {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} {R : Sx → J → ℝ}
    {q u v : J → ℝ} (hk : Kelly π R (γ * y / (1 + γ)) q u) (hπ : ∀ s, 0 ≤ π s)
    (hπ1 : ∑ s, π s = 1) (hc : 0 < c)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y) :
    U γ π R c v ≤ U γ π R (y / (1 + γ)) u := by
  have h := gap hγ hy hk hπ1 hc hv hWv hb
  have h1 : 0 ≤ c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ))) :=
    log_gap (div_pos hc (div_pos hy (by linarith)))
  have h2 : 0 ≤ ∑ s, π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hπ s) (log_gap (div_pos (hWv s) (hk.wpos s)))
  linarith [mul_nonneg hγ.le h2]

/-- The candidate plan is affordable. -/
theorem joint_affordable {γ y : ℝ} (hγ : 0 < γ) {π : Sx → ℝ} {R : Sx → J → ℝ}
    {q u : J → ℝ} (hk : Kelly π R (γ * y / (1 + γ)) q u) :
    y / (1 + γ) + ∑ j, q j * u j = y := by
  have hg : 1 + γ ≠ 0 := by linarith
  rw [hk.budget]; field_simp

theorem eq_one_of_log_gap {x : ℝ} (hx : 0 < x) (h : x - 1 - Real.log x = 0) : x = 1 := by
  by_contra hne
  linarith [Real.log_lt_sub_one_of_pos hx hne]

/-- (ii) Any plan that does as well has the same consumption and state wealth. -/
theorem joint_unique {γ y c : ℝ} (hγ : 0 < γ) (hy : 0 < y) {π : Sx → ℝ} {R : Sx → J → ℝ}
    {q u v : J → ℝ} (hk : Kelly π R (γ * y / (1 + γ)) q u) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) (hc : 0 < c)
    (hv : ∀ j, 0 ≤ v j) (hWv : ∀ s, 0 < W R v s) (hb : c + ∑ j, q j * v j ≤ y)
    (hge : U γ π R (y / (1 + γ)) u ≤ U γ π R c v) :
    c = y / (1 + γ) ∧ ∀ s, W R v s = W R u s := by
  have h := gap hγ hy hk hπ1 hc hv hWv hb
  have hcs : 0 < y / (1 + γ) := div_pos hy (by linarith)
  have h1 : 0 ≤ c / (y / (1 + γ)) - 1 - Real.log (c / (y / (1 + γ))) := log_gap (div_pos hc hcs)
  have ht : ∀ s ∈ Finset.univ,
      0 ≤ π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) := fun s _ =>
    mul_nonneg (hπ s).le (log_gap (div_pos (hWv s) (hk.wpos s)))
  have h2 := Finset.sum_nonneg ht
  have h3 := mul_nonneg hγ.le h2
  constructor
  · have := eq_one_of_log_gap (div_pos hc hcs) (by linarith)
    rwa [div_eq_one_iff_eq hcs.ne'] at this
  · intro s
    have hz : ∑ s, π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) = 0 := by
      have : γ * ∑ s, π s * (W R v s / W R u s - 1 - Real.log (W R v s / W R u s)) = 0 := by
        linarith
      exact (mul_eq_zero.1 this).resolve_left hγ.ne'
    have hs := (Finset.sum_eq_zero_iff_of_nonneg ht).1 hz s (Finset.mem_univ s)
    have := eq_one_of_log_gap (div_pos (hWv s) (hk.wpos s))
      ((mul_eq_zero.1 hs).resolve_left (hπ s).ne')
    rwa [div_eq_one_iff_eq (hk.wpos s).ne'] at this

end SavingChoice

end

#print axioms SavingChoice.joint_optimal
#print axioms SavingChoice.joint_affordable
#print axioms SavingChoice.joint_unique
