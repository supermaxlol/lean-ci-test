import MarkovHom

/-! Stage 772 (draft): power-mean certainty equivalents satisfy 743's hypotheses (closes the "Lean proof of
power-mean homogeneity" item; 743 stated it as a hypothesis).

For state-dependent discount factors `a e ≥ 0`, transition weights `π e x ≥ 0` with `∑ₓ π e x = 1`, and any exponent
`r > 0` (in particular `0 < r < 1`, where Blackwell discounting fails and 741 does not apply), let
`pm e f = a e · (∑ₓ π e x · max (f x) 0 ^ r)^{1/r}`. 743 quantifies over all real `f`, so the power mean is taken of
the positive part; on the nonnegative values that 743 actually uses it is the ordinary power mean.
(i)   `pm_mono`: monotone.
(ii)  `pm_hom`: positively homogeneous of degree 1.
(iii) `pm_const`: `pm e (const c) = a e · c` for `c ≥ 0`, so 733's bound holds with `ahi = max a`.
(iv)  `power_mean_limit`: with `a e ≤ ahi < 1`, 743's `coeff_limit_hom` applies: the root coefficients converge to the
      unique nonnegative solution of `B e = 1 + pm e B`.
Not claimed: negative exponents (the power mean of a vector with a zero entry is 0 there, which Lean's `0 ^ r = 0`
convention does not reproduce; a separate definition would be needed).
Status: draft. -/
noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace PowerMeanHom

variable {E : Type*} [Fintype E]

/-- The power-mean certainty equivalent of the positive part. -/
def pm (a : E → ℝ) (π : E → E → ℝ) (r : ℝ) (e : E) (f : E → ℝ) : ℝ :=
  a e * (∑ x, π e x * max (f x) 0 ^ r) ^ (1 / r)

variable {a : E → ℝ} {π : E → E → ℝ} {r : ℝ}

lemma sum_nonneg' (hπ : ∀ e x, 0 ≤ π e x) (e : E) (f : E → ℝ) :
    0 ≤ ∑ x, π e x * max (f x) 0 ^ r :=
  sum_nonneg fun x _ => mul_nonneg (hπ e x) (Real.rpow_nonneg (le_max_right _ _) _)

/-- (i) Monotone. -/
theorem pm_mono (ha : ∀ e, 0 ≤ a e) (hπ : ∀ e x, 0 ≤ π e x) (hr : 0 < r) :
    ∀ e (f g : E → ℝ), f ≤ g → pm a π r e f ≤ pm a π r e g := by
  intro e f g hfg
  unfold pm
  refine mul_le_mul_of_nonneg_left ?_ (ha e)
  refine Real.rpow_le_rpow (sum_nonneg' hπ e f) ?_ (one_div_pos.2 hr).le
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max (hfg x) le_rfl) hr.le) (hπ e x)

/-- (ii) Positively homogeneous of degree 1. -/
theorem pm_hom (hπ : ∀ e x, 0 ≤ π e x) (hr : 0 < r) :
    ∀ e (f : E → ℝ) (c : ℝ), 0 ≤ c → pm a π r e (fun x => c * f x) = c * pm a π r e f := by
  intro e f c hc
  unfold pm
  have hsum : ∑ x, π e x * max (c * f x) 0 ^ r = c ^ r * ∑ x, π e x * max (f x) 0 ^ r := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have hmax : max (c * f x) 0 = c * max (f x) 0 := by
      rw [mul_max_of_nonneg (f x) 0 hc, mul_zero]
    rw [hmax, Real.mul_rpow hc (le_max_right _ _)]
    ring
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg hc _) (sum_nonneg' hπ e f), ← Real.rpow_mul hc,
    mul_one_div_cancel hr.ne', Real.rpow_one]
  ring

/-- (iii) Constants: `pm e (const c) = a e · c`. -/
theorem pm_const (hπ1 : ∀ e, ∑ x, π e x = 1) (hr : 0 < r) (e : E) {c : ℝ} (hc : 0 ≤ c) :
    pm a π r e (fun _ => c) = a e * c := by
  unfold pm
  rw [max_eq_left hc, ← Finset.sum_mul, hπ1, one_mul, ← Real.rpow_mul hc, mul_one_div_cancel hr.ne',
    Real.rpow_one]

/-- (iv) 743 applies to power means of every positive exponent. -/
theorem power_mean_limit (ha : ∀ e, 0 ≤ a e) (hπ : ∀ e x, 0 ≤ π e x) (hπ1 : ∀ e, ∑ x, π e x = 1)
    (hr : 0 < r) {ahi : ℝ} (hahi : ∀ e, a e ≤ ahi) (h0 : 0 ≤ ahi) (h1 : ahi < 1) :
    ∃ Bs : E → ℝ, (∀ e, Bs e = 1 + pm a π r e Bs) ∧ 0 ≤ Bs ∧
      (∀ W : E → ℝ, (∀ e, W e = 1 + pm a π r e W) → 0 ≤ W → W = Bs) ∧
      Tendsto (fun n => MarkovCoeff.Bm (pm a π r) n) atTop (𝓝 Bs) := by
  exact MarkovHom.coeff_limit_hom (pm_mono ha hπ hr) (pm_hom hπ hr) h0 h1
    (fun e c hc => by rw [pm_const hπ1 hr e hc]; exact mul_le_mul_of_nonneg_right (hahi e) hc)

end PowerMeanHom

end

#print axioms PowerMeanHom.pm_mono
#print axioms PowerMeanHom.pm_hom
#print axioms PowerMeanHom.pm_const
#print axioms PowerMeanHom.power_mean_limit
