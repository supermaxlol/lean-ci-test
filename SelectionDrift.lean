import SelectionAS

/-! Stage 546 (draft): market selection when saving rates differ.

Stage 545 assumes a common saving fraction. With fractions `b h`, `b k`, the wealth ratio moves each period by
`(b h / b k) · (π h s / π k s)`, so the log ratio gains the fixed amount `log (b h / b k)` per period.

(i) `log_ratio_sum`: along a path, the log wealth ratio is its start plus the summed `log (b h / b k) + d`.
(ii) `ratio_zero_ae`: if `KL(q‖π k) − KL(q‖π h) + log (b h / b k) > 0`, then `W k / W h → 0` almost surely.
(iii) `saver_wins_ae`: with equal beliefs, the household that saves the larger fraction takes over almost surely.

Status: PROVED under stage 545's assumptions with the saving fractions fixed. So accuracy alone does not decide
survival: a household with the true belief but a low enough saving fraction loses to one with a wrong belief who
saves more (whenever the sum above is negative, apply (ii) with the roles swapped). The case where the sum is
exactly zero is stage 557 (`KnifeEdge`). -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace SelectionDrift
open MarketSelection SelectionAS

variable {Hh Sx : Type*} [Fintype Hh] [Fintype Sx]

omit [Fintype Hh] [Fintype Sx] in
/-- (i) The log wealth ratio along a path, with a saving drift `c`. -/
theorem log_ratio_sum {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {T : ℕ → Hh → ℝ}
    (hT : ∀ t h, 0 < T t h) {ω : ℕ → Sx} {h k : Hh} {β : ℝ} (hβ : 0 < β)
    (hstep : ∀ t, T (t + 1) h / T (t + 1) k = T t h / T t k * (β * (π h (ω t) / π k (ω t))))
    (n : ℕ) :
    Real.log (T n h / T n k)
      = Real.log (T 0 h / T 0 k) + ∑ i ∈ range n, (Real.log β + d π h k (ω i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, hstep, Real.log_mul (div_pos (hT n h) (hT n k)).ne'
      (mul_pos hβ (div_pos (hπ h _) (hπ k _))).ne', Real.log_mul hβ.ne'
      (div_pos (hπ h _) (hπ k _)).ne', Real.log_div (hπ h _).ne' (hπ k _).ne', ih]
    unfold d
    ring

variable [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype Hh] in
/-- (ii) Positive total drift: `k`'s wealth vanishes relative to `h`'s, almost surely. -/
theorem ratio_zero_ae {q : Sx → ℝ} (hq1 : ∑ s, q s = 1) {π : Hh → Sx → ℝ}
    (hπ : ∀ h s, 0 < π h s) {h k : Hh} {β : ℝ} (hβ : 0 < β)
    (hpos : 0 < Real.log β + ∑ s, q s * d π h k s) {ω : ℕ → Ω → Sx}
    (hm : ∀ i, Measurable (ω i)) (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {T : Ω → ℕ → Hh → ℝ} (hT : ∀ x t h, 0 < T x t h)
    (hstep : ∀ x t, T x (t + 1) h / T x (t + 1) k
      = T x t h / T x t k * (β * (π h (ω t x) / π k (ω t x)))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => T x n k / T x n h) atTop (𝓝 0) := by
  let f : Sx → ℝ := fun s => Real.log β + d π h k s
  have hf : Measurable f := measurable_of_countable f
  let X : ℕ → Ω → ℝ := fun i x => f (ω i x)
  have hint : Integrable (X 0) μ :=
    (integrable_map_measure hf.aestronglyMeasurable (hm 0).aemeasurable).1 Integrable.of_finite
  have hindX : Pairwise fun i j => IndepFun (X i) (X j) μ := fun i j hij => (hind hij).comp hf hf
  have hidX : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i => (hid i).comp hf
  have hmean : μ[X 0] = Real.log β + ∑ s, q s * d π h k s := by
    rw [show μ[X 0] = ∑ s, q s * f s from mean_eq (hm 0) hlaw f]
    simp only [f, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul]
  filter_upwards [strong_law_ae_real X hint hindX hidX] with x hx
  rw [hmean] at hx
  have hsum := sum_atTop hpos hx
  have hlog : Tendsto (fun n => Real.log (T x n h / T x n k)) atTop atTop := by
    have e := fun n => log_ratio_sum hπ (hT x) hβ (hstep x) n
    rw [show (fun n => Real.log (T x n h / T x n k)) = fun n => Real.log (T x 0 h / T x 0 k)
        + ∑ i ∈ range n, (Real.log β + d π h k (ω i x)) from funext e]
    exact tendsto_atTop_add_const_left _ _ hsum
  have hrat : Tendsto (fun n => T x n h / T x n k) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hlog).congr fun n => ?_
    simp only [Function.comp]
    exact Real.exp_log (div_pos (hT x n h) (hT x n k))
  refine (tendsto_inv_atTop_zero.comp hrat).congr fun n => ?_
  simp only [Function.comp, inv_div]

omit [Fintype Hh] in
/-- (iii) Equal beliefs: the larger saver takes over. -/
theorem saver_wins_ae {q : Sx → ℝ} (hq1 : ∑ s, q s = 1) {π : Hh → Sx → ℝ}
    (hπ : ∀ h s, 0 < π h s) {h k : Hh} (hsame : π h = π k) {β : ℝ} (hβ : 1 < β)
    {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {T : Ω → ℕ → Hh → ℝ} (hT : ∀ x t h, 0 < T x t h)
    (hstep : ∀ x t, T x (t + 1) h / T x (t + 1) k
      = T x t h / T x t k * (β * (π h (ω t x) / π k (ω t x)))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => T x n k / T x n h) atTop (𝓝 0) := by
  have hd : ∀ s, d π h k s = 0 := fun s => by unfold d; rw [hsame, sub_self]
  have hpos : 0 < Real.log β + ∑ s, q s * d π h k s := by
    simp only [hd, mul_zero, Finset.sum_const_zero, add_zero]
    exact Real.log_pos hβ
  exact ratio_zero_ae hq1 hπ (by linarith) hpos hm hind hid hlaw hT hstep

end SelectionDrift

end

#print axioms SelectionDrift.ratio_zero_ae
#print axioms SelectionDrift.saver_wins_ae
