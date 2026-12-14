import SelectionDrift

/-! Stage 557 (draft): the knife-edge case of market selection.

Stage 546 decides survival by the sign of `log (b h / b k) + KL(q‖π k) − KL(q‖π h)`. Here that sum is zero.

(i) `mean_log_ratio`: the expected log wealth ratio stays at its starting value in every period: no drift either way.
(ii) `equal_types`: equal beliefs and equal saving keep the wealth ratio fixed on every path.

Status: PROVED. What (i) does NOT show: whether the ratio wanders without limit, settles, or returns (recurrence of a
mean-zero random walk). That needs results on random walks (recurrence or the central limit theorem) and remains
OPEN (stage 563 `KnifeSpread` shows the spread grows); the expected value alone cannot rule out either household vanishing on some paths. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Finset

namespace KnifeEdge
open MarketSelection SelectionAS

variable {Hh Sx : Type*} [Fintype Hh] [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype Hh] in
/-- (i) Zero total drift keeps the expected log ratio at its start. -/
theorem mean_log_ratio {q : Sx → ℝ} (hq1 : ∑ s, q s = 1) {π : Hh → Sx → ℝ}
    (hπ : ∀ h s, 0 < π h s) {h k : Hh} {β : ℝ} (hβ : 0 < β)
    (hzero : Real.log β + ∑ s, q s * d π h k s = 0) {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (hlaw : ∀ s, μ.real (ω 0 ⁻¹' {s}) = q s)
    {T : Ω → ℕ → Hh → ℝ} (hT : ∀ x t h, 0 < T x t h) (L0 : ℝ)
    (h0 : ∀ x, Real.log (T x 0 h / T x 0 k) = L0)
    (hstep : ∀ x t, T x (t + 1) h / T x (t + 1) k
      = T x t h / T x t k * (β * (π h (ω t x) / π k (ω t x)))) (n : ℕ) :
    ∫ x, Real.log (T x n h / T x n k) ∂μ = L0 := by
  let f : Sx → ℝ := fun s => Real.log β + d π h k s
  have hf : Measurable f := measurable_of_countable f
  have hint : ∀ i, Integrable (fun x => f (ω i x)) μ := fun i =>
    (integrable_map_measure hf.aestronglyMeasurable (hm i).aemeasurable).1 Integrable.of_finite
  have hmean : ∀ i, ∫ x, f (ω i x) ∂μ = 0 := fun i => by
    have hc : ∫ x, f (ω i x) ∂μ = ∫ x, f (ω 0 x) ∂μ := ((hid i).comp hf).integral_eq
    rw [hc, mean_eq (hm 0) hlaw f]
    simp only [f, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul]
    exact hzero
  have e : ∀ x, Real.log (T x n h / T x n k) = L0 + ∑ i ∈ range n, f (ω i x) := fun x => by
    rw [SelectionDrift.log_ratio_sum hπ (hT x) hβ (hstep x) n, h0]
  simp_rw [e]
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun i _ => hint i),
    integral_finsetSum _ fun i _ => hint i]
  simp [hmean]

omit [Fintype Hh] [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx] in
/-- (ii) Equal types keep the ratio fixed. -/
theorem equal_types {π : Hh → Sx → ℝ} (hπ : ∀ h s, 0 < π h s) {h k : Hh} (hsame : π h = π k)
    {T : ℕ → Hh → ℝ} {ω : ℕ → Sx}
    (hstep : ∀ t, T (t + 1) h / T (t + 1) k = T t h / T t k * (1 * (π h (ω t) / π k (ω t))))
    (n : ℕ) : T n h / T n k = T 0 h / T 0 k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hstep, ih, hsame, div_self (hπ k _).ne', mul_one, mul_one]

end KnifeEdge

end

#print axioms KnifeEdge.mean_log_ratio
#print axioms KnifeEdge.equal_types
