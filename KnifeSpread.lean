import KnifeEdge

/-! Stage 563 (draft): at the knife edge the wealth ratio spreads out.

Stage 557 shows that with zero drift the expected log wealth ratio stays at its start. Here, with independent
periods:

(i) `variance_grows`: the variance of the log wealth ratio after `n` periods is `n` times the one-period variance.
(ii) So whenever the one-period log ratio is not constant, the spread grows without bound: the ratio does not settle at
     any fixed value, and neither household's share converges to a point in a mean-square sense.

Status: PROVED. Still OPEN: whether, path by path, the ratio returns infinitely often (recurrence of a mean-zero random
walk), which would mean both households keep coming back. Mathlib does not yet provide this. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Finset

namespace KnifeSpread

variable {Sx : Type*} [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem memLp_comp (f : Sx → ℝ) {ω : Ω → Sx} (hm : Measurable ω) : MemLp (fun x => f (ω x)) 2 μ := by
  refine MemLp.of_bound ((measurable_of_countable f).comp hm).aestronglyMeasurable (∑ s, |f s|)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun s => |f s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)

/-- (i) Variance grows linearly. -/
theorem variance_grows (f : Sx → ℝ) {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ) (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ)
    (n : ℕ) :
    variance (fun x => ∑ i ∈ range n, f (ω i x)) μ = n * variance (fun x => f (ω 0 x)) μ := by
  have hf : Measurable f := measurable_of_countable f
  have e : (fun x => ∑ i ∈ range n, f (ω i x)) = ∑ i ∈ range n, fun x => f (ω i x) := by
    funext x; simp
  rw [e, IndepFun.variance_sum (fun i _ => memLp_comp f (hm i))
    (fun i _ j _ hij => (hind hij).comp hf hf)]
  have : ∀ i ∈ range n, variance (fun x => f (ω i x)) μ = variance (fun x => f (ω 0 x)) μ :=
    fun i _ => ((hid i).comp hf).variance_eq
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_range, nsmul_eq_mul]

/-- (ii) A non-constant period makes the spread unbounded. -/
theorem spread_unbounded (f : Sx → ℝ) {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : Pairwise fun i j => IndepFun (ω i) (ω j) μ) (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ)
    (hpos : 0 < variance (fun x => f (ω 0 x)) μ) (B : ℝ) :
    ∃ n, B < variance (fun x => ∑ i ∈ range n, f (ω i x)) μ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / variance (fun x => f (ω 0 x)) μ)
  refine ⟨n, ?_⟩
  rw [variance_grows f hm hind hid n]
  rwa [div_lt_iff₀ hpos] at hn

end KnifeSpread

end

#print axioms KnifeSpread.memLp_comp
#print axioms KnifeSpread.variance_grows
#print axioms KnifeSpread.spread_unbounded
