import KnifeGeneral
import Mathlib.Probability.StrongLaw

/-! Stage 630 (draft): the knife-edge dichotomy for bounded moves.

For i.i.d. real moves bounded by `c` with `P(X ≠ 0) > 0`:
(i)  `escape`: if the mean is not zero, then almost surely `|S_n| → ∞` (strong law of large numbers:
     `S_n / n → m ≠ 0`, so eventually `|S_n| > n |m| / 2`).
(ii) `dichotomy`: the walk comes back within every `δ > 0` infinitely often, almost surely, IF AND ONLY IF the
     mean is zero. The "if" half is stage 629; the "only if" half is (i).

So mean zero is not just sufficient for the knife edge to recur: it is exactly the condition.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace KnifeDichotomy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- (i) A nonzero mean makes the walk escape. -/
theorem escape (hX : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hint : Integrable (X 0) μ) (hm : ∫ x, X 0 x ∂μ ≠ 0) :
    ∀ᵐ ω ∂μ, ∀ R : ℝ, ∀ᶠ n in atTop, R < |KnifeWindow.S id X n ω| := by
  have hs := strong_law_ae X hint (fun i j hij => hX.indepFun hij) hid
  filter_upwards [hs] with ω hω R
  set m := ∫ x, X 0 x ∂μ with hmdef
  have hm0 : 0 < |m| := abs_pos.2 hm
  have h1 : ∀ᶠ n : ℕ in atTop, dist ((n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω) m < |m| / 2 :=
    (Metric.tendsto_nhds.1 hω) (|m| / 2) (half_pos hm0)
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * R / |m| < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have h3 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  filter_upwards [h1, h2, h3] with n h1 h2 h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  set s := ∑ i ∈ range n, X i ω with hsdef
  rw [smul_eq_mul, Real.dist_eq] at h1
  have ha : |m| - |(n : ℝ)⁻¹ * s| ≤ |(n : ℝ)⁻¹ * s - m| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have hsn : |s| = n * |(n : ℝ)⁻¹ * s| := by
    rw [abs_mul, abs_inv, abs_of_pos hn, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have hR : 2 * R < n * |m| := (div_lt_iff₀ hm0).1 h2
  have hbig : |m| / 2 < |(n : ℝ)⁻¹ * s| := by linarith
  have hprod : (n : ℝ) * (|m| / 2) < n * |(n : ℝ)⁻¹ * s| := mul_lt_mul_of_pos_left hbig hn
  have hS : KnifeWindow.S id X n ω = s := by simp [KnifeWindow.S, hsdef]
  rw [hS, hsn]
  linarith

/-- (ii) Bounded moves: recurrence to every window holds almost surely iff the mean is zero. -/
theorem dichotomy (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {c : ℝ} (hc : ∀ i x, |X i x| ≤ c)
    (hne : 0 < μ {x | X 0 x ≠ 0}) :
    (∀ᵐ ω ∂μ, ∀ δ : ℝ, 0 < δ → ∀ m, ∃ n, m ≤ n ∧ |KnifeWindow.S id X n ω| < δ) ↔
      ∫ x, X 0 x ∂μ = 0 := by
  constructor
  · intro hrec
    by_contra hm
    have hint : Integrable (X 0) μ :=
      Integrable.of_bound (hXm 0).aestronglyMeasurable c (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hc 0 x)
    obtain ⟨ω, h1, h2⟩ := (hrec.and (escape hX hid hint hm)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h2 1)
    obtain ⟨n, hn, hs⟩ := h1 1 one_pos N
    exact lt_asymm hs (hN n hn)
  · intro h0
    exact KnifeGeneral.ae_all_windows hXm hX hid hc h0 hne

end KnifeDichotomy

end

#print axioms KnifeDichotomy.escape
#print axioms KnifeDichotomy.dichotomy
