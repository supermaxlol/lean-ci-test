import KnifeBirkhoff

/-! Stage 635 (draft): the ergodic law of large numbers for dependent (stationary ergodic) returns.

(i)   `ergodic_average`: if `f` is ergodic for a probability `μ` and `φ` is integrable, the time averages of `φ`
      converge a.s. to the constant `∫ φ dμ`. (634 gives the limit `μ[φ | invariants f]`; it is `f`-invariant,
      so ergodicity makes it a.e. constant, and integrating identifies the constant.)
(ii)  `path_lln`: on path space `ℕ → ℝ` with the left shift, any shift-ergodic law with integrable first
      coordinate satisfies `(1/n) ∑_{i<n} x i → ∫ x 0` a.s. No independence: returns may be dependent.
(iii) `path_escape`: for such a law with nonzero mean, `|∑_{i<n} x i| → ∞` a.s. (the dependent analogue of 630).

Status: PROVED ON PAPER (given 634), Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter Topology Finset

namespace KnifeErgodic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → α}

/-- (i) Ergodic maps: time averages converge to the space average. -/
theorem ergodic_average (hf : Ergodic f μ) {φ : α → ℝ} (hφ : Integrable φ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ f φ n x) atTop (𝓝 (∫ y, φ y ∂μ)) := by
  set g := μ[φ | MeasurableSpace.invariants f] with hg
  have hgi : Measurable[MeasurableSpace.invariants f] g := stronglyMeasurable_condExp.measurable
  have hgm : Measurable g := hgi.mono (MeasurableSpace.invariants_le f) le_rfl
  have hcomp : g ∘ f = g := KnifeBirkhoff.invariant_of_measurable_invariants hgi
  obtain ⟨c, hc⟩ := hf.toPreErgodic.ae_eq_const_of_ae_eq_comp hgm hcomp
  have hcint : ∫ y, φ y ∂μ = c := by
    rw [← integral_condExp (MeasurableSpace.invariants_le f), ← hg, integral_congr_ae hc]
    simp
  have hB := KnifeBirkhoff.birkhoffErgodicTheorem' μ hf.toMeasurePreserving hφ
  filter_upwards [hB, hc] with x hx hcx
  have e : KnifeBirkhoff.invCondexp μ f φ x = ∫ y, φ y ∂μ := by
    rw [hcint]
    exact hcx
  rwa [e] at hx

/-- The left shift on paths. -/
def shift (x : ℕ → ℝ) : ℕ → ℝ := fun i => x (i + 1)

lemma shift_iter (k : ℕ) (x : ℕ → ℝ) : shift^[k] x 0 = x k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    simp [shift]

lemma birkhoffSum_coord (n : ℕ) (x : ℕ → ℝ) :
    birkhoffSum shift (fun y : ℕ → ℝ => y 0) n x = ∑ i ∈ range n, x i := by
  simp only [birkhoffSum, shift_iter]

/-- (ii) The law of large numbers for stationary ergodic (possibly dependent) returns. -/
theorem path_lln {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν] (hν : Ergodic shift ν)
    (hint : Integrable (fun y : ℕ → ℝ => y 0) ν) :
    ∀ᵐ x ∂ν, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ range n, x i) atTop (𝓝 (∫ y, y 0 ∂ν)) := by
  filter_upwards [ergodic_average hν hint] with x hx
  refine hx.congr fun n => ?_
  rw [birkhoffAverage, birkhoffSum_coord, smul_eq_mul]

/-- (iii) Nonzero mean: the dependent walk escapes. -/
theorem path_escape {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν] (hν : Ergodic shift ν)
    (hint : Integrable (fun y : ℕ → ℝ => y 0) ν) (hm : ∫ y, y 0 ∂ν ≠ 0) :
    ∀ᵐ x ∂ν, ∀ R : ℝ, ∀ᶠ n in atTop, R < |∑ i ∈ range n, x i| := by
  filter_upwards [path_lln hν hint] with x hx R
  set m := ∫ y, y 0 ∂ν with hmdef
  have hm0 : 0 < |m| := abs_pos.2 hm
  have h1 : ∀ᶠ n : ℕ in atTop, dist ((n : ℝ)⁻¹ * ∑ i ∈ range n, x i) m < |m| / 2 :=
    (Metric.tendsto_nhds.1 hx) (|m| / 2) (half_pos hm0)
  have h2 : ∀ᶠ n : ℕ in atTop, 2 * R / |m| < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have h3 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  filter_upwards [h1, h2, h3] with n h1 h2 h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  set s := ∑ i ∈ range n, x i with hsdef
  rw [Real.dist_eq] at h1
  have ha : |m| - |(n : ℝ)⁻¹ * s| ≤ |(n : ℝ)⁻¹ * s - m| := by
    rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
  have hsn : |s| = n * |(n : ℝ)⁻¹ * s| := by
    rw [abs_mul, abs_inv, abs_of_pos hn, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have hR : 2 * R < n * |m| := (div_lt_iff₀ hm0).1 h2
  have hbig : |m| / 2 < |(n : ℝ)⁻¹ * s| := by linarith
  have hprod : (n : ℝ) * (|m| / 2) < n * |(n : ℝ)⁻¹ * s| := mul_lt_mul_of_pos_left hbig hn
  rw [hsn]
  linarith

end KnifeErgodic

end

#print axioms KnifeErgodic.ergodic_average
#print axioms KnifeErgodic.path_lln
#print axioms KnifeErgodic.path_escape
