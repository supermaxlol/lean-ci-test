import KnifeCount
import KnifeDichotomy
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Stage 633 (draft): the Chung–Fuchs theorem on the line, for every integrable i.i.d. move law.

If the moves are i.i.d., integrable and have mean zero, then almost surely, for every `δ > 0`, `|S_n| < δ`
infinitely often. No boundedness, no finite support, no lattice/non-lattice split, no nondegeneracy needed.
With 630's `escape`: an integrable walk is recurrent in this sense IF AND ONLY IF its mean is zero.

Proof.
(i)   `sum_infinite`: `∑ₙ P(|S_n| < ε) = ∞` for every `ε > 0`. Otherwise call the sum `A < ∞`. The weak law
      (Mathlib's strong law + a.s. ⇒ in measure) gives `P(|S_n| < n ε / M) ≥ 1/2` for `n ≥ n₀`. For `n < kM` this
      event lies in `{|S_n| < kε}`, so the counting lemma (632) gives `(kM − n₀)/2 ≤ 2kA`. With `k = n₀ + 1` and
      `M = ⌈4A⌉ + 2` this is false.
(ii)  `chung_fuchs`: 631's visit-sum criterion at `ε = 1/(2(j+1))` for every `j`.
(iii) `dichotomy`: (ii) and 630's `escape`.

Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace KnifeChungFuchs

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

local notation "S" => KnifeWindow.S id X

/-- (i) Mean zero forces an infinite expected number of visits to every window. -/
theorem sum_infinite (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hint : Integrable (X 0) μ) (h0 : ∫ x, X 0 x ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) : ∑' n, μ {ω | |S n ω| < ε} = ∞ := by
  by_contra hA
  set A := ∑' n, μ {ω | |S n ω| < ε} with hAdef
  set a := A.toReal with hadef
  set M : ℕ := ⌈4 * a⌉₊ + 2 with hM
  have hMpos : (0 : ℝ) < M := by rw [hM]; positivity
  set δ := ε / M with hδ
  have hδ0 : 0 < δ := div_pos hε hMpos
  -- the weak law of large numbers
  have hs := strong_law_ae X hint (fun i j hij => hX.indepFun hij) hid
  let f : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ • ∑ i ∈ range n, X i ω
  have hfm : ∀ n, AEStronglyMeasurable (f n) μ := fun n => by
    refine Measurable.aestronglyMeasurable ?_
    have hs : Measurable fun ω => ∑ i ∈ range n, X i ω := Finset.measurable_sum _ fun i _ => hXm i
    show Measurable fun ω => (n : ℝ)⁻¹ * ∑ i ∈ range n, X i ω
    exact hs.const_mul _
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 ((fun _ : Ω => (0 : ℝ)) ω)) := by
    filter_upwards [hs] with ω hω
    have e : μ[X 0] = 0 := h0
    rw [e] at hω
    exact hω
  have hmeas := tendstoInMeasure_iff_dist.1 (tendstoInMeasure_of_tendsto_ae hfm hlim) δ hδ0
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 ((tendsto_order.1 hmeas).2 2⁻¹ (by norm_num))
  set n0 := max n1 1 with hn0
  set k := n0 + 1 with hk
  have hgood : ∀ n ∈ Ico n0 (k * M), (2⁻¹ : ℝ≥0∞) ≤ μ {ω | |S n ω| < k * ε} := by
    intro n hn
    rw [mem_Ico] at hn
    have hn1le : n1 ≤ n := le_trans (le_max_left _ _) hn.1
    have hnpos : (0 : ℝ) < n := by
      have : 1 ≤ n := le_trans (le_max_right _ _) hn.1
      exact_mod_cast this
    have hbad : μ {ω | δ ≤ dist (f n ω) 0} < 2⁻¹ := hn1 n hn1le
    have hsub : {ω | dist (f n ω) 0 < δ} ⊆ {ω | |S n ω| < k * ε} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, f, Real.dist_eq, sub_zero, smul_eq_mul] at hω ⊢
      have hsn : |S n ω| = n * |(n : ℝ)⁻¹ * ∑ i ∈ range n, X i ω| := by
        rw [abs_mul, abs_inv, abs_of_pos hnpos, ← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul]
        simp [KnifeWindow.S]
      have hnk : (n : ℝ) ≤ k * M := by exact_mod_cast hn.2.le
      have hle : (n : ℝ) * δ ≤ k * ε :=
        calc (n : ℝ) * δ ≤ (k * M) * δ := mul_le_mul_of_nonneg_right hnk hδ0.le
          _ = k * ε := by rw [hδ]; field_simp
      rw [hsn]
      calc (n : ℝ) * |(n : ℝ)⁻¹ * ∑ i ∈ range n, X i ω| < n * δ := mul_lt_mul_of_pos_left hω hnpos
        _ ≤ k * ε := hle
    by_contra hlt
    push Not at hlt
    have hcov : (Set.univ : Set Ω) ⊆ {ω | dist (f n ω) 0 < δ} ∪ {ω | δ ≤ dist (f n ω) 0} :=
      fun ω _ => by
        rcases lt_or_ge (dist (f n ω) 0) δ with h | h
        · exact Or.inl h
        · exact Or.inr h
    have h1 : (1 : ℝ≥0∞) ≤ μ {ω | dist (f n ω) 0 < δ} + μ {ω | δ ≤ dist (f n ω) 0} := by
      rw [← measure_univ (μ := μ)]
      exact (measure_mono hcov).trans (measure_union_le _ _)
    have h2 : μ {ω | dist (f n ω) 0 < δ} + μ {ω | δ ≤ dist (f n ω) 0} < 2⁻¹ + 2⁻¹ :=
      ENNReal.add_lt_add ((measure_mono hsub).trans_lt hlt) hbad
    rw [ENNReal.inv_two_add_inv_two] at h2
    exact lt_irrefl _ (h1.trans_lt h2)
  have hlow : ((k * M - n0 : ℕ) : ℝ≥0∞) * 2⁻¹ ≤ 2 * k * A :=
    calc ((k * M - n0 : ℕ) : ℝ≥0∞) * 2⁻¹ = ∑ _n ∈ Ico n0 (k * M), (2⁻¹ : ℝ≥0∞) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Ico n0 (k * M), μ {ω | |S n ω| < k * ε} := sum_le_sum hgood
      _ ≤ ∑' n, μ {ω | |S n ω| < k * ε} := ENNReal.sum_le_tsum _
      _ ≤ 2 * k * A := KnifeCount.count hXm hX hid hε k
  -- back to the reals
  have hfin : (2 : ℝ≥0∞) * k * A ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top k)) hA
  have hR := ENNReal.toReal_mono hfin hlow
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hR
  have hle : n0 ≤ k * M := by rw [hk, hM]; nlinarith
  rw [Nat.cast_sub hle] at hR
  push_cast at hR
  have hc : 4 * a ≤ (⌈4 * a⌉₊ : ℝ) := Nat.le_ceil _
  have hkr : (k : ℝ) = n0 + 1 := by rw [hk]; push_cast; ring
  have hMr : (M : ℝ) = ⌈4 * a⌉₊ + 2 := by rw [hM]; push_cast; ring
  have hn0 : (0 : ℝ) ≤ n0 := Nat.cast_nonneg _
  rw [hkr, hMr] at hR
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n0 + 1) (by linarith : (0 : ℝ) ≤ ⌈4 * a⌉₊ - 4 * a)]

/-- (ii) Chung–Fuchs: an integrable mean-zero walk returns within every `δ > 0` infinitely often, a.s. -/
theorem chung_fuchs (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hint : Integrable (X 0) μ) (h0 : ∫ x, X 0 x ∂μ = 0) :
    ∀ᵐ ω ∂μ, ∀ δ : ℝ, 0 < δ → ∀ m, ∃ n, m ≤ n ∧ |S n ω| < δ := by
  have hk : ∀ j : ℕ, ∀ᵐ ω ∂μ, ∀ m, ∃ n, m ≤ n ∧ |S n ω| < 2 * (1 / (2 * ((j : ℝ) + 1))) := fun j =>
    KnifeSum.io_of_sum hXm hX hid (sum_infinite hXm hX hid hint h0 (by positivity))
  filter_upwards [ae_all_iff.2 hk] with ω hω δ hδ m
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n, hn, hs⟩ := hω j m
  refine ⟨n, hn, lt_of_lt_of_le hs ?_⟩
  have e : 2 * (1 / (2 * ((j : ℝ) + 1))) = 1 / ((j : ℝ) + 1) := by field_simp
  rw [e]
  exact hj.le

/-- (iii) The dichotomy for integrable moves: recurrent to every window a.s. iff mean zero. -/
theorem dichotomy (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hint : Integrable (X 0) μ) :
    (∀ᵐ ω ∂μ, ∀ δ : ℝ, 0 < δ → ∀ m, ∃ n, m ≤ n ∧ |S n ω| < δ) ↔ ∫ x, X 0 x ∂μ = 0 := by
  constructor
  · intro hrec
    by_contra hm
    obtain ⟨ω, h1, h2⟩ := (hrec.and (KnifeDichotomy.escape hX hid hint hm)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h2 1)
    obtain ⟨n, hn, hs⟩ := h1 1 one_pos N
    exact lt_asymm hs (hN n hn)
  · exact chung_fuchs hXm hX hid hint

end KnifeChungFuchs

end

#print axioms KnifeChungFuchs.sum_infinite
#print axioms KnifeChungFuchs.chung_fuchs
#print axioms KnifeChungFuchs.dichotomy
