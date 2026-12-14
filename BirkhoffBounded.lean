import PathwiseShares
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Dynamics.Ergodic.Ergodic

/-! Stage 624 (draft): Birkhoff's pointwise ergodic theorem for bounded functions, and its use for share dynamics.

Mathlib has Birkhoff sums and von Neumann's mean ergodic theorem, but not the pointwise theorem. We prove it for
bounded measurable functions under an ergodic, measure-preserving map of a probability space.

(i)   `maximal` (Garsia's maximal lemma): with `M n = max_{k ≤ n} S k` (`S k` the Birkhoff sum),
      `∫_{M n > 0} φ ≥ 0`. Pointwise: on `{M n > 0}`, `M n ≤ φ + M n ∘ T`; integrate and use invariance of `μ`.
(ii)  `bdd_above_ae`: if `a > ∫ φ`, the Birkhoff sums of `φ − a` are bounded above almost surely. The set where they
      are unbounded is invariant; ergodicity makes its measure `0` or `1`; measure `1` would give `∫ (φ − a) ≥ 0`
      by (i) and monotone convergence.
(iii) `birkhoff`: `S n / n → ∫ φ` almost surely (apply (ii) to `φ` and `−φ` along `a = ∫ φ ± 1/(m+1)`).
(iv)  `shares_ergodic`: stationary ergodic returns `g t = G (T^t ω)` with returns in `[gmin, Gmax]`, `gmin > 0`. If
      household `k` never contributes and `E log G k < E log G h`, then `x n k / x n h → 0` almost surely, whatever the
      contributions of the others (stage 623 with its law-of-large-numbers hypothesis discharged).

Integrable unbounded functions are not covered (bounded suffices for returns bounded away from `0` and `∞`).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter Finset

namespace BirkhoffBounded

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω}

/-- Birkhoff sums. -/
abbrev S (T : Ω → Ω) (φ : Ω → ℝ) (n : ℕ) (x : Ω) : ℝ := birkhoffSum T φ n x

/-- Running maximum of Birkhoff sums, including `S 0 = 0`. -/
def M (T : Ω → Ω) (φ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | n + 1, x => max (M T φ n x) (S T φ (n + 1) x)

variable {φ : Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem S_le_M : ∀ n k, k ≤ n → ∀ x, S T φ k x ≤ M T φ n x := by
  intro n
  induction n with
  | zero => intro k hk x; rw [Nat.le_zero.1 hk]; simp [M, S, birkhoffSum_zero_apply]
  | succ n ih =>
    intro k hk x
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact (ih k (by omega) x).trans (le_max_left _ _)
    · rw [show k = n + 1 by omega]; exact le_max_right _ _

omit [MeasurableSpace Ω] in
theorem M_eq_S : ∀ n x, ∃ k ≤ n, M T φ n x = S T φ k x := by
  intro n
  induction n with
  | zero => intro x; exact ⟨0, le_rfl, by simp [M, S, birkhoffSum_zero_apply]⟩
  | succ n ih =>
    intro x
    obtain ⟨k, hk, e⟩ := ih x
    rcases le_total (M T φ n x) (S T φ (n + 1) x) with h | h
    · exact ⟨n + 1, le_rfl, max_eq_right h⟩
    · exact ⟨k, by omega, (max_eq_left h).trans e⟩

omit [MeasurableSpace Ω] in
theorem M_nonneg (n : ℕ) (x : Ω) : 0 ≤ M T φ n x := by
  have := S_le_M (T := T) (φ := φ) n 0 (Nat.zero_le _) x
  simpa [S, birkhoffSum_zero_apply] using this

omit [MeasurableSpace Ω] in
/-- The pointwise step of Garsia's lemma. -/
theorem M_step (n : ℕ) (x : Ω) (hx : 0 < M T φ n x) : M T φ n x ≤ φ x + M T φ n (T x) := by
  obtain ⟨k, hk, e⟩ := M_eq_S (T := T) (φ := φ) n x
  rcases k with _ | j
  · simp [S, birkhoffSum_zero_apply] at e; linarith
  · rw [e]
    show birkhoffSum T φ (j + 1) x ≤ _
    rw [birkhoffSum_succ_apply']
    have := S_le_M (T := T) (φ := φ) n j (by omega) (T x)
    linarith

omit [MeasurableSpace Ω] in
theorem abs_S_le {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (n : ℕ) (x : Ω) : |S T φ n x| ≤ n * C := by
  show |∑ k ∈ range n, φ (T^[k] x)| ≤ n * C
  calc |∑ k ∈ range n, φ (T^[k] x)| ≤ ∑ k ∈ range n, |φ (T^[k] x)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range n, C := sum_le_sum fun k _ => hC _
    _ = n * C := by simp

omit [MeasurableSpace Ω] in
theorem C_nonneg {C : ℝ} (hC : ∀ x, |φ x| ≤ C) [Nonempty Ω] : 0 ≤ C :=
  (abs_nonneg _).trans (hC (Classical.arbitrary Ω))

omit [MeasurableSpace Ω] in
theorem M_le {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (n : ℕ) (x : Ω) : |M T φ n x| ≤ n * C := by
  obtain ⟨k, hk, e⟩ := M_eq_S (T := T) (φ := φ) n x
  rw [e]
  have h1 := abs_S_le (T := T) hC k x
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have : (k : ℝ) * C ≤ n * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hC0
  linarith

theorem S_measurable (hT : Measurable T) (hφ : Measurable φ) (n : ℕ) : Measurable (S T φ n) := by
  show Measurable fun x => ∑ k ∈ range n, φ (T^[k] x)
  exact Finset.measurable_sum _ fun k _ => hφ.comp (hT.iterate k)

theorem M_measurable (hT : Measurable T) (hφ : Measurable φ) : ∀ n, Measurable (M T φ n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.max (S_measurable hT hφ (n + 1))

theorem intb {f : Ω → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

omit [IsFiniteMeasure μ] in
theorem integral_comp_T (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f) :
    ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable, hT.map_eq]

/-- (i) Garsia's maximal lemma. -/
theorem maximal (hT : MeasurePreserving T μ μ) (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (n : ℕ) :
    0 ≤ ∫ x in {x | 0 < M T φ n x}, φ x ∂μ := by
  set E := {x | 0 < M T φ n x}
  have hMm := M_measurable hT.measurable hφ n
  have hE : MeasurableSet E := measurableSet_lt measurable_const hMm
  have hMi : Integrable (M T φ n) μ := intb hMm (M_le hC n)
  have hMTm : Measurable fun x => M T φ n (T x) := hMm.comp hT.measurable
  have hMTi : Integrable (fun x => M T φ n (T x)) μ := intb hMTm fun x => M_le hC n (T x)
  have hφi : Integrable φ μ := intb hφ hC
  have h1 : ∫ x in E, (M T φ n x - M T φ n (T x)) ∂μ ≤ ∫ x in E, φ x ∂μ :=
    setIntegral_mono_on (hMi.sub hMTi).integrableOn hφi.integrableOn hE fun x hx => by
      have := M_step (T := T) (φ := φ) n x hx
      linarith
  have h2 : ∫ x in E, (M T φ n x - M T φ n (T x)) ∂μ
      = ∫ x in E, M T φ n x ∂μ - ∫ x in E, M T φ n (T x) ∂μ :=
    integral_sub hMi.integrableOn hMTi.integrableOn
  have h3 : ∫ x in E, M T φ n x ∂μ = ∫ x, M T φ n x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have h0 := M_nonneg (T := T) (φ := φ) n x
      simp only [E, Set.mem_ofPred_eq, not_lt] at hx
      linarith
  have h4 : ∫ x in E, M T φ n (T x) ∂μ ≤ ∫ x, M T φ n (T x) ∂μ :=
    setIntegral_le_integral hMTi (Eventually.of_forall fun x => M_nonneg n (T x))
  have h5 := integral_comp_T hT hMm
  linarith

/-- Sums unbounded above. -/
def Unb (T : Ω → Ω) (φ : Ω → ℝ) : Set Ω := {x | ∀ R : ℕ, ∃ n, (R : ℝ) < S T φ n x}

theorem Unb_measurable (hT : Measurable T) (hφ : Measurable φ) : MeasurableSet (Unb T φ) := by
  have : Unb T φ = ⋂ R : ℕ, ⋃ n : ℕ, {x | (R : ℝ) < S T φ n x} := by ext x; simp [Unb]
  rw [this]
  exact MeasurableSet.iInter fun R => MeasurableSet.iUnion fun n =>
    measurableSet_lt measurable_const (S_measurable hT hφ n)

omit [MeasurableSpace Ω] in
theorem Unb_invariant {C : ℝ} (hC : ∀ x, |φ x| ≤ C) : T ⁻¹' Unb T φ = Unb T φ := by
  ext x
  simp only [Set.mem_preimage, Unb, Set.mem_ofPred_eq]
  have hb := abs_le.1 (hC x)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  constructor
  · intro h R
    obtain ⟨n, hn⟩ := h ⌈(R : ℝ) + C⌉₊
    refine ⟨n + 1, ?_⟩
    show (R : ℝ) < birkhoffSum T φ (n + 1) x
    rw [birkhoffSum_succ_apply']
    have := Nat.le_ceil ((R : ℝ) + C)
    linarith [hb.1]
  · intro h R
    obtain ⟨n, hn⟩ := h ⌈(R : ℝ) + 2 * C + 1⌉₊
    have hc := Nat.le_ceil ((R : ℝ) + 2 * C + 1)
    rcases n with _ | m
    · simp [S, birkhoffSum_zero_apply] at hn
      have : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      linarith
    · refine ⟨m, ?_⟩
      have e : S T φ (m + 1) x = φ x + S T φ m (T x) := birkhoffSum_succ_apply' T φ m x
      rw [e] at hn
      linarith [hb.2]

/-- (ii) If `a > ∫ φ`, the Birkhoff sums of `φ − a` are bounded above almost surely. -/
theorem bdd_above_ae [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (herg : Ergodic T μ) (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) {a : ℝ} (ha : ∫ x, φ x ∂μ < a) :
    ∀ᵐ x ∂μ, ∃ R : ℝ, ∀ n, S T (fun y => φ y - a) n x ≤ R := by
  set ψ : Ω → ℝ := fun y => φ y - a
  have hψ : Measurable ψ := hφ.sub measurable_const
  have hCψ : ∀ x, |ψ x| ≤ C + |a| := fun x => (abs_sub _ _).trans (add_le_add (hC x) le_rfl)
  have hU := Unb_measurable hT.measurable hψ
  have hinv := Unb_invariant (T := T) hCψ
  have hint : ∫ x, ψ x ∂μ < 0 := by
    have hφi : Integrable φ μ := intb hφ hC
    rw [integral_sub hφi (integrable_const a)]
    simp
    linarith
  rcases herg.toPreErgodic.measure_self_or_compl_eq_zero hU.nullMeasurableSet
      (Filter.EventuallyEq.of_eq hinv) with h0 | h1
  · -- unbounded on a null set: bounded almost surely
    refine (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx => ?_
    simp only [Unb, Set.mem_ofPred_eq, not_forall, not_exists, not_lt] at hx
    obtain ⟨R, hR⟩ := hx
    exact ⟨R, hR⟩
  · -- unbounded almost surely contradicts `∫ ψ < 0`
    exfalso
    set E : ℕ → Set Ω := fun n => {x | 0 < M T ψ n x}
    have hEm : ∀ n, MeasurableSet (E n) := fun n =>
      measurableSet_lt measurable_const (M_measurable hT.measurable hψ n)
    have hmono : Monotone E := monotone_nat_of_le_succ fun n x hx => by
      show 0 < max (M T ψ n x) (S T ψ (n + 1) x)
      exact hx.trans_le (le_max_left _ _)
    have hψi : Integrable ψ μ := intb hψ hCψ
    have hlim := tendsto_setIntegral_of_monotone hEm hmono hψi.integrableOn
    have hge : 0 ≤ ∫ x in ⋃ n, E n, ψ x ∂μ :=
      ge_of_tendsto hlim (Eventually.of_forall fun n => maximal hT hψ hCψ n)
    have hsub : Unb T ψ ⊆ ⋃ n, E n := fun x hx => by
      obtain ⟨n, hn⟩ := hx 0
      exact Set.mem_iUnion.2 ⟨n, (by simpa using hn : (0 : ℝ) < S T ψ n x).trans_le (S_le_M n n le_rfl x)⟩
    have hae : (⋃ n, E n) =ᵐ[μ] (Set.univ : Set Ω) := by
      refine ae_eq_univ.2 (measure_mono_null (fun x hx => ?_) h1)
      exact fun hU' => hx (hsub hU')
    rw [setIntegral_congr_set hae, Measure.restrict_univ] at hge
    linarith

/-- (iii) Birkhoff's pointwise ergodic theorem, bounded measurable functions. -/
theorem birkhoff [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (herg : Ergodic T μ) (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => S T φ n x / n) atTop (𝓝 (∫ y, φ y ∂μ)) := by
  set c := ∫ y, φ y ∂μ
  have hup : ∀ m : ℕ, ∀ᵐ x ∂μ, ∃ R : ℝ, ∀ n, S T (fun y => φ y - (c + 1 / (m + 1))) n x ≤ R := fun m =>
    bdd_above_ae hT herg hφ hC (by have : (0 : ℝ) < 1 / (m + 1) := (by positivity); linarith)
  have hnφ : Measurable fun y => -φ y := hφ.neg
  have hnC : ∀ x, |-φ x| ≤ C := fun x => by rw [abs_neg]; exact hC x
  have hnint : ∫ y, -φ y ∂μ = -c := integral_neg _
  have hlo : ∀ m : ℕ, ∀ᵐ x ∂μ, ∃ R : ℝ, ∀ n, S T (fun y => -φ y - (-c + 1 / (m + 1))) n x ≤ R := fun m =>
    bdd_above_ae hT herg hnφ hnC (by rw [hnint]; have : (0 : ℝ) < 1 / (m + 1) := (by positivity); linarith)
  filter_upwards [ae_all_iff.2 hup, ae_all_iff.2 hlo] with x hu hl
  -- Birkhoff sums of `φ − b` are `S φ − n b`
  have hsub : ∀ (ψ : Ω → ℝ) (b : ℝ) (n : ℕ), S T (fun y => ψ y - b) n x = S T ψ n x - n * b := by
    intro ψ b n
    show ∑ k ∈ range n, (ψ (T^[k] x) - b) = ∑ k ∈ range n, ψ (T^[k] x) - n * b
    rw [sum_sub_distrib]; simp
  have hneg : ∀ n, S T (fun y => -φ y) n x = -S T φ n x := fun n => by
    show ∑ k ∈ range n, -φ (T^[k] x) = -∑ k ∈ range n, φ (T^[k] x)
    rw [sum_neg_distrib]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨R₁, hR₁⟩ := hu m
  obtain ⟨R₂, hR₂⟩ := hl m
  obtain ⟨N, hN⟩ := exists_nat_gt ((|R₁| + |R₂| + 1) / (ε / 2))
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 := hR₁ n
  have h2 := hR₂ n
  rw [hsub] at h1 h2
  rw [hneg] at h2
  have hNn : ((|R₁| + |R₂| + 1) / (ε / 2)) < n := hN.trans_le (by exact_mod_cast (show N ≤ n by omega))
  have hR : |R₁| + |R₂| + 1 < ε / 2 * n := by
    rwa [div_lt_iff₀ (half_pos hε), mul_comm] at hNn
  have hm' : (1 : ℝ) / (m + 1) < ε / 2 := by exact_mod_cast hm
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hnpos]
    nlinarith [le_abs_self R₂, abs_nonneg R₁]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hnpos]
    nlinarith [le_abs_self R₁, abs_nonneg R₂]

/-! (iv) Shares under stationary ergodic returns. -/

section Shares
open PathwiseShares

variable {H : Type*} [Fintype H] [Nonempty H]

/-- (iv) A non-contributor with lower expected log return is driven out almost surely. -/
theorem shares_ergodic [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (herg : Ergodic T μ) {G : Ω → H → ℝ}
    (hG : ∀ h, Measurable fun ω => G ω h) {gmin Gmax : ℝ} (hgmin : 0 < gmin)
    (hGb : ∀ ω h, gmin ≤ G ω h ∧ G ω h ≤ Gmax) {E : Ω → ℕ → H → ℝ} (hE : ∀ ω t h, 0 ≤ E ω t h)
    {x0 : H → ℝ} (hx0 : ∀ h, 0 < x0 h) {h k : H} (hek : ∀ ω t, E ω t k = 0)
    (hgap : ∫ ω, Real.log (G ω k) ∂μ < ∫ ω, Real.log (G ω h) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => xs x0 (fun t => G (T^[t] ω)) (E ω) n k / xs x0 (fun t => G (T^[t] ω)) (E ω) n h)
      atTop (𝓝 0) := by
  set F : Ω → ℝ := fun ω => Real.log (G ω k) - Real.log (G ω h)
  have hpos : ∀ ω j, 0 < G ω j := fun ω j => hgmin.trans_le (hGb ω j).1
  have hF : Measurable F := ((hG k).log).sub ((hG h).log)
  set Cl : ℝ := |Real.log gmin| + |Real.log Gmax|
  have hlog : ∀ ω j, |Real.log (G ω j)| ≤ Cl := fun ω j => by
    have h1 := Real.log_le_log hgmin (hGb ω j).1
    have h2 := Real.log_le_log (hpos ω j) (hGb ω j).2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log gmin), le_abs_self (Real.log Gmax),
      abs_nonneg (Real.log gmin), abs_nonneg (Real.log Gmax)]
  have hCF : ∀ ω, |F ω| ≤ 2 * Cl := fun ω =>
    (abs_sub _ _).trans (by linarith [hlog ω k, hlog ω h])
  have hlogi : ∀ j, Integrable (fun ω => Real.log (G ω j)) μ := fun j => intb (hG j).log fun ω => hlog ω j
  have hFint : ∫ ω, F ω ∂μ < 0 := by
    show ∫ ω, (Real.log (G ω k) - Real.log (G ω h)) ∂μ < 0
    rw [integral_sub (hlogi k) (hlogi h)]
    linarith
  have hB := birkhoff hT herg hF hCF
  refine ratio_zero_ae (μ := μ) (G := fun ω t => G (T^[t] ω)) hx0 (fun ω t j => hpos _ j) hE hek hFint ?_
  filter_upwards [hB] with ω hω
  refine hω.congr fun n => ?_
  rfl

end Shares

end BirkhoffBounded

end

#print axioms BirkhoffBounded.maximal
#print axioms BirkhoffBounded.birkhoff
#print axioms BirkhoffBounded.shares_ergodic
