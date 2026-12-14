import KnifeSpread

/-! Stage 592: at the knife edge the log wealth ratio leaves every bounded band, path by path.

Stage 557 showed that at the knife edge of market selection the expected log wealth ratio stays at
its start, and stage 563 that its variance grows linearly. Neither says what happens on a single
path. Here, with mutually independent and identically distributed periods on a finite state space:

(i) `block_prob`: a block of `K` consecutive periods all in state `s` has probability `p^K`, where
    `p = P(state s)`.
(ii) `no_block_prob`: no such block among the first `N` disjoint blocks has probability
     `(1 − p^K)^N`. The blocks before date `N K` and block `N` depend on disjoint sets of periods
     (`indep_iSup_of_disjoint`).
(iii) `band_sub`: a path whose partial sums stay in `[−B, B]` has no block on which the sum moves by
      `K f(s)`, which exceeds `2B` for large `K`.
(iv) `band_null`, `ae_unbounded`: so, if some state `s` with `f(s) ≠ 0` has positive probability,
     almost every path leaves every bounded band: `sup_n |∑_{i<n} f(ω_i)| = ∞` almost surely.

Applied to the one-period log wealth ratio, the knife-edge ratio does not settle, path by path:
almost surely it is not confined to any bounded range of log ratios. Not claimed: recurrence (that the
ratio returns to its start infinitely often), and whether it is the upper or the lower side that is
visited; those need the Chung–Fuchs theorem or the central limit theorem, which this file does not use.
No mean-zero assumption is needed for (iv). -/

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace KnifeWander

variable {Sx : Type*} [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Partial sums of the one-period log ratio. -/
def psum (f : Sx → ℝ) (ω : ℕ → Ω → Sx) (n : ℕ) (x : Ω) : ℝ := ∑ i ∈ range n, f (ω i x)

/-- Block `j` of length `K` is all in state `s`. -/
def blockE (ω : ℕ → Ω → Sx) (s : Sx) (K j : ℕ) : Set Ω :=
  ⋂ r ∈ range K, ω (j * K + r) ⁻¹' {s}

/-- None of the first `N` blocks is all in state `s`. -/
def noBlock (ω : ℕ → Ω → Sx) (s : Sx) (K N : ℕ) : Set Ω :=
  ⋂ j ∈ range N, (blockE ω s K j)ᶜ

omit [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx] mΩ in
theorem block_meas_of (M : MeasurableSpace Ω) (ω : ℕ → Ω → Sx) (s : Sx) (K j : ℕ)
    (h : ∀ r < K, MeasurableSet[M] (ω (j * K + r) ⁻¹' {s})) :
    MeasurableSet[M] (blockE ω s K j) :=
  Finset.measurableSet_biInter _ fun r hr => h r (Finset.mem_range.1 hr)

omit mΩ [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx] in
theorem noBlock_meas_of (M : MeasurableSpace Ω) (ω : ℕ → Ω → Sx) (s : Sx) (K N : ℕ)
    (h : ∀ i < N * K, MeasurableSet[M] (ω i ⁻¹' {s})) :
    MeasurableSet[M] (noBlock ω s K N) := by
  refine Finset.measurableSet_biInter _ fun j hj => ?_
  have hj' : j + 1 ≤ N := Finset.mem_range.1 hj
  refine (block_meas_of M ω s K j fun r hr => h _ ?_).compl
  calc j * K + r < j * K + K := Nat.add_lt_add_left hr _
    _ = (j + 1) * K := by ring
    _ ≤ N * K := Nat.mul_le_mul_right K hj'

omit [Fintype Sx] [IsProbabilityMeasure μ] in
/-- (i) A block of `K` periods in state `s` has probability `p^K`. -/
theorem block_prob {ω : ℕ → Ω → Sx} (hind : iIndepFun ω μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (s : Sx) (K j : ℕ) :
    μ (blockE ω s K j) = μ (ω 0 ⁻¹' {s}) ^ K := by
  have hinj : Function.Injective (fun r : ℕ => j * K + r) := fun a b h => by simpa using h
  have hpre := hind.precomp hinj
  unfold blockE
  rw [hpre.meas_biInter (S := range K) (s := fun r => ω (j * K + r) ⁻¹' {s})
    (fun r _ => ⟨{s}, measurableSet_singleton s, rfl⟩)]
  have : ∀ r ∈ range K, μ (ω (j * K + r) ⁻¹' {s}) = μ (ω 0 ⁻¹' {s}) :=
    fun r _ => (hid _).measure_mem_eq (measurableSet_singleton s)
  rw [Finset.prod_congr rfl this, Finset.prod_const, card_range]

omit [Fintype Sx] in
/-- (ii) No block among the first `N` has probability `(1 − p^K)^N`. -/
theorem no_block_prob {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i)) (hind : iIndepFun ω μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (s : Sx) (K N : ℕ) :
    μ (noBlock ω s K N) = (1 - μ (ω 0 ⁻¹' {s}) ^ K) ^ N := by
  set m : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (ω i) inferInstance with hmdef
  have hI : iIndep m μ := (iIndepFun_iff_iIndep _ _ _).1 hind
  have hle : ∀ i, m i ≤ mΩ := fun i => (hm i).comap_le
  have hsing : ∀ i, MeasurableSet[m i] (ω i ⁻¹' {s}) :=
    fun i => ⟨{s}, measurableSet_singleton s, rfl⟩
  have hEm : ∀ j, MeasurableSet (blockE ω s K j) := fun j =>
    block_meas_of mΩ ω s K j fun r _ => hle _ _ (hsing _)
  induction N with
  | zero => simp [noBlock]
  | succ N ih =>
    have e : noBlock ω s K (N + 1) = noBlock ω s K N ∩ (blockE ω s K N)ᶜ := by
      unfold noBlock
      rw [Finset.range_add_one, Finset.set_biInter_insert, Set.inter_comm]
    set Sa : Set ℕ := {i | i < N * K} with hSa
    set Tb : Set ℕ := {i | N * K ≤ i ∧ i < N * K + K} with hTb
    have hST : Disjoint Sa Tb := by
      rw [Set.disjoint_left]; intro i h1 h2; simp only [hSa, hTb, Set.mem_ofPred_eq] at h1 h2
      omega
    have hInd := indep_iSup_of_disjoint hle hI hST
    have hA : MeasurableSet[⨆ i ∈ Sa, m i] (noBlock ω s K N) :=
      noBlock_meas_of _ ω s K N fun i hi =>
        (le_iSup₂ (f := fun i (_ : i ∈ Sa) => m i) i (show i ∈ Sa from hi)) _ (hsing i)
    have hB : MeasurableSet[⨆ i ∈ Tb, m i] (blockE ω s K N)ᶜ :=
      (block_meas_of _ ω s K N fun r hr =>
        (le_iSup₂ (f := fun i (_ : i ∈ Tb) => m i) (N * K + r)
          (show N * K + r ∈ Tb from ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hr _⟩)) _
          (hsing _)).compl
    rw [e, (Indep_iff _ _ μ).1 hInd _ _ hA hB, ih, prob_compl_eq_one_sub (hEm N),
      block_prob hind hid s K N, pow_succ]

omit [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx] mΩ in
/-- (iii) A path that stays in `[−B, B]` has no block on which the sum moves by `K f(s)`. -/
theorem band_sub {f : Sx → ℝ} {ω : ℕ → Ω → Sx} {s : Sx} {B : ℝ} {K : ℕ}
    (hK : 2 * B < K * |f s|) (N : ℕ) :
    {x | ∀ n, |psum f ω n x| ≤ B} ⊆ noBlock ω s K N := by
  intro x hx
  simp only [noBlock, Set.mem_iInter, Set.mem_compl_iff]
  intro j _ hE
  simp only [blockE, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hE
  have hsplit : psum f ω (j * K + K) x = psum f ω (j * K) x + K * f s := by
    unfold psum
    rw [Finset.sum_range_add]
    have : ∀ r ∈ range K, f (ω (j * K + r) x) = f s := fun r hr => by rw [hE r hr]
    rw [Finset.sum_congr rfl this, Finset.sum_const, card_range, nsmul_eq_mul]
  have h1 := abs_le.1 (hx (j * K + K))
  have h0 := abs_le.1 (hx (j * K))
  rw [hsplit] at h1
  have hd : |(K : ℝ) * f s| ≤ 2 * B := abs_le.2 ⟨by linarith [h1.1, h0.2], by linarith [h1.2, h0.1]⟩
  rw [abs_mul, Nat.abs_cast] at hd
  linarith

omit [Fintype Sx] in
/-- (iv) The band `[−B, B]` holds with probability zero. -/
theorem band_null {f : Sx → ℝ} {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : iIndepFun ω μ) (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) {s : Sx} (hfs : f s ≠ 0)
    (hps : 0 < μ (ω 0 ⁻¹' {s})) (B : ℝ) :
    μ {x | ∀ n, |psum f ω n x| ≤ B} = 0 := by
  have hfa : 0 < |f s| := abs_pos.2 hfs
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * B / |f s|)
  have hK' : 2 * B < K * |f s| := (div_lt_iff₀ hfa).1 hK
  set p := μ (ω 0 ⁻¹' {s}) with hp
  have hpK : p ^ K ≠ 0 := pow_ne_zero _ hps.ne'
  have hc : 1 - p ^ K < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpK
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc
  have hbound : ∀ N, μ {x | ∀ n, |psum f ω n x| ≤ B} ≤ (1 - p ^ K) ^ N := fun N => by
    rw [← no_block_prob hm hind hid s K N]
    exact measure_mono (band_sub hK' N)
  exact le_antisymm (ge_of_tendsto' hlim hbound) zero_le

omit [Fintype Sx] in
/-- (iv) Almost every path leaves every bounded band. -/
theorem ae_unbounded {f : Sx → ℝ} {ω : ℕ → Ω → Sx} (hm : ∀ i, Measurable (ω i))
    (hind : iIndepFun ω μ) (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) {s : Sx} (hfs : f s ≠ 0)
    (hps : 0 < μ (ω 0 ⁻¹' {s})) :
    ∀ᵐ x ∂μ, ∀ B : ℝ, ∃ n, B < |psum f ω n x| := by
  have h : ∀ k : ℕ, ∀ᵐ x ∂μ, ∃ n, (k : ℝ) < |psum f ω n x| := fun k => by
    rw [ae_iff]
    have e : {x | ¬ ∃ n, (k : ℝ) < |psum f ω n x|} = {x | ∀ n, |psum f ω n x| ≤ k} := by
      ext x; simp only [Set.mem_ofPred_eq, not_exists, not_lt]
    rw [e]; exact band_null hm hind hid hfs hps k
  rw [← ae_all_iff] at h
  filter_upwards [h] with x hx B
  obtain ⟨k, hk⟩ := exists_nat_gt B
  obtain ⟨n, hn⟩ := hx k
  exact ⟨n, lt_trans hk hn⟩

end KnifeWander

end

#print axioms KnifeWander.block_meas_of
#print axioms KnifeWander.noBlock_meas_of
#print axioms KnifeWander.block_prob
#print axioms KnifeWander.no_block_prob
#print axioms KnifeWander.band_sub
#print axioms KnifeWander.band_null
#print axioms KnifeWander.ae_unbounded
