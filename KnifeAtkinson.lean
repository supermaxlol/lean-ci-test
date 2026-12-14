import KnifeErgodic

/-! Stage 636 (draft): Atkinson's recurrence theorem — the dependent Chung–Fuchs.

`f` ergodic for a probability `μ`, `φ` integrable with `∫ φ = 0`. Then for a.e. `x`, for every `δ > 0`,
`|∑_{k<n} φ (f^[k] x)| < δ` for infinitely many `n`. No independence anywhere.

Proof.
(i)   `sep`: let `A ε = {x | |S_n x| ≥ ε for all n ≥ 1}`. If `f^[j] x ∈ A ε` and `j < k` then
      `|S_k x − S_j x| = |S_{k−j}(f^[j] x)| ≥ ε`: the positions at visits to `A ε` are `ε`-separated.
(ii)  `null_A`: `μ (A ε) = 0`. Otherwise `a = μ(A ε) > 0`. At a point where both ergodic averages converge (635):
      visits to `A ε` before `N` number `> aN/2`, while every `|S_k x| ≤ C + δk` with `δ = aε/8`. Separated
      points of `[−B, B]`, `B = C + δN`, number `≤ 2B/ε + 1 = 2C/ε + aN/4 + 1` (distinct `⌊(S_k + B)/ε⌋₊`).
      So `aN/4 ≤ 2C/ε + 1` for every large `N`: false.
(iii) `recurrent`: a.e. `x` has `f^[m] x ∉ A(1/(j+1))` for all `m, j` (measure preserved). From time `n`, return
      within `δ/2^{k+1}` of `S_n`; chaining `k` steps keeps `|S| ≤ δ(1 − 2^{−k})` at times `≥ k`.
(iv)  `path_recurrent`, `path_dichotomy`: on path space with the shift, a stationary ergodic integrable return
      sequence comes back within every `δ` infinitely often a.s. IFF its mean is zero (with 635 `path_escape`).

Status: PROVED ON PAPER (given 634/635), Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Filter Topology Finset

namespace KnifeAtkinson

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → α}
variable {φ : α → ℝ}

/-- Points whose walk never comes back within `ε`. -/
def A (f : α → α) (φ : α → ℝ) (ε : ℝ) : Set α := {x | ∀ n, 1 ≤ n → ε ≤ |birkhoffSum f φ n x|}

lemma A_meas (hf : Measurable f) (hφ : Measurable φ) (ε : ℝ) : MeasurableSet (A f φ ε) := by
  have e : A f φ ε = ⋂ n, {x | 1 ≤ n → ε ≤ |birkhoffSum f φ n x|} := by ext; simp [A]
  rw [e]
  refine MeasurableSet.iInter fun n => ?_
  by_cases hn : 1 ≤ n
  · simp only [hn, true_implies]
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp (KnifeBirkhoff.birkhoffSum_measurable (n := n) hf hφ))
  · simp [hn]

omit [MeasurableSpace α] in
/-- Increments of the walk are walks from the shifted point. -/
lemma incr (x : α) (j i : ℕ) :
    birkhoffSum f φ (j + i) x - birkhoffSum f φ j x = birkhoffSum f φ i (f^[j] x) := by
  rw [birkhoffSum_add_right_apply]; ring

omit [MeasurableSpace α] in
/-- (i) Separation at visits. -/
lemma sep {ε : ℝ} {x : α} {j k : ℕ} (hjk : j < k) (hj : f^[j] x ∈ A f φ ε) :
    ε ≤ |birkhoffSum f φ k x - birkhoffSum f φ j x| := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  have := hj (i + 1) (Nat.le_add_left 1 i)
  rw [show j + i + 1 = j + (i + 1) by ring, incr]
  exact this

/-- Distinct `⌊·⌋₊` from `ε`-separation. -/
lemma floor_ne {ε u v : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : ε ≤ |u - v|) :
    ⌊u / ε⌋₊ ≠ ⌊v / ε⌋₊ := by
  intro he
  have h1 := Nat.floor_le (div_nonneg hu hε.le)
  have h2 := Nat.lt_floor_add_one (u / ε)
  have h3 := Nat.floor_le (div_nonneg hv hε.le)
  have h4 := Nat.lt_floor_add_one (v / ε)
  rw [he] at h1 h2
  have hlt : |u / ε - v / ε| < 1 := by rw [abs_sub_lt_iff]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hε, div_lt_one hε] at hlt
  linarith

/-- (ii) The never-return set is null. -/
theorem null_A (hf : Ergodic f μ) (hφm : Measurable φ) (hφ : Integrable φ μ) (h0 : ∫ y, φ y ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) : μ (A f φ ε) = 0 := by
  classical
  have hAm := A_meas hf.measurable hφm ε
  by_contra hpos
  set a := (μ (A f φ ε)).toReal with hadef
  have ha : 0 < a := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  set ind : α → ℝ := (A f φ ε).indicator (fun _ => (1 : ℝ)) with hind
  have hI : Integrable ind μ := (integrable_const (1 : ℝ)).indicator hAm
  have hIint : ∫ y, ind y ∂μ = a := by
    rw [hind, integral_indicator_const _ hAm, smul_eq_mul, mul_one]
    rfl
  have h1 := KnifeErgodic.ergodic_average hf hI
  have h2 := KnifeErgodic.ergodic_average hf hφ
  rw [hIint] at h1
  rw [h0] at h2
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  set δ := a * ε / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  -- linear growth bound on the walk
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hx2) δ hδ0)
  set C := ∑ k ∈ range K, |birkhoffSum f φ k x| with hC
  have hC0 : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  have hgrow : ∀ k : ℕ, |birkhoffSum f φ k x| ≤ C + δ * k := by
    intro k
    rcases lt_or_ge k K with hk | hk
    · have := single_le_sum (f := fun k => |birkhoffSum f φ k x|) (fun _ _ => abs_nonneg _)
        (mem_range.2 hk)
      have : 0 ≤ δ * k := by positivity
      linarith
    · have hd := hK k hk
      rw [Real.dist_eq, sub_zero, birkhoffAverage, smul_eq_mul] at hd
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp [birkhoffSum]; positivity
      · have hkpos : (0 : ℝ) < k := by exact_mod_cast h
        have e : |birkhoffSum f φ k x| = k * |(k : ℝ)⁻¹ * birkhoffSum f φ k x| := by
          rw [abs_mul, abs_inv, abs_of_pos hkpos, ← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul]
        rw [e]
        nlinarith [hd.le]
  -- many visits
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((tendsto_order.1 hx1).1 (a / 2) (half_lt_self ha))
  set N := max (max N1 1) (⌈(8 * C / ε + 8) / a⌉₊) with hN
  have hNN1 : N1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    exact_mod_cast this
  have hNbig : (8 * C / ε + 8) / a ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  set V := (range N).filter (fun k => f^[k] x ∈ A f φ ε) with hV
  have hcount : birkhoffSum f ind N x = V.card := by
    simp only [birkhoffSum, hind, Set.indicator_apply]
    rw [sum_boole]
  have hmany : a / 2 * N < V.card := by
    have := hN1 N hNN1
    rw [birkhoffAverage, hcount, smul_eq_mul] at this
    rw [lt_inv_mul_iff₀ hNpos] at this
    linarith
  -- few visits (packing)
  set B := C + δ * N with hB
  have hB0 : 0 ≤ B := by positivity
  have hbd : ∀ k ∈ V, 0 ≤ birkhoffSum f φ k x + B ∧ birkhoffSum f φ k x + B ≤ 2 * B := by
    intro k hk
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast (mem_range.1 (mem_filter.1 hk).1).le
    have h := hgrow k
    have : |birkhoffSum f φ k x| ≤ B := by
      rw [hB]; nlinarith
    constructor <;> linarith [abs_le.1 this]
  have hmaps : ∀ k ∈ V, ⌊(birkhoffSum f φ k x + B) / ε⌋₊ ∈ range (⌊2 * B / ε⌋₊ + 1) := by
    intro k hk
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (hbd k hk).2 hε.le)
  have hinj : Set.InjOn (fun k => ⌊(birkhoffSum f φ k x + B) / ε⌋₊) V := by
    intro j hj k hk hjk
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · refine floor_ne hε (hbd k hk).1 (hbd j hj).1 ?_ hjk.symm
      have := sep h (mem_filter.1 hj).2
      rwa [show birkhoffSum f φ k x + B - (birkhoffSum f φ j x + B) =
        birkhoffSum f φ k x - birkhoffSum f φ j x by ring]
    · refine floor_ne hε (hbd j hj).1 (hbd k hk).1 ?_ hjk
      have := sep h (mem_filter.1 hk).2
      rwa [show birkhoffSum f φ j x + B - (birkhoffSum f φ k x + B) =
        birkhoffSum f φ j x - birkhoffSum f φ k x by ring]
  have hcard : V.card ≤ ⌊2 * B / ε⌋₊ + 1 := by
    have := card_le_card_of_injOn _ hmaps hinj
    rwa [card_range] at this
  have hfew : (V.card : ℝ) ≤ 2 * B / ε + 1 := by
    have h := Nat.floor_le (div_nonneg (by positivity : (0 : ℝ) ≤ 2 * B) hε.le)
    have : (V.card : ℝ) ≤ (⌊2 * B / ε⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  -- contradiction
  have e2 : 2 * B / ε = 2 * C / ε + a * N / 4 := by
    rw [hB, hδ]; field_simp; ring
  rw [e2] at hfew
  have hbig : 8 * C / ε + 8 ≤ a * N := by
    have := (div_le_iff₀ ha).1 hNbig
    linarith
  have e3 : 8 * C / ε = 4 * (2 * C / ε) := by ring
  linarith

/-- (iii) Atkinson's theorem: the mean-zero ergodic walk returns within every `δ > 0` infinitely often. -/
theorem recurrent (hf : Ergodic f μ) (hφm : Measurable φ) (hφ : Integrable φ μ)
    (h0 : ∫ y, φ y ∂μ = 0) :
    ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ n, M ≤ n ∧ |birkhoffSum f φ n x| < δ := by
  have hgen : ∀ᵐ x ∂μ, ∀ j m : ℕ, f^[m] x ∉ A f φ (1 / ((j : ℝ) + 1)) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun m => ?_
    have hAm := A_meas hf.measurable hφm (1 / ((j : ℝ) + 1))
    have hz : μ (f^[m] ⁻¹' A f φ (1 / ((j : ℝ) + 1))) = 0 := by
      rw [(hf.toMeasurePreserving.iterate m).measure_preimage hAm.nullMeasurableSet]
      exact null_A hf hφm hφ h0 (by positivity)
    exact (measure_eq_zero_iff_ae_notMem.1 hz).mono fun x hx => hx
  filter_upwards [hgen] with x hx δ hδ M
  -- one return step from any time, within any tolerance
  have hstep : ∀ η : ℝ, 0 < η → ∀ m : ℕ, ∃ i, 1 ≤ i ∧ |birkhoffSum f φ i (f^[m] x)| < η := by
    intro η hη m
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hη
    have h := hx j m
    simp only [A, Set.mem_ofPred_eq, not_forall, not_le, exists_prop] at h
    obtain ⟨i, hi, hlt⟩ := h
    exact ⟨i, hi, hlt.trans hj⟩
  have hchain : ∀ k : ℕ, ∃ n, k ≤ n ∧ |birkhoffSum f φ n x| ≤ δ * (1 - (1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, by simp [birkhoffSum]⟩
    | succ k ih =>
      obtain ⟨n, hn, hs⟩ := ih
      obtain ⟨i, hi, hr⟩ := hstep (δ * (1 / 2 : ℝ) ^ (k + 1)) (by positivity) n
      refine ⟨n + i, by omega, ?_⟩
      have e : birkhoffSum f φ (n + i) x = birkhoffSum f φ n x + birkhoffSum f φ i (f^[n] x) := by
        have := incr (f := f) (φ := φ) x n i; linarith
      have hp : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      rw [e]
      calc |birkhoffSum f φ n x + birkhoffSum f φ i (f^[n] x)|
          ≤ |birkhoffSum f φ n x| + |birkhoffSum f φ i (f^[n] x)| := abs_add_le _ _
        _ ≤ δ * (1 - (1 / 2 : ℝ) ^ k) + δ * (1 / 2 : ℝ) ^ (k + 1) := add_le_add hs hr.le
        _ = δ * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by rw [hp]; ring
  obtain ⟨n, hn, hs⟩ := hchain M
  refine ⟨n, hn, lt_of_le_of_lt hs ?_⟩
  have : 0 < δ * (1 / 2 : ℝ) ^ M := by positivity
  linarith

/-- (iv) Stationary ergodic integrable returns, mean zero: the cumulative return comes back within every
`δ > 0` infinitely often, a.s. -/
theorem path_recurrent {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν] (hν : Ergodic KnifeErgodic.shift ν)
    (hint : Integrable (fun y : ℕ → ℝ => y 0) ν) (h0 : ∫ y, y 0 ∂ν = 0) :
    ∀ᵐ x ∂ν, ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ n, M ≤ n ∧ |∑ i ∈ range n, x i| < δ := by
  filter_upwards [recurrent hν (measurable_pi_apply 0) hint h0] with x hx δ hδ M
  obtain ⟨n, hn, hs⟩ := hx δ hδ M
  exact ⟨n, hn, by rwa [KnifeErgodic.birkhoffSum_coord] at hs⟩

/-- (iv') The dependent dichotomy: recurrent to every window a.s. iff mean zero. -/
theorem path_dichotomy {ν : Measure (ℕ → ℝ)} [IsProbabilityMeasure ν] (hν : Ergodic KnifeErgodic.shift ν)
    (hint : Integrable (fun y : ℕ → ℝ => y 0) ν) :
    (∀ᵐ x ∂ν, ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ n, M ≤ n ∧ |∑ i ∈ range n, x i| < δ) ↔
      ∫ y, y 0 ∂ν = 0 := by
  constructor
  · intro hrec
    by_contra hm
    obtain ⟨x, h1, h2⟩ := (hrec.and (KnifeErgodic.path_escape hν hint hm)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h2 1)
    obtain ⟨n, hn, hs⟩ := h1 1 one_pos N
    exact lt_asymm hs (hN n hn)
  · exact path_recurrent hν hint

end KnifeAtkinson

end

#print axioms KnifeAtkinson.null_A
#print axioms KnifeAtkinson.recurrent
#print axioms KnifeAtkinson.path_dichotomy
