import KnifeWindow
import KnifeReturn

/-! Stage 627 (draft): recurrence for every finite-state knife edge (Chung–Fuchs for finitely many moves).

Setting of stage 594: i.i.d. periods with finitely many states `Sx`, one-period log ratio `f : Sx → ℝ` with mean
zero and some move `f s ≠ 0` of positive probability. Stages 603/604/609 (lattice moves) and 617 (an incommensurate
pair) each covered one case, with 594's window recurrence as a hypothesis. Here the cases are shown exhaustive and
glued, so nothing is assumed beyond the setting.

(i)   `pos_neg`: some move of positive probability is positive and some is negative (mean zero).
(ii)  `dichotomy`: either some positive move `p` and negative move `−q` (both of positive probability) have `p/q`
      irrational, or every move of positive probability is an integer multiple of one `h > 0` (common denominator
      over the finitely many states).
(iii) `support_ae`: almost surely every period lands in a state of positive probability.
(iv)  Lattice case: the walk is `h` times an i.i.d. integer walk; 594 gives return to a bounded window, 604 (a) a
      point visited infinitely often, which is a sum of moves; 609 (`lattice_return'`) gives exact return to `0`
      infinitely often.
(v)   `recurrence`: almost surely, for every `δ > 0`, `|S_n| < δ` infinitely often. With 603: exact return holds
      in the lattice case and fails on every path in the incommensurate case.

The general Chung–Fuchs theorem (moves with an arbitrary law and a mean) is not claimed.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Finset

namespace KnifeRecurrence
open KnifeWander (psum)

variable {Sx : Type*} [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ω : ℕ → Ω → Sx}

theorem meas_any {γ : Type*} [MeasurableSpace γ] (g : Sx → γ) : Measurable g := measurable_of_countable g

/-- The mean as a finite sum. -/
theorem mean_eq (f : Sx → ℝ) (hm : Measurable (ω 0)) :
    ∫ x, f (ω 0 x) ∂μ = ∑ s, μ.real (ω 0 ⁻¹' {s}) * f s := by
  rw [← integral_map hm.aemeasurable (meas_any f).aestronglyMeasurable, integral_fintype]
  · refine sum_congr rfl fun s _ => ?_
    rw [map_measureReal_apply hm (measurableSet_singleton s), smul_eq_mul]
  · exact Integrable.of_finite

/-- (i) A positive and a negative move of positive probability. -/
theorem pos_neg (f : Sx → ℝ) (hm : Measurable (ω 0)) (h0 : ∫ x, f (ω 0 x) ∂μ = 0) {s : Sx} (hfs : f s ≠ 0)
    (hps : 0 < μ.real (ω 0 ⁻¹' {s})) :
    (∃ a, 0 < f a ∧ 0 < μ.real (ω 0 ⁻¹' {a})) ∧ (∃ b, f b < 0 ∧ 0 < μ.real (ω 0 ⁻¹' {b})) := by
  rw [mean_eq f hm] at h0
  have hnn : ∀ t, 0 ≤ μ.real (ω 0 ⁻¹' {t}) := fun t => measureReal_nonneg
  constructor
  · by_contra hno
    push Not at hno
    have hle : ∀ t, μ.real (ω 0 ⁻¹' {t}) * f t ≤ 0 := fun t => by
      by_cases hp : 0 < μ.real (ω 0 ⁻¹' {t})
      · exact mul_nonpos_of_nonneg_of_nonpos (hnn t) (not_lt.1 fun h => absurd hp (not_lt.2 (hno t h)))
      · rw [show μ.real (ω 0 ⁻¹' {t}) = 0 by linarith [hnn t]]; simp
    have hall := (sum_eq_zero_iff_of_nonpos fun t _ => hle t).1 h0 s (mem_univ s)
    rcases mul_eq_zero.1 hall with h | h
    · linarith
    · exact hfs h
  · by_contra hno
    push Not at hno
    have hge : ∀ t, 0 ≤ μ.real (ω 0 ⁻¹' {t}) * f t := fun t => by
      by_cases hp : 0 < μ.real (ω 0 ⁻¹' {t})
      · exact mul_nonneg (hnn t) (not_lt.1 fun h => absurd hp (not_lt.2 (hno t h)))
      · rw [show μ.real (ω 0 ⁻¹' {t}) = 0 by linarith [hnn t]]; simp
    have hall := (sum_eq_zero_iff_of_nonneg fun t _ => hge t).1 h0 s (mem_univ s)
    rcases mul_eq_zero.1 hall with h | h
    · linarith
    · exact hfs h

/-- States of positive probability. -/
def supp (μ : Measure Ω) (ω : ℕ → Ω → Sx) : Set Sx := {t | 0 < μ.real (ω 0 ⁻¹' {t})}

/-- (iii) Almost surely every period lands in the support. -/
theorem support_ae (_hm : ∀ i, Measurable (ω i)) (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) :
    ∀ᵐ x ∂μ, ∀ i, ω i x ∈ supp μ ω := by
  refine ae_all_iff.2 fun i => ?_
  have hN : μ (ω 0 ⁻¹' (supp μ ω)ᶜ) = 0 := by
    have : ω 0 ⁻¹' (supp μ ω)ᶜ = ⋃ t ∈ (supp μ ω)ᶜ, ω 0 ⁻¹' {t} := by ext x; simp
    rw [this, measure_biUnion_null_iff (Set.to_countable _)]
    intro t ht
    simp only [supp, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at ht
    exact (measureReal_eq_zero_iff).1 (le_antisymm ht measureReal_nonneg)
  have hi : μ (ω i ⁻¹' (supp μ ω)ᶜ) = 0 := by
    rw [(hid i).measure_mem_eq (MeasurableSet.of_discrete)]; exact hN
  exact (measure_eq_zero_iff_ae_notMem.1 hi).mono fun x hx => by simpa using hx

omit [Fintype Sx] [MeasurableSpace Sx] [MeasurableSingletonClass Sx] [IsProbabilityMeasure μ] in
/-- (ii) No incommensurate pair: every supported move is a rational multiple `k/d` of one positive move. -/
theorem rational_multiple (f : Sx → ℝ) {a0 b0 : Sx} (ha0 : 0 < f a0) (hb0 : f b0 < 0)
    (hcomm : ∀ a b, 0 < f a → f b < 0 → a ∈ supp μ ω → b ∈ supp μ ω →
      ∃ m n : ℕ, m ≠ 0 ∧ (m : ℝ) * f a = n * (-f b))
    (hsa : a0 ∈ supp μ ω) (hsb : b0 ∈ supp μ ω) (t : Sx) :
    ∃ k : ℤ, ∃ d : ℕ, 0 < d ∧ (t ∈ supp μ ω → f t * d = k * f a0) := by
  by_cases ht : t ∈ supp μ ω
  swap
  · exact ⟨0, 1, one_pos, fun h => absurd h ht⟩
  rcases lt_trichotomy (f t) 0 with hneg | hz | hpos
  · obtain ⟨m, n, hm, e⟩ := hcomm a0 t ha0 hneg hsa ht
    have hn : n ≠ 0 := by
      rintro rfl
      simp at e
      rcases e with h | h
      · exact hm (by exact_mod_cast h)
      · linarith
    refine ⟨-(m : ℤ), n, Nat.pos_of_ne_zero hn, fun _ => ?_⟩
    push_cast; linarith
  · exact ⟨0, 1, one_pos, fun _ => by rw [hz]; simp⟩
  · obtain ⟨m, n, hm, e⟩ := hcomm t b0 hpos hb0 ht hsb
    obtain ⟨m', n', hm', e'⟩ := hcomm a0 b0 ha0 hb0 hsa hsb
    have hq : 0 < -f b0 := by linarith
    have hn' : n' ≠ 0 := by
      rintro rfl
      simp at e'
      rcases e' with h | h
      · exact hm' (by exact_mod_cast h)
      · linarith
    refine ⟨(n * m' : ℕ), m * n', Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn'), fun _ => ?_⟩
    push_cast
    -- f t * (m n') = n q n' = n m' f a0
    have h1 : f t * m = n * (-f b0) := by linarith
    have h2 : (n' : ℝ) * (-f b0) = m' * f a0 := by linarith
    calc f t * ((m : ℝ) * n') = (f t * m) * n' := by ring
      _ = n * ((n' : ℝ) * (-f b0)) := by rw [h1]; ring
      _ = n * (m' * f a0) := by rw [h2]
      _ = (n : ℝ) * m' * f a0 := by ring

/-- (v) Recurrence to every small window, every finite-state knife edge. -/
theorem recurrence (f : Sx → ℝ) (hm : ∀ i, Measurable (ω i)) (hind : iIndepFun ω μ)
    (hid : ∀ i, IdentDistrib (ω i) (ω 0) μ μ) (h0 : ∫ x, f (ω 0 x) ∂μ = 0) {s : Sx} (hfs : f s ≠ 0)
    (hps : 0 < μ (ω 0 ⁻¹' {s})) :
    ∀ᵐ x ∂μ, ∀ δ : ℝ, 0 < δ → ∀ m, ∃ n, m ≤ n ∧ |psum f ω n x| < δ := by
  set c : ℝ := ∑ t, |f t|
  have hc : ∀ t, |f t| ≤ c := fun t =>
    single_le_sum (f := fun t => |f t|) (fun t _ => abs_nonneg _) (mem_univ t)
  have hret := KnifeReturn.ae_returns f hm hind hid h0 hfs hps hc
  have hwin : ∀ᵐ x ∂μ, ∀ m, ∃ n, m ≤ n ∧ |psum f ω n x| ≤ c := hret.mono fun x hx => hx.2.2
  have hps' : 0 < μ.real (ω 0 ⁻¹' {s}) :=
    ENNReal.toReal_pos hps.ne' (measure_ne_top _ _)
  obtain ⟨⟨a0, ha0, hpa0⟩, ⟨b0, hb0, hpb0⟩⟩ := pos_neg f (hm 0) h0 hfs hps'
  by_cases hinc : ∃ a b, 0 < f a ∧ f b < 0 ∧ a ∈ supp μ ω ∧ b ∈ supp μ ω ∧
      ∀ m n : ℕ, (m : ℝ) * f a = n * (-f b) → m = 0
  · -- incommensurate pair: stage 617
    obtain ⟨a, b, ha, hb, hsa, hsb, hab⟩ := hinc
    exact KnifeWindow.ae_all_windows (X := ω) (meas_any f) hm hind hid ha hb hsa hsb hab hwin
  · -- lattice case: stages 604 + 609
    push Not at hinc
    have hcomm : ∀ a b, 0 < f a → f b < 0 → a ∈ supp μ ω → b ∈ supp μ ω →
        ∃ m n : ℕ, m ≠ 0 ∧ (m : ℝ) * f a = n * (-f b) := fun a b ha hb hsa hsb => by
      obtain ⟨m, n, e, hm0⟩ := hinc a b ha hb hsa hsb
      exact ⟨m, n, hm0, e⟩
    choose k d hd hkd using rational_multiple (μ := μ) (ω := ω) f ha0 hb0 hcomm hpa0 hpb0
    set D : ℕ := ∏ t, d t
    have hD : 0 < D := prod_pos fun t _ => hd t
    have hdvd : ∀ t, d t ∣ D := fun t => dvd_prod_of_mem d (mem_univ t)
    set h : ℝ := f a0 / D
    have hh : 0 < h := div_pos ha0 (by exact_mod_cast hD)
    set z : Sx → ℤ := fun t => k t * ((D / d t : ℕ) : ℤ)
    have hfz : ∀ t ∈ supp μ ω, f t = z t * h := fun t ht => by
      have e := hkd t ht
      have hdt : (0 : ℝ) < d t := by exact_mod_cast hd t
      have hq : ((D / d t : ℕ) : ℝ) * d t = D := by exact_mod_cast Nat.div_mul_cancel (hdvd t)
      have hDr : (0 : ℝ) < D := by exact_mod_cast hD
      have goal : f t = (k t : ℝ) * ((D / d t : ℕ) : ℝ) * (f a0 / D) := by
        rw [eq_comm, mul_div_assoc', div_eq_iff hDr.ne']
        linear_combination (-((D / d t : ℕ) : ℝ)) * e + f t * hq
      show f t = ((k t * ((D / d t : ℕ) : ℤ) : ℤ) : ℝ) * (f a0 / D)
      rw [Int.cast_mul, Int.cast_natCast]; exact goal
    -- the integer walk
    set X : ℕ → Ω → ℤ := fun i x => z (ω i x)
    have hXm : ∀ i, Measurable (X i) := fun i => (meas_any z).comp (hm i)
    have hX : iIndepFun X μ := hind.comp (fun _ => z) fun _ => meas_any z
    have hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i => (hid i).comp (meas_any z)
    have hsub : ∀ t, μ.real (ω 0 ⁻¹' {t}) ≤ μ.real (X 0 ⁻¹' {z t}) := fun t =>
      measureReal_mono (fun x hx => by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢; simp [X, hx])
    have hza : 0 < z a0 := by
      have := hfz a0 hpa0
      have : (0 : ℝ) < z a0 := by
        by_contra hle; push Not at hle; nlinarith
      exact_mod_cast this
    have hzb : z b0 < 0 := by
      have := hfz b0 hpb0
      have : (z b0 : ℝ) < 0 := by
        by_contra hle; push Not at hle; nlinarith
      exact_mod_cast this
    have hS : ∀ᵐ x ∂μ, ∀ n, psum f ω n x = (KnifeLevy.S X n x : ℝ) * h := by
      filter_upwards [support_ae hm hid] with x hx n
      simp only [psum, KnifeLevy.S, X]; push_cast
      rw [sum_mul]
      exact sum_congr rfl fun i _ => hfz _ (hx i)
    have hio : ∀ᵐ x ∂μ, ∃ y : ℤ, y ∈ AddSubmonoid.closure {v : ℤ | 0 < μ.real (X 0 ⁻¹' {v})} ∧
        ∀ m, ∃ n, m ≤ n ∧ KnifeLevy.S X n x = y := by
      filter_upwards [hwin, hS, support_ae hm hid] with x hw hSx hsx
      obtain ⟨y, hy⟩ := KnifeLattice.visited_io (S := fun n => psum f ω n x) hh
        (fun n => ⟨KnifeLevy.S X n x, hSx n⟩) hw
      have hyS : ∀ n, psum f ω n x = y * h → KnifeLevy.S X n x = y := fun n e => by
        rw [hSx n] at e
        exact_mod_cast mul_right_cancel₀ hh.ne' e
      obtain ⟨n0, -, e0⟩ := hy 0
      refine ⟨y, ?_, fun m => ?_⟩
      · rw [← hyS n0 e0]
        exact AddSubmonoid.sum_mem _ fun i _ =>
          AddSubmonoid.subset_closure ((hsx i).trans_le (hsub _))
      · obtain ⟨n, hn, e⟩ := hy m
        exact ⟨n, hn, hyS n e⟩
    have hzero := KnifeLevy.lattice_return' hXm hX hXid hza hzb
      ((hpa0).trans_le (hsub a0)) ((hpb0).trans_le (hsub b0)) hio
    filter_upwards [hzero, hS] with x hx hSx δ hδ m
    obtain ⟨n, hn, e⟩ := hx m
    exact ⟨n, hn, by rw [hSx n, e]; simpa using hδ⟩

end KnifeRecurrence

end

#print axioms KnifeRecurrence.pos_neg
#print axioms KnifeRecurrence.recurrence
