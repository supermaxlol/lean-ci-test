import KnifeReturn
import Mathlib.Probability.BorelCantelli

/-! Stage 628 (draft): knife-edge oscillation and window recurrence for ANY bounded move law.

Stages 592/594 need finitely many states. Here the one-period log ratios `X i` are real, i.i.d., bounded by
`c`, with mean zero and `P(X 0 ≠ 0) > 0`; their law is otherwise arbitrary (continuous, countable, mixed).

(i)   `mart`: `M n = ∑_{i<n} X (i+1)` is a martingale for the natural filtration of `X`
      (Mathlib: conditional expectation of an independent later move).
(ii)  `freq_big`: some `η > 0` has `P(|X 0| > η) > 0`, so by the second Borel–Cantelli lemma almost surely
      `|X (n+1)| > η` infinitely often.
(iii) `not_conv`: hence `M` does not converge (its increments do not tend to 0).
(iv)  `ae_unbdd`: Mathlib's one-sided martingale bound (bounded above ⇔ converges ⇔ bounded below, for
      bounded increments) gives: almost surely `M`, and so `S n = ∑_{i<n} X i`, is unbounded above and below.
(v)   `ae_returns`: almost surely `S` exceeds every level and falls below every level after every date, and
      returns to `[−c, c]` after every date (stage 594's deterministic crossing lemma).

This removes 594's finite-state assumption (stage 592's block argument is replaced by Borel–Cantelli).
Return to arbitrarily small windows for a general bounded law is NOT claimed (finite states: stage 627).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace KnifeBounded

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

/-- The walk. -/
def S (X : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) : ℝ := ∑ i ∈ range n, X i x

/-- The walk started after the first move. -/
def M (X : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) : ℝ := ∑ i ∈ range n, X (i + 1) x

omit mΩ in
theorem S_succ (n : ℕ) (x : Ω) : S X (n + 1) x = X 0 x + M X n x := by
  simp only [S, M, sum_range_succ']
  ring

omit mΩ in
theorem M_step (n : ℕ) : M X (n + 1) - M X n = X (n + 1) := by
  funext x
  simp only [Pi.sub_apply, M, sum_range_succ, add_sub_cancel_left]

section Mart
variable (hXm : ∀ i, Measurable (X i))

/-- Natural filtration of the moves. -/
def F : Filtration ℕ mΩ := Filtration.natural X fun i => (hXm i).stronglyMeasurable

theorem adapted : StronglyAdapted (F hXm) (M X) := by
  intro n
  have h : Measurable[F hXm n] (fun x => ∑ i ∈ range n, X (i + 1) x) :=
    Finset.measurable_sum _ fun i hi => (comap_measurable (X (i + 1))).mono (by
      show MeasurableSpace.comap (X (i + 1)) inferInstance ≤
        ⨆ j ≤ n, MeasurableSpace.comap (X j) inferInstance
      exact le_iSup₂ (f := fun j (_ : j ≤ n) => MeasurableSpace.comap (X j) inferInstance) (i + 1)
        (by have := mem_range.1 hi; omega)) le_rfl
  exact h.stronglyMeasurable

/-- (i) Mean-zero bounded i.i.d. moves give a martingale. -/
theorem mart (hX : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {c : ℝ}
    (hc : ∀ i x, |X i x| ≤ c) (h0 : ∫ x, X 0 x ∂μ = 0) : Martingale (M X) (F hXm) μ := by
  have hint : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_bound (hXm i).aestronglyMeasurable c (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hc i x)
  have hz : ∀ i, ∫ x, X i x ∂μ = 0 := fun i => by rw [(hid i).integral_eq, h0]
  refine martingale_of_condExp_sub_eq_zero_nat (adapted hXm) (fun n => ?_) (fun n => ?_)
  · show Integrable (fun x => ∑ i ∈ range n, X (i + 1) x) μ
    exact integrable_finsetSum _ fun i _ => hint (i + 1)
  · rw [M_step]
    filter_upwards [hX.condExp_natural_ae_eq_of_lt (fun i => (hXm i).stronglyMeasurable)
      (Nat.lt_succ_self n)] with x hx
    have hx' : (μ[X (n + 1) | F hXm n]) x = ∫ y, X (n + 1) y ∂μ := hx
    rw [hx', hz]
    rfl

end Mart

omit [IsProbabilityMeasure μ] in
/-- (ii) A threshold `η > 0` exceeded with positive probability. -/
theorem exists_eta (hne : 0 < μ {x | X 0 x ≠ 0}) :
    ∃ η : ℝ, 0 < η ∧ 0 < μ {x | η < |X 0 x|} := by
  by_contra h
  push Not at h
  have hsub : {x | X 0 x ≠ 0} ⊆ ⋃ k : ℕ, {x | 1 / ((k : ℝ) + 1) < |X 0 x|} := fun x hx => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.2 hx)
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  have hnull : μ {x | X 0 x ≠ 0} = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun k =>
      le_antisymm (h _ (by positivity)) zero_le)
  exact hne.ne' hnull

/-- (ii) Second Borel–Cantelli: big moves happen infinitely often, almost surely. -/
theorem freq_big (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {η : ℝ} (hp : 0 < μ {x | η < |X 0 x|}) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, η < |X (n + 1) x| := by
  set A : Set ℝ := {y | η < |y|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_abs.measurable
  set E : ℕ → Set Ω := fun n => X (n + 1) ⁻¹' A
  have hEm : ∀ n, MeasurableSet (E n) := fun n => hXm (n + 1) hA
  have hEμ : ∀ n, μ (E n) = μ {x | η < |X 0 x|} := fun n => (hid (n + 1)).measure_mem_eq hA
  have hX1 : iIndep (fun n => MeasurableSpace.comap (X (n + 1)) inferInstance) μ :=
    hX.iIndep.precomp (g := Nat.succ) Nat.succ_injective
  have hI : iIndepSet E μ := (iIndepSet_iff _ _).2 fun s f H =>
    hX1.meas_biInter fun i hi =>
      (MeasurableSpace.generateFrom_le (s := {E i}) fun t ht => by
        rw [Set.mem_singleton_iff.1 ht]; exact ⟨A, hA, rfl⟩) _ (H i hi)
  have htsum : (∑' n, μ (E n)) = ∞ := by
    simp_rw [hEμ]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp.ne'
  have h1 := measure_limsup_eq_one hEm hI htsum
  have hae : ∀ᵐ x ∂μ, x ∈ limsup E atTop :=
    (ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hEm).nullMeasurableSet).2 (by rw [h1, measure_univ])
  filter_upwards [hae] with x hx
  exact mem_limsup_iff_frequently_mem.1 hx

/-- (iii) Increments that are infinitely often above `η` rule out convergence. -/
theorem no_limit {T : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hfreq : ∃ᶠ n in atTop, η < |T (n + 1) - T n|) : ¬ ∃ L, Tendsto T atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hd : Tendsto (fun n => T (n + 1) - T n) atTop (𝓝 0) := by
    simpa using (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  have hev : ∀ᶠ n in atTop, |T (n + 1) - T n| < η := by
    filter_upwards [hd.eventually (Metric.ball_mem_nhds 0 hη)] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨n, h1, h2⟩ := (hfreq.and_eventually hev).exists
  linarith

/-- (iv) Almost surely the walk is unbounded above and below. -/
theorem ae_unbdd (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {c : ℝ} (hc : ∀ i x, |X i x| ≤ c)
    (h0 : ∫ x, X 0 x ∂μ = 0) (hne : 0 < μ {x | X 0 x ≠ 0}) :
    ∀ᵐ x ∂μ, ¬ BddAbove (Set.range fun n => S X n x) ∧ ¬ BddBelow (Set.range fun n => S X n x) := by
  obtain ⟨η, hη, hp⟩ := exists_eta hne
  have hc0 : 0 ≤ c := le_trans (abs_nonneg _) (hc 0 (nonempty_of_measure_ne_zero hne.ne').some)
  have hM := mart hXm hX hid hc h0
  have hbdd : ∀ᵐ x ∂μ, ∀ i, |M X (i + 1) x - M X i x| ≤ (c.toNNReal : ℝ) :=
    ae_of_all _ fun x i => by
      rw [Real.coe_toNNReal _ hc0]
      have := congrFun (M_step (X := X) i) x
      simp only [Pi.sub_apply] at this
      rw [this]; exact hc _ _
  filter_upwards [hM.bddAbove_range_iff_bddBelow_range hbdd,
    hM.submartingale.bddAbove_iff_exists_tendsto hbdd, freq_big hXm hX hid hp] with x hiff hconv hfr
  have hnc : ¬ ∃ L, Tendsto (fun n => M X n x) atTop (𝓝 L) := by
    refine no_limit hη (hfr.mono fun n hn => ?_)
    have := congrFun (M_step (X := X) n) x
    simp only [Pi.sub_apply] at this
    rwa [this]
  have hA : ¬ BddAbove (Set.range fun n => M X n x) := fun h => hnc (hconv.1 h)
  have hB : ¬ BddBelow (Set.range fun n => M X n x) := fun h => hA (hiff.2 h)
  constructor
  · rintro ⟨a, ha⟩
    apply hA
    refine ⟨a + c, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : S X (n + 1) x ≤ a := ha ⟨n + 1, rfl⟩
    rw [S_succ] at h1
    have h2 := (abs_le.1 (hc 0 x)).1
    show M X n x ≤ a + c
    linarith
  · rintro ⟨a, ha⟩
    apply hB
    refine ⟨a - c, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : a ≤ S X (n + 1) x := ha ⟨n + 1, rfl⟩
    rw [S_succ] at h1
    have h2 := (abs_le.1 (hc 0 x)).2
    show a - c ≤ M X n x
    linarith

/-- (v) Two-sided oscillation and return to `[−c, c]` infinitely often, for any bounded mean-zero law. -/
theorem ae_returns (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {c : ℝ} (hc : ∀ i x, |X i x| ≤ c)
    (h0 : ∫ x, X 0 x ∂μ = 0) (hne : 0 < μ {x | X 0 x ≠ 0}) :
    ∀ᵐ x ∂μ, (∀ B : ℝ, ∀ m : ℕ, ∃ n, m ≤ n ∧ B < S X n x) ∧
      (∀ B : ℝ, ∀ m : ℕ, ∃ n, m ≤ n ∧ S X n x < B) ∧
      (∀ m : ℕ, ∃ n, m ≤ n ∧ |S X n x| ≤ c) := by
  filter_upwards [ae_unbdd hXm hX hid hc h0 hne] with x hx
  obtain ⟨hA, hB⟩ := hx
  have hstep : ∀ i, |(fun n => S X n x) (i + 1) - (fun n => S X n x) i| ≤ c := fun i => by
    simp only [S, sum_range_succ, add_sub_cancel_left]
    exact hc _ _
  refine ⟨KnifeReturn.exceeds hA, KnifeReturn.below hB, fun m => ?_⟩
  obtain ⟨a, ham, ha⟩ := KnifeReturn.exceeds hA 0 m
  obtain ⟨b, hba, hb⟩ := KnifeReturn.below hB 0 a
  obtain ⟨k, hak, -, hk⟩ := KnifeReturn.crossing (S := fun n => S X n x) hstep hba ha hb.le
  exact ⟨k, le_trans ham hak, hk⟩

end KnifeBounded

end

#print axioms KnifeBounded.mart
#print axioms KnifeBounded.freq_big
#print axioms KnifeBounded.ae_unbdd
#print axioms KnifeBounded.ae_returns
