import KnifeSum

/-! Stage 632 (draft): the counting lemma, any i.i.d. real moves.

`∑ₙ P(|S_n| < kε) ≤ 2k · ∑ₙ P(|S_n| < ε)` for every `k` and `ε > 0`.

Proof (fixed times only).
(i)  `cell`: for a cell `I = [a, a + ε)`, split each visit to `I` by the first time `j` the walk entered `I`.
     A later visit at time `n` then has `|S_n − S_j| < ε`; the first-entry event lies in the past at `j`, the
     increment `S_n − S_j` is a function of the shifted moves, independent with the law of `S_{n−j}` (631).
     Summing over `n`, then `j` (Tonelli in `ℝ≥0∞`): `∑ₙ P(S_n ∈ I) ≤ ∑ⱼ P(first entry at j) · ∑ₘ P(|S_m| < ε)`,
     and the first-entry events are disjoint, so their probabilities sum to at most `1`.
(ii) `count`: `(−kε, kε)` is covered by `2k` such cells.

Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Finset

namespace KnifeCount

open KnifeSum

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : ℕ → Ω → ℝ}

local notation "S" => KnifeWindow.S id X

/-- (i) Visits to one cell of width `ε` are dominated by visits to `(−ε, ε)`. -/
theorem cell (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ε : ℝ} (a : ℝ) :
    ∑' n, μ {ω | S n ω ∈ Set.Ico a (a + ε)} ≤ ∑' m, μ {ω | |S m ω| < ε} := by
  classical
  set I := Set.Ico a (a + ε) with hIdef
  have hI : MeasurableSet I := measurableSet_Ico
  set A := ∑' m, μ {ω | |S m ω| < ε} with hAdef
  have hSpast : ∀ i j, i ≤ j → ∀ {B : Set ℝ}, MeasurableSet B →
      MeasurableSet[KnifeWindow.past (m0 := m0) X hXm j] {ω | S i ω ∈ B} := fun i j hij B hB =>
    (KnifeWindow.past (m0 := m0) X hXm).mono hij _ (KnifeWindow.S_past measurable_id hXm i hB)
  -- first entry into the cell at time `j`
  let Fst : ℕ → Set Ω := fun j => {ω | S j ω ∈ I} ∩ ⋂ i ∈ range j, {ω | S i ω ∈ Iᶜ}
  have hFpast : ∀ j, MeasurableSet[KnifeWindow.past (m0 := m0) X hXm j] (Fst j) := fun j =>
    (hSpast j j le_rfl hI).inter
      (Finset.measurableSet_biInter _ fun i hi => hSpast i j (le_of_lt (mem_range.1 hi)) hI.compl)
  have hFm : ∀ j, MeasurableSet (Fst j) := fun j =>
    (KnifeWindow.past (m0 := m0) X hXm).le j _ (hFpast j)
  have hFdisj : Pairwise (Function.onFun Disjoint Fst) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    simp only [Fst, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, mem_range, Set.mem_compl_iff]
      at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2 i h hi.1
    · exact hi.2 j h hj.1
  have hFsum : ∑' j, μ (Fst j) ≤ 1 := by
    rw [← measure_iUnion hFdisj hFm]
    exact prob_le_one
  -- the joint events
  let B : ℕ → ℕ → Set Ω := fun j n => Fst j ∩ {ω | j ≤ n ∧ |S n ω - S j ω| < ε}
  have hcover : ∀ n, {ω | S n ω ∈ I} ⊆ ⋃ j, B j n := by
    intro n ω h
    have hex : ∃ j, S j ω ∈ I := ⟨n, h⟩
    have hj : S (Nat.find hex) ω ∈ I := Nat.find_spec hex
    have hjn : Nat.find hex ≤ n := Nat.find_min' hex h
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ⟨hj, ?_⟩, hjn, ?_⟩
    · simp only [Set.mem_iInter, mem_range, Set.mem_ofPred_eq, Set.mem_compl_iff]
      exact fun i hi => Nat.find_min hex hi
    · have h1 : S n ω ∈ I := h
      obtain ⟨h1a, h1b⟩ : a ≤ S n ω ∧ S n ω < a + ε := by rw [← Set.mem_Ico, ← hIdef]; exact h1
      obtain ⟨hja, hjb⟩ : a ≤ S (Nat.find hex) ω ∧ S (Nat.find hex) ω < a + ε := by
        rw [← Set.mem_Ico, ← hIdef]; exact hj
      rw [abs_sub_lt_iff]
      constructor <;> linarith
  have hDm : ∀ m, MeasurableSet {x : ℕ → ℝ | |W m x| < ε} := fun m =>
    measurableSet_lt (continuous_abs.measurable.comp (W_meas m)) measurable_const
  -- each row sums to `P(first entry at j) · A`
  have hrow : ∀ j, ∑' n, μ (B j n) = μ (Fst j) * A := by
    intro j
    have hzero : ∀ n, n < j → B j n = ∅ := fun n hn => by
      ext ω
      simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hjn
      omega
    have hsupp : Function.support (fun n => μ (B j n)) ⊆ Set.range (j + ·) := by
      intro n hn
      by_contra hr
      have hnj : n < j := by
        by_contra hge
        exact hr ⟨n - j, by simp only; omega⟩
      exact hn (by simp only [hzero n hnj, measure_empty])
    rw [← (add_right_injective j).tsum_eq hsupp]
    have hterm : ∀ m, μ (B j (j + m)) = μ (Fst j) * μ {ω | |S m ω| < ε} := by
      intro m
      have e : B j (j + m) = shift X j ⁻¹' {x | |W m x| < ε} ∩ Fst j := by
        ext ω
        simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
        rw [S_sub]
        constructor
        · rintro ⟨h1, -, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨h1, Nat.le_add_right j m, h2⟩
      have hi := (Indep_iff _ _ μ).1 (KnifeWindow.future_indep hXm hX j) _ _
        ((shift_future j) (hDm m)) (hFpast j)
      have hlaw : μ (shift X j ⁻¹' {x | |W m x| < ε}) = μ {ω | |S m ω| < ε} := by
        rw [shift_prob hXm hX hid j (hDm m)]
        congr 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        rw [S_eq]
      rw [e, hi, hlaw, mul_comm]
    simp_rw [hterm]
    exact ENNReal.tsum_mul_left
  calc ∑' n, μ {ω | S n ω ∈ I} ≤ ∑' n, ∑' j, μ (B j n) :=
        ENNReal.tsum_le_tsum fun n => (measure_mono (hcover n)).trans (measure_iUnion_le _)
    _ = ∑' j, ∑' n, μ (B j n) := ENNReal.tsum_comm
    _ = ∑' j, μ (Fst j) * A := by simp_rw [hrow]
    _ = (∑' j, μ (Fst j)) * A := ENNReal.tsum_mul_right
    _ ≤ 1 * A := by gcongr
    _ = A := one_mul A

/-- (ii) The counting lemma. -/
theorem count (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∑' n, μ {ω | |S n ω| < k * ε} ≤ 2 * k * ∑' m, μ {ω | |S m ω| < ε} := by
  set z : ℕ → ℝ := fun i => -(k * ε) + i * ε with hz
  have hcov : ∀ n, {ω | |S n ω| < k * ε} ⊆
      ⋃ i ∈ range (2 * k), {ω | S n ω ∈ Set.Ico (z i) (z i + ε)} := by
    intro n ω h
    have h' : |S n ω| < k * ε := h
    obtain ⟨hlo, hhi⟩ := abs_lt.1 h'
    have hx0 : 0 ≤ (S n ω + k * ε) / ε := div_nonneg (by linarith) hε.le
    refine Set.mem_iUnion₂.2 ⟨⌊(S n ω + k * ε) / ε⌋₊, ?_, ?_⟩
    · rw [mem_range]
      refine (Nat.floor_lt hx0).2 ?_
      rw [div_lt_iff₀ hε]
      push_cast
      linarith
    · simp only [Set.mem_ofPred_eq, Set.mem_Ico, hz]
      constructor
      · have := (le_div_iff₀ hε).1 (Nat.floor_le hx0)
        linarith
      · have := (div_lt_iff₀ hε).1 (Nat.lt_floor_add_one ((S n ω + k * ε) / ε))
        linarith
  calc ∑' n, μ {ω | |S n ω| < k * ε}
      ≤ ∑' n, ∑ i ∈ range (2 * k), μ {ω | S n ω ∈ Set.Ico (z i) (z i + ε)} :=
        ENNReal.tsum_le_tsum fun n => (measure_mono (hcov n)).trans (measure_biUnion_finset_le _ _)
    _ = ∑ i ∈ range (2 * k), ∑' n, μ {ω | S n ω ∈ Set.Ico (z i) (z i + ε)} :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ _i ∈ range (2 * k), ∑' m, μ {ω | |S m ω| < ε} :=
        sum_le_sum fun i _ => cell hXm hX hid (z i)
    _ = 2 * k * ∑' m, μ {ω | |S m ω| < ε} := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

end KnifeCount

end

#print axioms KnifeCount.cell
#print axioms KnifeCount.count
