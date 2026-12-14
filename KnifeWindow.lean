import KnifeLevy
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Stage 617 (draft): arbitrarily small windows for incommensurate knife edges (the window half of Chung–Fuchs
for walks with finitely many moves).

Stage 603 showed that with incommensurate moves the knife-edge ratio never returns exactly to its start. Left OPEN
there: does it come back arbitrarily close? Yes, almost surely, given stage 594's return to a fixed window `[−c, c]`.

(i)   `small_sum`: with moves `p > 0` and `−q < 0` and `p/q` irrational (no `m p = n q` with `m > 0`), there are
      nonnegative combinations `m p − n q` that are nonzero and as small as we like (Dirichlet's approximation
      theorem, Mathlib `Real.exists_int_int_abs_mul_sub_le`).
(ii)  `approx`: hence every real `y` is within any `ε > 0` of some `m p − n q`, `m, n ∈ ℕ`: words of moves reach
      every target approximately.
(iii) `pigeon`, cells: cut `[−c, c]` into finitely many cells of width `δ/2`; a path that returns to `[−c, c]`
      infinitely often returns to one cell infinitely often. For each cell fix a word (`m` up-moves, then `n`
      down-moves) taking its left end to within `δ/2` of `0`.
(iv)  `window_return`: i.i.d. moves with both letters of positive probability. By 609's `levy_io` (Lévy's conditional
      Borel–Cantelli at fixed times), after infinitely many of the visits to the cell the word follows, and each such
      landing is within `δ` of `0`. So `|S_n| < δ` infinitely often, a.s., for every `δ > 0` (`ae_all_windows`).

With 603 and 609: for knife edges with finitely many moves, the ratio returns exactly (lattice moves) or
arbitrarily close (incommensurate moves) to its start, infinitely often, almost surely. Stage 594's window recurrence
enters as the hypothesis `hio`. The general Chung–Fuchs theorem (any move law with a mean) is not claimed.
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace KnifeWindow

/-! Deterministic part: words of moves reach every target approximately. -/

/-- (i) Small nonzero combinations. -/
theorem small_sum {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hinc : ∀ m n : ℕ, (m : ℝ) * p = n * q → m = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ m n : ℕ, (m : ℝ) * p - n * q ≠ 0 ∧ |(m : ℝ) * p - n * q| < ε := by
  set N : ℕ := ⌊q / ε⌋₊ + 1 with hN
  have hN0 : 0 < N := Nat.succ_pos _
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le (p / q) hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hhalf : 1 / ((N : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hξ : 0 < (k : ℝ) * (p / q) := mul_pos hkpos (div_pos hp hq)
  have hj0 : 0 ≤ j := by
    by_contra hneg
    push Not at hneg
    have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have := (abs_le.1 (hjk.trans hhalf)).2
    linarith
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0.le
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  push_cast at hjk hkpos
  have hrw : (m : ℝ) * p - n * q = q * ((m : ℝ) * (p / q) - n) := by field_simp
  refine ⟨m, n, fun h0 => ?_, ?_⟩
  · have hm := hinc m n (by linarith)
    rw [hm] at hkpos
    simp at hkpos
  · rw [hrw, abs_mul, abs_of_pos hq]
    have hNq : q / ε < (N : ℝ) := by
      rw [hN]; push_cast; exact Nat.lt_floor_add_one _
    calc q * |(m : ℝ) * (p / q) - n| ≤ q * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hjk hq.le
      _ < ε := by
        rw [mul_one_div, div_lt_iff₀ (by linarith)]
        rw [div_lt_iff₀ hε] at hNq
        nlinarith

/-- (ii) Every target is approximately reachable. -/
theorem approx {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hinc : ∀ m n : ℕ, (m : ℝ) * p = n * q → m = 0)
    (y : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ m n : ℕ, |(m : ℝ) * p - n * q - y| < ε := by
  obtain ⟨m0, n0, hd0, hdε⟩ := small_sum hp hq hinc hε
  set d := (m0 : ℝ) * p - n0 * q with hd
  rcases lt_or_gt_of_ne hd0 with hneg | hpos
  · -- a small negative step, plus up-moves
    set e := -d with he
    have he0 : 0 < e := by linarith
    have heε : e < ε := by rw [abs_of_neg hneg] at hdε; linarith
    obtain ⟨k, hk⟩ := exists_nat_ge (y / p)
    have hkp : y ≤ k * p := by rwa [div_le_iff₀ hp] at hk
    set N := ⌊(k * p - y) / e⌋₊ with hNdef
    have h1 : (N : ℝ) * e ≤ k * p - y := (le_div_iff₀ he0).1 (Nat.floor_le (div_nonneg (by linarith) he0.le))
    have h2 : k * p - y < ((N : ℝ) + 1) * e := (div_lt_iff₀ he0).1 (Nat.lt_floor_add_one _)
    refine ⟨N * m0 + k, N * n0, ?_⟩
    push_cast
    have : ((N : ℝ) * m0 + k) * p - N * n0 * q - y = (k * p - y) - N * e := by rw [he, hd]; ring
    rw [this, abs_lt]
    constructor <;> nlinarith
  · -- a small positive step, plus down-moves
    have hdε' : d < ε := by rw [abs_of_pos hpos] at hdε; exact hdε
    obtain ⟨k, hk⟩ := exists_nat_ge (-y / q)
    have hkq : 0 ≤ y + k * q := by rw [div_le_iff₀ hq] at hk; linarith
    set N := ⌊(y + k * q) / d⌋₊ with hNdef
    have h1 : (N : ℝ) * d ≤ y + k * q := (le_div_iff₀ hpos).1 (Nat.floor_le (div_nonneg hkq hpos.le))
    have h2 : y + k * q < ((N : ℝ) + 1) * d := (div_lt_iff₀ hpos).1 (Nat.lt_floor_add_one _)
    refine ⟨N * m0, N * n0 + k, ?_⟩
    push_cast
    have : (N : ℝ) * m0 * p - (N * n0 + k) * q - y = N * d - (y + k * q) := by rw [hd]; ring
    rw [this, abs_lt]
    constructor <;> nlinarith

/-- (iii) Finitely many cells: one of them is visited infinitely often. -/
theorem pigeon {J : ℕ} {P : ℕ → ℕ → Prop} (h : ∀ m, ∃ n, m ≤ n ∧ ∃ j, j ≤ J ∧ P j n) :
    ∃ j, ∀ m, ∃ n, m ≤ n ∧ P j n := by
  by_contra hno
  push Not at hno
  choose M hM using hno
  obtain ⟨n, hn, j, hjJ, hP⟩ := h (∑ i ∈ range (J + 1), M i)
  have hMj : M j ≤ ∑ i ∈ range (J + 1), M i :=
    single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  exact hM j n (hMj.trans hn) hP

/-! Probabilistic part: i.i.d. moves with values in a general type. -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] {X : ℕ → Ω → β}

/-- The past before time `n`. -/
def past (X : ℕ → Ω → β) (hXm : ∀ i, Measurable (X i)) : Filtration ℕ m0 where
  seq n := ⨆ j ∈ {j : ℕ | j < n}, MeasurableSpace.comap (X j) inferInstance
  mono' := fun _a _b hab => biSup_mono fun _j hj => lt_of_lt_of_le hj hab
  le' := fun _ => iSup₂_le fun j _ => (hXm j).comap_le

/-- The future from time `t`. -/
@[instance_reducible]
def future (X : ℕ → Ω → β) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ {j : ℕ | t ≤ j}, MeasurableSpace.comap (X j) inferInstance

/-- The walk with move sizes `f`. -/
def S (f : β → ℝ) (X : ℕ → Ω → β) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range n, f (X i ω)

/-- The next `L` moves from time `t` spell the word `w`. -/
def word (X : ℕ → Ω → β) (L : ℕ) (w : ℕ → β) (t : ℕ) : Set Ω :=
  ⋂ i ∈ range L, X (t + i) ⁻¹' {w i}

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass β] in
theorem future_indep (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ) (t : ℕ) :
    Indep (future X t) (past (m0 := m0) X hXm t) μ := by
  have hI := (iIndepFun_iff_iIndep (fun _ => (inferInstance : MeasurableSpace β)) X μ).1 hX
  exact indep_iSup_of_disjoint (fun j => (hXm j).comap_le) hI
    (Set.disjoint_left.2 fun j h1 h2 => absurd (show j < t from h2) (not_lt.2 (show t ≤ j from h1)))

omit [MeasurableSingletonClass β] in
theorem future_le (hXm : ∀ i, Measurable (X i)) (t : ℕ) : future X t ≤ m0 :=
  iSup₂_le fun j _ => (hXm j).comap_le

theorem word_future (L : ℕ) (w : ℕ → β) (t : ℕ) : MeasurableSet[future X t] (word X L w t) := by
  refine Finset.measurableSet_biInter (range L) fun i _ => ?_
  exact (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | t ≤ j}) => MeasurableSpace.comap (X j) inferInstance)
    (t + i) (Nat.le_add_right t i)) _ ⟨{w i}, measurableSet_singleton _, rfl⟩

theorem word_past (hXm : ∀ i, Measurable (X i)) (L : ℕ) (w : ℕ → β) (t : ℕ) :
    MeasurableSet[past (m0 := m0) X hXm (t + L)] (word X L w t) := by
  refine Finset.measurableSet_biInter (range L) fun i hi => ?_
  have hlt : t + i < t + L := by have := mem_range.1 hi; omega
  exact (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | j < t + L}) => MeasurableSpace.comap (X j) inferInstance)
    (t + i) hlt) _ ⟨{w i}, measurableSet_singleton _, rfl⟩

omit [MeasurableSingletonClass β] in
/-- The walk at time `t` is known at time `t`. -/
theorem S_past {f : β → ℝ} (hf : Measurable f) (hXm : ∀ i, Measurable (X i)) (t : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) : MeasurableSet[past (m0 := m0) X hXm t] {ω | S f X t ω ∈ A} := by
  have hmi : ∀ i ∈ range t, Measurable[past (m0 := m0) X hXm t] fun ω => f (X i ω) := fun i hi =>
    hf.comp (measurable_iff_comap_le.2
      (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | j < t}) => MeasurableSpace.comap (X j) inferInstance) i
        (mem_range.1 hi)))
  have hS : Measurable[past (m0 := m0) X hXm t] (S f X t) := Finset.measurable_sum (range t) hmi
  exact hS hA

omit [IsProbabilityMeasure μ] in
/-- A word has the same probability at every time. -/
theorem word_prob (hX : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (L : ℕ) (w : ℕ → β)
    (t : ℕ) : μ.real (word X L w t) = ∏ i ∈ range L, μ.real (X 0 ⁻¹' {w i}) := by
  have hIt := (iIndepFun_iff_iIndep (fun _ => (inferInstance : MeasurableSpace β)) (fun i => X (t + i)) μ).1
    (hX.precomp (add_right_injective t))
  have hm : μ (word X L w t) = ∏ i ∈ range L, μ (X (t + i) ⁻¹' {w i}) :=
    hIt.meas_biInter fun i _ => ⟨{w i}, measurableSet_singleton _, rfl⟩
  rw [measureReal_def, hm, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [measureReal_def, (hid (t + i)).measure_mem_eq (measurableSet_singleton _)]

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- Following the word adds its move sizes. -/
theorem S_word {f : β → ℝ} {L : ℕ} {w : ℕ → β} {t : ℕ} {ω : Ω} (hω : ω ∈ word X L w t) :
    S f X (t + L) ω = S f X t ω + ∑ i ∈ range L, f (w i) := by
  unfold S
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := Set.mem_iInter₂.1 hω i hi
  rw [show X (t + i) ω = w i by simpa using this]

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- `m` up-moves then `n` down-moves. -/
theorem word_sum (f : β → ℝ) (a b : β) (m n : ℕ) :
    ∑ i ∈ range (m + n), f (if i < m then a else b) = m * f a + n * f b := by
  rw [sum_range_add]
  have h1 : ∑ i ∈ range m, f (if i < m then a else b) = ∑ _i ∈ range m, f a :=
    sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]
  have h2 : ∑ i ∈ range n, f (if m + i < m then a else b) = ∑ _i ∈ range n, f b :=
    sum_congr rfl fun i _ => by rw [ite_eq_right (by omega)]
  rw [h1, h2, sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul]

/-- (iv) Arbitrarily small windows, almost surely. -/
theorem window_return {f : β → ℝ} (hf : Measurable f) (hXm : ∀ i, Measurable (X i)) (hX : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {a b : β} (ha : 0 < f a) (hb : f b < 0)
    (hpa : 0 < μ.real (X 0 ⁻¹' {a})) (hpb : 0 < μ.real (X 0 ⁻¹' {b}))
    (hinc : ∀ m n : ℕ, (m : ℝ) * f a = n * (-f b) → m = 0) {c : ℝ}
    (hio : ∀ᵐ ω ∂μ, ∀ m, ∃ n, m ≤ n ∧ |S f X n ω| ≤ c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∀ m, ∃ n, m ≤ n ∧ |S f X n ω| < δ := by
  set η := δ / 2 with hη
  have hη0 : 0 < η := by linarith
  set z : ℕ → ℝ := fun j => -c + j * η with hz
  have hq : 0 < -f b := by linarith
  -- (iii) a word for every cell
  have hw : ∀ j : ℕ, ∃ mn : ℕ × ℕ, |(mn.1 : ℝ) * f a - mn.2 * (-f b) - (-z j)| < η := fun j => by
    obtain ⟨m, n, h⟩ := approx ha hq hinc (-z j) hη0
    exact ⟨(m, n), h⟩
  choose mn hmn using hw
  -- for each cell: if visited infinitely often, then `|S| < δ` infinitely often
  have hcell : ∀ j : ℕ, ∀ᵐ ω ∂μ, (∀ m, ∃ n, m ≤ n ∧ S f X n ω ∈ Set.Ico (z j) (z j + η)) →
      ∀ m, ∃ n, m ≤ n ∧ |S f X n ω| < δ := by
    intro j
    set M := (mn j).1
    set N := (mn j).2
    have hjw : |(M : ℝ) * f a + N * f b + z j| < η := by
      have := hmn j
      have e : (M : ℝ) * f a - N * (-f b) - (-z j) = (M : ℝ) * f a + N * f b + z j := by ring
      rwa [e] at this
    have hclose : ∀ x, x ∈ Set.Ico (z j) (z j + η) → ∀ s, |s + z j| < η → |x + s| < δ := by
      intro x hx s hs
      have h1 : |x - z j| < η := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
      calc |x + s| = |(x - z j) + (s + z j)| := by ring_nf
        _ ≤ |x - z j| + |s + z j| := abs_add_le _ _
        _ < δ := by linarith
    by_cases hL0 : M + N = 0
    · have hM : (M : ℝ) = 0 := by exact_mod_cast (show M = 0 by omega)
      have hN : (N : ℝ) = 0 := by exact_mod_cast (show N = 0 by omega)
      refine Eventually.of_forall fun ω hvis m => ?_
      obtain ⟨n, hn, hv⟩ := hvis m
      refine ⟨n, hn, ?_⟩
      have := hclose _ hv 0 (by rw [hM, hN] at hjw; simpa using hjw)
      simpa using this
    have hL : 0 < M + N := Nat.pos_of_ne_zero hL0
    set w : ℕ → β := fun i => if i < M then a else b with hwdef
    have hwsum : ∑ i ∈ range (M + N), f (w i) = M * f a + N * f b := word_sum f a b M N
    have hpos : 0 < ∏ i ∈ range (M + N), μ.real (X 0 ⁻¹' {w i}) :=
      prod_pos fun i _ => by
        show 0 < μ.real (X 0 ⁻¹' {if i < M then a else b})
        split_ifs
        · exact hpa
        · exact hpb
    have hlev := KnifeLevy.levy_io (past X hXm) hL (V := fun t => {ω | S f X t ω ∈ Set.Ico (z j) (z j + η)})
      (E := word X (M + N) w) (mE := future X) (fun t => S_past hf hXm t measurableSet_Ico)
      (fun t => word_past hXm (M + N) w t) (fun t => word_future (M + N) w t)
      (fun t => future_le hXm t) (fun t => future_indep hXm hX t) hpos
      (fun t => word_prob hX hid (M + N) w t)
    filter_upwards [hlev] with ω hω
    intro hvis m
    obtain ⟨n, hn, hv, he⟩ := hω hvis m
    refine ⟨n + (M + N), by omega, ?_⟩
    rw [S_word he, hwsum]
    exact hclose _ hv _ hjw
  -- every return to `[−c, c]` lands in one of finitely many cells
  set J := ⌊(2 * c) / η⌋₊ with hJ
  filter_upwards [hio, ae_all_iff.2 hcell] with ω hω hall
  have hcells : ∀ m, ∃ n, m ≤ n ∧ ∃ j, j ≤ J ∧ S f X n ω ∈ Set.Ico (z j) (z j + η) := by
    intro m
    obtain ⟨n, hn, hc⟩ := hω m
    obtain ⟨hlo, hhi⟩ := abs_le.1 hc
    have hx0 : 0 ≤ (S f X n ω + c) / η := div_nonneg (by linarith) hη0.le
    refine ⟨n, hn, ⌊(S f X n ω + c) / η⌋₊, Nat.floor_mono ?_, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (by linarith) hη0.le
    · show -c + (⌊(S f X n ω + c) / η⌋₊ : ℝ) * η ≤ S f X n ω
      have := (le_div_iff₀ hη0).1 (Nat.floor_le hx0)
      linarith
    · show S f X n ω < -c + (⌊(S f X n ω + c) / η⌋₊ : ℝ) * η + η
      have := (div_lt_iff₀ hη0).1 (Nat.lt_floor_add_one ((S f X n ω + c) / η))
      linarith
  obtain ⟨j, hj⟩ := pigeon hcells
  exact hall j hj

/-- Every window, at once: `liminf |S_n| = 0`, almost surely. -/
theorem ae_all_windows {f : β → ℝ} (hf : Measurable f) (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {a b : β} (ha : 0 < f a) (hb : f b < 0)
    (hpa : 0 < μ.real (X 0 ⁻¹' {a})) (hpb : 0 < μ.real (X 0 ⁻¹' {b}))
    (hinc : ∀ m n : ℕ, (m : ℝ) * f a = n * (-f b) → m = 0) {c : ℝ}
    (hio : ∀ᵐ ω ∂μ, ∀ m, ∃ n, m ≤ n ∧ |S f X n ω| ≤ c) :
    ∀ᵐ ω ∂μ, ∀ δ : ℝ, 0 < δ → ∀ m, ∃ n, m ≤ n ∧ |S f X n ω| < δ := by
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ m, ∃ n, m ≤ n ∧ |S f X n ω| < 1 / ((k : ℝ) + 1) := fun k =>
    window_return hf hXm hX hid ha hb hpa hpb hinc hio (by positivity)
  filter_upwards [ae_all_iff.2 hk] with ω hω
  intro δ hδ m
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨n, hn, hs⟩ := hω k m
  exact ⟨n, hn, hs.trans hk⟩

end KnifeWindow

end

#print axioms KnifeWindow.small_sum
#print axioms KnifeWindow.approx
#print axioms KnifeWindow.window_return
#print axioms KnifeWindow.ae_all_windows
