import BirkhoffBounded

/-! Stage 625 (draft): stationary returns without ergodicity.

Stage 624 needs the return process to be ergodic. Here `T` is only measure-preserving on a finite measure.

(i)   `D_null`: for `a < b`, the set where Birkhoff sums of `φ − b` and of `a − φ` are both unbounded above is null.
      It is invariant; on it, Garsia's lemma (stage 624, finite measures) gives `∫_D (φ − b) ≥ 0` and
      `∫_D (a − φ) ≥ 0`, so `(a − b) μ D ≥ 0`.
(ii)  `converges`: for bounded measurable `φ`, `S n / n` converges almost surely (no ergodicity), to
      `lim φ x := limsup S n x / n`.
(iii) `lim_T`: the limit is invariant along convergent orbits; `integral_lim`: `∫ lim φ = ∫ φ` for every invariant
      finite measure (dominated convergence).
(iv)  `shares_nonergodic`: if a non-contributor `k` has a negative expected log-return gap against `h` on every
      invariant event of positive measure, `k` is driven out almost surely.
(v)   `shares_pos_prob`: if only the overall expected gap is negative, `k` is driven out with positive probability
      (on the event where the limiting gap is negative, which has positive measure).

Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Filter Finset

namespace BirkhoffNonErgodic
open BirkhoffBounded

variable {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω} {φ : Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem S_sub_const (ψ : Ω → ℝ) (b : ℝ) (n : ℕ) (x : Ω) :
    S T (fun y => ψ y - b) n x = S T ψ n x - n * b := by
  show ∑ k ∈ range n, (ψ (T^[k] x) - b) = ∑ k ∈ range n, ψ (T^[k] x) - n * b
  rw [sum_sub_distrib]; simp

omit [MeasurableSpace Ω] in
theorem S_const_sub (ψ : Ω → ℝ) (a : ℝ) (n : ℕ) (x : Ω) :
    S T (fun y => a - ψ y) n x = n * a - S T ψ n x := by
  show ∑ k ∈ range n, (a - ψ (T^[k] x)) = n * a - ∑ k ∈ range n, ψ (T^[k] x)
  rw [sum_sub_distrib]; simp

/-- Garsia on a finite invariant measure: if sums are unbounded above almost everywhere, `∫ ψ ≥ 0`. -/
theorem int_nonneg_of_unb {ν : Measure Ω} [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) {ψ : Ω → ℝ}
    (hψ : Measurable ψ) {C : ℝ} (hC : ∀ x, |ψ x| ≤ C) (hU : ∀ᵐ x ∂ν, x ∈ Unb T ψ) : 0 ≤ ∫ x, ψ x ∂ν := by
  set E : ℕ → Set Ω := fun n => {x | 0 < M T ψ n x}
  have hEm : ∀ n, MeasurableSet (E n) := fun n =>
    measurableSet_lt measurable_const (M_measurable hT.measurable hψ n)
  have hmono : Monotone E := monotone_nat_of_le_succ fun n x hx => by
    show 0 < max (M T ψ n x) (S T ψ (n + 1) x)
    exact hx.trans_le (le_max_left _ _)
  have hψi : Integrable ψ ν := intb hψ hC
  have hlim := tendsto_setIntegral_of_monotone hEm hmono hψi.integrableOn
  have hge : 0 ≤ ∫ x in ⋃ n, E n, ψ x ∂ν :=
    ge_of_tendsto hlim (Eventually.of_forall fun n => maximal hT hψ hC n)
  have hcov : ∀ᵐ x ∂ν, x ∈ ⋃ n, E n := hU.mono fun x hx => by
    obtain ⟨n, hn⟩ := hx 0
    exact Set.mem_iUnion.2 ⟨n, (by simpa using hn : (0 : ℝ) < S T ψ n x).trans_le (S_le_M n n le_rfl x)⟩
  have hae : (⋃ n, E n) =ᵐ[ν] (Set.univ : Set Ω) := ae_eq_univ.2 (ae_iff.1 hcov)
  rw [setIntegral_congr_set hae, Measure.restrict_univ] at hge
  exact hge

/-- The bad set for a pair `a < b`. -/
def D (T : Ω → Ω) (φ : Ω → ℝ) (a b : ℝ) : Set Ω := Unb T (fun y => φ y - b) ∩ Unb T (fun y => a - φ y)

/-- (i) The bad set is null. -/
theorem D_null {μ : Measure Ω} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) {a b : ℝ} (hab : a < b) : μ (D T φ a b) = 0 := by
  have h1m : Measurable fun y => φ y - b := hφ.sub measurable_const
  have h2m : Measurable fun y => a - φ y := measurable_const.sub hφ
  have h1C : ∀ x, |φ x - b| ≤ C + |b| := fun x => (abs_sub _ _).trans (add_le_add (hC x) le_rfl)
  have h2C : ∀ x, |a - φ x| ≤ |a| + C := fun x => (abs_sub _ _).trans (add_le_add le_rfl (hC x))
  have hDm : MeasurableSet (D T φ a b) :=
    (Unb_measurable hT.measurable h1m).inter (Unb_measurable hT.measurable h2m)
  have hinv : T ⁻¹' D T φ a b = D T φ a b := by
    show T ⁻¹' (Unb T _ ∩ Unb T _) = _
    rw [Set.preimage_inter, Unb_invariant h1C, Unb_invariant h2C]; rfl
  set ν := μ.restrict (D T φ a b)
  have hν : MeasurePreserving T ν ν := by
    have := hT.restrict_preimage hDm
    rwa [hinv] at this
  have hmem : ∀ᵐ x ∂ν, x ∈ D T φ a b := ae_restrict_mem hDm
  have i1 := int_nonneg_of_unb hν h1m h1C (hmem.mono fun x hx => hx.1)
  have i2 := int_nonneg_of_unb hν h2m h2C (hmem.mono fun x hx => hx.2)
  have hsum : ∫ x, (φ x - b) ∂ν + ∫ x, (a - φ x) ∂ν = ∫ _x, (a - b) ∂ν := by
    rw [← integral_add (intb h1m h1C) (intb h2m h2C)]
    congr 1; funext x; ring
  rw [integral_const, smul_eq_mul] at hsum
  have hr : ν.real Set.univ = μ.real (D T φ a b) := by
    simp [ν, Measure.real, Measure.restrict_apply MeasurableSet.univ]
  rw [hr] at hsum
  have hnn : 0 ≤ μ.real (D T φ a b) := measureReal_nonneg
  have hz : μ.real (D T φ a b) = 0 := by nlinarith
  rcases (ENNReal.toReal_eq_zero_iff _).1 hz with h | h
  · exact h
  · exact absurd h (measure_ne_top _ _)

omit [MeasurableSpace Ω] in
/-- Pointwise: outside every bad set, averages converge. -/
theorem conv_of_not_D {C : ℝ} (hC : ∀ x, |φ x| ≤ C) (x : Ω)
    (hx : ∀ a b : ℚ, a < b → x ∉ D T φ a b) :
    ∃ c, Tendsto (fun n : ℕ => S T φ n x / n) atTop (𝓝 c) := by
  set u : ℕ → ℝ := fun n => S T φ n x / n
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x)
  have hu : ∀ n, |u n| ≤ C := fun n => by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [u, h, hC0]
    · have hn : (0 : ℝ) < n := by exact_mod_cast h
      rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm]
      exact abs_S_le hC n x
  have hb1 : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨C, fun n => (abs_le.1 (hu n)).2⟩
  have hb2 : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_of ⟨-C, fun n => (abs_le.1 (hu n)).1⟩
  have hc1 : IsCoboundedUnder (· ≤ ·) atTop u := isCoboundedUnder_le_of_le atTop fun n => (abs_le.1 (hu n)).1
  have hc2 : IsCoboundedUnder (· ≥ ·) atTop u := isCoboundedUnder_ge_of_le atTop fun n => (abs_le.1 (hu n)).2
  have hle : liminf u atTop ≤ limsup u atTop := liminf_le_limsup hb1 hb2
  have heq : liminf u atTop = limsup u atTop := by
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
    obtain ⟨b, hb1', hb2'⟩ := exists_rat_btwn ha2
    obtain ⟨a', ha1', ha2'⟩ := exists_between ha1
    obtain ⟨b', hb1'', hb2''⟩ := exists_between hb2'
    have hab : a < b := by exact_mod_cast hb1'
    have flo : ∃ᶠ n in atTop, u n < a' := frequently_lt_of_liminf_lt hc2 ha1'
    have fhi : ∃ᶠ n in atTop, b' < u n := frequently_lt_of_lt_limsup hc1 hb2''
    refine hx a b hab ⟨fun R => ?_, fun R => ?_⟩
    · obtain ⟨n, hn, hN⟩ := (fhi.and_eventually (eventually_gt_atTop ⌈(R : ℝ) / (b' - b)⌉₊)).exists
      refine ⟨n, ?_⟩
      have hd : (0 : ℝ) < b' - b := by linarith
      have hn0 : (0 : ℝ) < n := by
        have : (0 : ℕ) < n := lt_of_le_of_lt (Nat.zero_le _) hN
        exact_mod_cast this
      have hS : (n : ℝ) * b' < S T φ n x := by
        have := hn; simp only [u] at this; rwa [lt_div_iff₀ hn0, mul_comm] at this
      have hRn : (R : ℝ) / (b' - b) < n :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hN)
      rw [div_lt_iff₀ hd] at hRn
      rw [S_sub_const]
      nlinarith
    · obtain ⟨n, hn, hN⟩ := (flo.and_eventually (eventually_gt_atTop ⌈(R : ℝ) / (a - a')⌉₊)).exists
      refine ⟨n, ?_⟩
      have hd : (0 : ℝ) < a - a' := by linarith
      have hn0 : (0 : ℝ) < n := by
        have : (0 : ℕ) < n := lt_of_le_of_lt (Nat.zero_le _) hN
        exact_mod_cast this
      have hS : S T φ n x < (n : ℝ) * a' := by
        have := hn; simp only [u] at this; rwa [div_lt_iff₀ hn0, mul_comm] at this
      have hRn : (R : ℝ) / (a - a') < n :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hN)
      rw [div_lt_iff₀ hd] at hRn
      rw [S_const_sub]
      nlinarith
  exact ⟨limsup u atTop, tendsto_of_liminf_eq_limsup heq rfl hb1 hb2⟩

/-- (ii) Birkhoff averages converge almost surely, without ergodicity. -/
theorem converges {μ : Measure Ω} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) : ∀ᵐ x ∂μ, ∃ c, Tendsto (fun n : ℕ => S T φ n x / n) atTop (𝓝 c) := by
  have hall : ∀ᵐ x ∂μ, ∀ p : ℚ × ℚ, p.1 < p.2 → x ∉ D T φ p.1 p.2 := by
    refine ae_all_iff.2 fun p => ?_
    by_cases hp : p.1 < p.2
    · have h0 := D_null hT hφ hC (show (p.1 : ℝ) < p.2 by exact_mod_cast hp)
      exact (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx _ => hx
    · exact Eventually.of_forall fun x h => absurd h hp
  filter_upwards [hall] with x hx
  exact conv_of_not_D hC x fun a b hab => hx (a, b) hab

/-- The limit of the averages (defined everywhere as a limsup). -/
def lim (T : Ω → Ω) (φ : Ω → ℝ) (x : Ω) : ℝ := limsup (fun n : ℕ => S T φ n x / n) atTop

theorem lim_measurable (hT : Measurable T) (hφ : Measurable φ) : Measurable (lim T φ) :=
  Measurable.limsup fun n => (S_measurable hT hφ n).div_const _

theorem converges_lim {μ : Measure Ω} [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => S T φ n x / n) atTop (𝓝 (lim T φ x)) := by
  filter_upwards [converges hT hφ hC] with x ⟨c, hc⟩
  rwa [show lim T φ x = c from hc.limsup_eq]

omit [MeasurableSpace Ω] in
/-- (iii) The limit is invariant along convergent orbits. -/
theorem lim_T {x : Ω} {l : ℝ} (hx : Tendsto (fun n : ℕ => S T φ n x / n) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => S T φ n (T x) / n) atTop (𝓝 l) := by
  set u : ℕ → ℝ := fun n => S T φ n x / n
  have hshift : Tendsto (fun n : ℕ => u (n + 1)) atTop (𝓝 l) := (tendsto_add_atTop_iff_nat 1).2 hx
  have hcorr : Tendsto (fun n : ℕ => (u (n + 1) - φ x) * (1 / (n : ℝ))) atTop (𝓝 ((l - φ x) * 0)) :=
    (hshift.sub tendsto_const_nhds).mul tendsto_one_div_atTop_nhds_zero_nat
  rw [mul_zero] at hcorr
  have hsum := hshift.add hcorr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [u]
  have e : S T φ (n + 1) x = φ x + S T φ n (T x) := birkhoffSum_succ_apply' T φ n x
  rw [e]; push_cast
  field_simp
  ring

omit [MeasurableSpace Ω] in
theorem lim_T_eq {x : Ω} {l : ℝ} (hx : Tendsto (fun n : ℕ => S T φ n x / n) atTop (𝓝 l)) :
    lim T φ (T x) = lim T φ x := by
  unfold lim
  rw [(lim_T hx).limsup_eq, hx.limsup_eq]

/-- `∫ S n = n ∫ φ` under an invariant finite measure. -/
theorem integral_S {ν : Measure Ω} [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ x, |φ x| ≤ C) : ∀ n : ℕ, ∫ x, S T φ n x ∂ν = n * ∫ x, φ x ∂ν := by
  intro n
  induction n with
  | zero => simp [S, birkhoffSum_zero_apply]
  | succ n ih =>
    have hSm := S_measurable hT.measurable hφ n
    have hSi : Integrable (fun x => S T φ n (T x)) ν :=
      intb (hSm.comp hT.measurable) fun x => abs_S_le hC n (T x)
    calc ∫ x, S T φ (n + 1) x ∂ν = ∫ x, (φ x + S T φ n (T x)) ∂ν := by
          congr 1; funext x; exact birkhoffSum_succ_apply' T φ n x
      _ = ∫ x, φ x ∂ν + ∫ x, S T φ n (T x) ∂ν := integral_add (intb hφ hC) hSi
      _ = ∫ x, φ x ∂ν + ∫ x, S T φ n x ∂ν := by rw [integral_comp_T hT hSm]
      _ = (n + 1 : ℕ) * ∫ x, φ x ∂ν := by rw [ih]; push_cast; ring

/-- (iii) `∫ lim φ = ∫ φ` under any invariant finite measure. -/
theorem integral_lim {ν : Measure Ω} [IsFiniteMeasure ν] (hT : MeasurePreserving T ν ν) (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ x, |φ x| ≤ C) : ∫ x, lim T φ x ∂ν = ∫ x, φ x ∂ν := by
  have hC0 : ∀ x, 0 ≤ C := fun x => (abs_nonneg _).trans (hC x)
  have hdom := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ => C)
    (F := fun (n : ℕ) x => S T φ n x / n) (f := lim T φ)
    (fun n => ((S_measurable hT.measurable hφ n).div_const _).aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h, hC0 x]
      · have hn : (0 : ℝ) < n := by exact_mod_cast h
        rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm]
        exact abs_S_le hC n x)
    (converges_lim hT hφ hC)
  have hconst : Tendsto (fun n : ℕ => ∫ x, S T φ n x / n ∂ν) atTop (𝓝 (∫ x, φ x ∂ν)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [integral_div, integral_S hT hφ hC n]
    field_simp
  exact tendsto_nhds_unique hdom hconst

/-! (iv)–(v) Shares. -/

section Shares
open PathwiseShares

variable {H : Type*} [Fintype H] [Nonempty H] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [MeasurableSpace Ω] [Fintype H] [Nonempty H] in
/-- The gap along an orbit is the Birkhoff sum of the log-return difference. -/
theorem gap_eq (G : Ω → H → ℝ) (h k : H) (ω : Ω) (n : ℕ) :
    gap (fun t => G (T^[t] ω)) h k n
      = S T (fun ω => Real.log (G ω k) - Real.log (G ω h)) n ω := rfl

omit [MeasurableSpace Ω] [Fintype H] [Nonempty H] in
theorem log_bound {G : Ω → H → ℝ} {gmin Gmax : ℝ} (hgmin : 0 < gmin)
    (hGb : ∀ ω h, gmin ≤ G ω h ∧ G ω h ≤ Gmax) (h k : H) :
    ∀ ω, |Real.log (G ω k) - Real.log (G ω h)| ≤ 2 * (|Real.log gmin| + |Real.log Gmax|) := by
  intro ω
  have hl : ∀ j, |Real.log (G ω j)| ≤ |Real.log gmin| + |Real.log Gmax| := fun j => by
    have hp : 0 < G ω j := hgmin.trans_le (hGb ω j).1
    have h1 := Real.log_le_log hgmin (hGb ω j).1
    have h2 := Real.log_le_log hp (hGb ω j).2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log gmin), le_abs_self (Real.log Gmax),
      abs_nonneg (Real.log gmin), abs_nonneg (Real.log Gmax)]
  exact (abs_sub _ _).trans (by linarith [hl k, hl h])

/-- (iv) Non-ergodic stationary returns: a negative expected gap on every invariant event of positive measure
drives the non-contributor out almost surely. -/
theorem shares_nonergodic (hT : MeasurePreserving T μ μ) {G : Ω → H → ℝ}
    (hG : ∀ h, Measurable fun ω => G ω h) {gmin Gmax : ℝ} (hgmin : 0 < gmin)
    (hGb : ∀ ω h, gmin ≤ G ω h ∧ G ω h ≤ Gmax) {E : Ω → ℕ → H → ℝ} (hE : ∀ ω t h, 0 ≤ E ω t h)
    {x0 : H → ℝ} (hx0 : ∀ h, 0 < x0 h) {h k : H} (hek : ∀ ω t, E ω t k = 0)
    (hgap : ∀ A : Set Ω, MeasurableSet A → T ⁻¹' A =ᵐ[μ] A → 0 < μ A →
      ∫ ω in A, (Real.log (G ω k) - Real.log (G ω h)) ∂μ < 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => xs x0 (fun t => G (T^[t] ω)) (E ω) n k / xs x0 (fun t => G (T^[t] ω)) (E ω) n h)
      atTop (𝓝 0) := by
  set F : Ω → ℝ := fun ω => Real.log (G ω k) - Real.log (G ω h)
  have hpos : ∀ ω j, 0 < G ω j := fun ω j => hgmin.trans_le (hGb ω j).1
  have hF : Measurable F := ((hG k).log).sub ((hG h).log)
  have hCF := log_bound hgmin hGb h k
  have hconv := converges_lim hT hF hCF
  set A : Set Ω := {ω | 0 ≤ lim T F ω}
  have hAm : MeasurableSet A := measurableSet_le measurable_const (lim_measurable hT.measurable hF)
  have hinv : T ⁻¹' A =ᵐ[μ] A := by
    filter_upwards [hconv] with ω hω
    show (0 ≤ lim T F (T ω)) = (0 ≤ lim T F ω)
    rw [lim_T_eq hω]
  have hA0 : μ A = 0 := by
    by_contra hne
    have hlt := hgap A hAm hinv (pos_iff_ne_zero.2 hne)
    have hν : MeasurePreserving T (μ.restrict A) (μ.restrict A) := by
      have := hT.restrict_preimage hAm
      rwa [Measure.restrict_congr_set hinv] at this
    have heq := integral_lim hν hF hCF
    have hnn : 0 ≤ ∫ ω in A, lim T F ω ∂μ := setIntegral_nonneg hAm fun ω hω => hω
    linarith
  filter_upwards [hconv, measure_eq_zero_iff_ae_notMem.1 hA0] with ω hω hωA
  have hneg : lim T F ω < 0 := by simpa [A] using hωA
  exact ratio_zero hx0 (fun t j => hpos _ j) (hE ω) (hek ω) (gap_of_avg hneg (hω.congr fun n => rfl))

/-- (v) If only the overall expected gap is negative, the non-contributor is driven out with positive
probability. -/
theorem shares_pos_prob (hT : MeasurePreserving T μ μ) {G : Ω → H → ℝ}
    (hG : ∀ h, Measurable fun ω => G ω h) {gmin Gmax : ℝ} (hgmin : 0 < gmin)
    (hGb : ∀ ω h, gmin ≤ G ω h ∧ G ω h ≤ Gmax) {E : Ω → ℕ → H → ℝ} (hE : ∀ ω t h, 0 ≤ E ω t h)
    {x0 : H → ℝ} (hx0 : ∀ h, 0 < x0 h) {h k : H} (hek : ∀ ω t, E ω t k = 0)
    (hgap : ∫ ω, (Real.log (G ω k) - Real.log (G ω h)) ∂μ < 0) :
    0 < μ {ω | Tendsto (fun n => xs x0 (fun t => G (T^[t] ω)) (E ω) n k
      / xs x0 (fun t => G (T^[t] ω)) (E ω) n h) atTop (𝓝 0)} := by
  set F : Ω → ℝ := fun ω => Real.log (G ω k) - Real.log (G ω h)
  have hpos : ∀ ω j, 0 < G ω j := fun ω j => hgmin.trans_le (hGb ω j).1
  have hF : Measurable F := ((hG k).log).sub ((hG h).log)
  have hCF := log_bound hgmin hGb h k
  have hconv := converges_lim hT hF hCF
  have hB : 0 < μ {ω | lim T F ω < 0} := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have hnn : 0 ≤ ∫ ω, lim T F ω ∂μ :=
      integral_nonneg_of_ae ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun ω hω => by
        simpa using hω)
    have := integral_lim hT hF hCF
    linarith
  refine hB.trans_le (measure_mono_ae ?_)
  filter_upwards [hconv] with ω hω hneg
  exact ratio_zero hx0 (fun t j => hpos _ j) (hE ω) (hek ω) (gap_of_avg hneg (hω.congr fun n => rfl))

end Shares

end BirkhoffNonErgodic

end

#print axioms BirkhoffNonErgodic.converges
#print axioms BirkhoffNonErgodic.integral_lim
#print axioms BirkhoffNonErgodic.shares_nonergodic
#print axioms BirkhoffNonErgodic.shares_pos_prob
