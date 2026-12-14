import StationaryUnique

/-! Stage 618 (draft): stationary law, uniqueness and convergence in law for any i.i.d. random map whose backward
compositions contract (Letac's principle, general form).

Stages 612–615 did this for the one-period share map when every household contributes. The argument uses only
four facts about the map, so here it is stated once for a general map `T : A → Y → Y` on a complete metric space `Y`
(`Contracting T K C κ`):
  * a closed set `K` with `T a K ⊆ K` for every state `a`;
  * each `T a` is continuous on `K`;
  * backward compositions `Zb n ω = T (ω 0) ∘ … ∘ T (ω (n−1))` bring any two starts in `K` within `C κⁿ`, `κ < 1`.

(i)   `Zb_tendsto`, `Zlim_indep`, `Zlim_mem`, `Zlim_fixed`: the backward iterates converge on every path, to a limit
      in `K` that does not depend on the start and satisfies `Zlim ω = T (ω 0) (Zlim (shift ω))`.
(ii)  `stationary`: with i.i.d. states of law `ν`, `π = law (Zlim)` satisfies `π = (ν ⊗ π).map T`.
(iii) `unique`: any stationary law carried by `K` equals `π`.
(iv)  `converge`: the forward chain `X (n+1) ω x = T (ω n) (X n ω x)` from any start in `K` converges in law to `π`.

Stage 619 applies this to the D-period window map of the intermittent-contribution share chain (stage 616).
Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Filter

namespace LetacGeneral
open StationaryShares (shift)
open StationaryLaw (measurable_shift shift_preserves head_indep_shift)
open StationaryUnique (head_shift_law)

variable {A : Type*} {Y : Type*} [MetricSpace Y]

/-- Backward composition. -/
def Zb (T : A → Y → Y) : ℕ → (ℕ → A) → Y → Y
  | 0, _, x => x
  | n + 1, ω, x => T (ω 0) (Zb T n (shift ω) x)

/-- The map as a function of (state, point). -/
def Ψ (T : A → Y → Y) (p : A × Y) : Y := T p.1 p.2

/-- The contraction hypotheses. -/
structure Contracting (T : A → Y → Y) (K : Set Y) (C κ : ℝ) : Prop where
  closed : IsClosed K
  maps : ∀ a, ∀ y ∈ K, T a y ∈ K
  cont : ∀ a, ContinuousOn (T a) K
  κ0 : 0 ≤ κ
  κ1 : κ < 1
  close : ∀ n ω, ∀ x ∈ K, ∀ y ∈ K, dist (Zb T n ω x) (Zb T n ω y) ≤ C * κ ^ n

variable {T : A → Y → Y} {K : Set Y} {C κ : ℝ}

theorem Zb_mem (hc : Contracting T K C κ) {x : Y} (hx : x ∈ K) : ∀ n ω, Zb T n ω x ∈ K := by
  intro n
  induction n with
  | zero => intro ω; exact hx
  | succ n ih => intro ω; exact hc.maps _ _ (ih (shift ω))

omit [MetricSpace Y] in
/-- Backward composition, peeling off the last map. -/
theorem Zb_succ' (T : A → Y → Y) (n : ℕ) (ω : ℕ → A) (x : Y) :
    Zb T (n + 1) ω x = Zb T n ω (T (ω n) x) := by
  induction n generalizing ω with
  | zero => rfl
  | succ n ih => exact congrArg (T (ω 0)) (ih (shift ω))

theorem Zb_cauchy (hc : Contracting T K C κ) {x₀ : Y} (hx : x₀ ∈ K) (ω : ℕ → A) :
    CauchySeq fun n => Zb T n ω x₀ := by
  refine cauchySeq_of_le_geometric κ C hc.κ1 fun n => ?_
  rw [Zb_succ']
  exact hc.close n ω x₀ hx _ (hc.maps _ _ hx)

variable [CompleteSpace Y] [Nonempty Y]

/-- The backward limit. -/
def Zlim (T : A → Y → Y) (x₀ : Y) (ω : ℕ → A) : Y := limUnder atTop fun n => Zb T n ω x₀

/-- (i) Convergence on every path. -/
theorem Zb_tendsto (hc : Contracting T K C κ) {x₀ : Y} (hx : x₀ ∈ K) (ω : ℕ → A) :
    Tendsto (fun n => Zb T n ω x₀) atTop (𝓝 (Zlim T x₀ ω)) :=
  (Zb_cauchy hc hx ω).tendsto_limUnder

theorem Zlim_mem (hc : Contracting T K C κ) {x₀ : Y} (hx : x₀ ∈ K) (ω : ℕ → A) : Zlim T x₀ ω ∈ K :=
  hc.closed.mem_of_tendsto (Zb_tendsto hc hx ω) (Eventually.of_forall fun n => Zb_mem hc hx n ω)

/-- (i) The limit does not depend on the start. -/
theorem Zlim_indep (hc : Contracting T K C κ) {x y : Y} (hx : x ∈ K) (hy : y ∈ K) (ω : ℕ → A) :
    Zlim T x ω = Zlim T y ω := by
  have hgeo : Tendsto (fun n : ℕ => C * κ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc.κ0 hc.κ1).const_mul C
  have hd := (Zb_tendsto hc hx ω).dist (Zb_tendsto hc hy ω)
  have hle : dist (Zlim T x ω) (Zlim T y ω) ≤ 0 :=
    le_of_tendsto_of_tendsto' hd hgeo fun n => hc.close n ω x hx y hy
  exact dist_le_zero.1 hle

/-- (i) The limit is a fixed point of the backward step. -/
theorem Zlim_fixed (hc : Contracting T K C κ) {x₀ : Y} (hx : x₀ ∈ K) (ω : ℕ → A) :
    Zlim T x₀ ω = T (ω 0) (Zlim T x₀ (shift ω)) := by
  have h1 : Tendsto (fun n => Zb T (n + 1) ω x₀) atTop (𝓝 (Zlim T x₀ ω)) :=
    (Zb_tendsto hc hx ω).comp (tendsto_add_atTop_nat 1)
  have hin : Tendsto (fun n => Zb T n (shift ω) x₀) atTop (𝓝[K] (Zlim T x₀ (shift ω))) :=
    tendsto_nhdsWithin_iff.2
      ⟨Zb_tendsto hc hx (shift ω), Eventually.of_forall fun n => Zb_mem hc hx n (shift ω)⟩
  have h2 : Tendsto (fun n => Zb T (n + 1) ω x₀) atTop (𝓝 (T (ω 0) (Zlim T x₀ (shift ω)))) :=
    ((hc.cont (ω 0)) _ (Zlim_mem hc hx (shift ω))).tendsto.comp hin
  exact tendsto_nhds_unique h1 h2

variable [MeasurableSpace A] [MeasurableSpace Y] [BorelSpace Y]

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem Zb_measurable₂ (hT : Measurable (Ψ T)) :
    ∀ n, Measurable fun p : (ℕ → A) × Y => Zb T n p.1 p.2 := by
  intro n
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have : (fun p : (ℕ → A) × Y => Zb T (n + 1) p.1 p.2)
        = Ψ T ∘ fun p => (p.1 0, Zb T n (shift p.1) p.2) := rfl
    rw [this]
    exact hT.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk
      (ih.comp ((measurable_shift.comp measurable_fst).prodMk measurable_snd)))

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem Zb_measurable (hT : Measurable (Ψ T)) (x : Y) (n : ℕ) :
    Measurable fun ω : ℕ → A => Zb T n ω x :=
  (Zb_measurable₂ hT n).comp (measurable_id.prodMk measurable_const)

theorem Zlim_measurable (hc : Contracting T K C κ) (hT : Measurable (Ψ T)) {x₀ : Y} (hx : x₀ ∈ K) :
    Measurable (Zlim T x₀) :=
  measurable_of_tendsto_metrizable (fun n => Zb_measurable hT x₀ n)
    (tendsto_pi_nhds.2 fun ω => Zb_tendsto hc hx ω)

variable (ν : Measure A) [IsProbabilityMeasure ν]

local notation "μ∞" => Measure.infinitePi fun _ : ℕ => ν

/-- (ii) The law of the backward limit is stationary. -/
theorem stationary (hc : Contracting T K C κ) (hT : Measurable (Ψ T)) {x₀ : Y} (hx : x₀ ∈ K) :
    (μ∞).map (Zlim T x₀) = (ν.prod ((μ∞).map (Zlim T x₀))).map (Ψ T) := by
  have hZ := Zlim_measurable hc hT hx
  have hZs : Measurable (Zlim T x₀ ∘ shift) := hZ.comp measurable_shift
  have hm0 : Measurable fun ω : ℕ → A => ω 0 := measurable_pi_apply 0
  have hpair : Measurable fun ω : ℕ → A => (ω 0, (Zlim T x₀ ∘ shift) ω) := hm0.prodMk hZs
  have hfix : Zlim T x₀ = Ψ T ∘ fun ω : ℕ → A => (ω 0, (Zlim T x₀ ∘ shift) ω) :=
    funext fun ω => Zlim_fixed hc hx ω
  have hind : IndepFun (fun ω : ℕ → A => ω 0) (Zlim T x₀ ∘ shift) (μ∞) :=
    (head_indep_shift ν).comp measurable_id hZ
  have hlaw : (μ∞).map (Zlim T x₀ ∘ shift) = (μ∞).map (Zlim T x₀) := by
    rw [← Measure.map_map hZ measurable_shift, shift_preserves ν]
  calc (μ∞).map (Zlim T x₀)
      = (μ∞).map (Ψ T ∘ fun ω : ℕ → A => (ω 0, (Zlim T x₀ ∘ shift) ω)) := by
        conv_lhs => rw [hfix]
    _ = ((μ∞).map fun ω : ℕ → A => (ω 0, (Zlim T x₀ ∘ shift) ω)).map (Ψ T) :=
        (Measure.map_map hT hpair).symm
    _ = (((μ∞).map fun ω : ℕ → A => ω 0).prod ((μ∞).map (Zlim T x₀ ∘ shift))).map (Ψ T) := by
        rw [hind.map_prod_eq_prod_map_map hm0.aemeasurable hZs.aemeasurable]
    _ = (ν.prod ((μ∞).map (Zlim T x₀))).map (Ψ T) := by
        rw [Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0, hlaw]

/-- One-step averaging operator. -/
def P (T : A → Y → Y) (F : Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ := ∫⁻ a, F (T a y) ∂ν

/-- `n`-step backward average. -/
def gn (T : A → Y → Y) (n : ℕ) (F : Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ := ∫⁻ ω, F (Zb T n ω y) ∂(μ∞)

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem P_measurable (hT : Measurable (Ψ T)) {F : Y → ℝ≥0∞} (hF : Measurable F) :
    Measurable (P ν T F) := by
  have : Measurable fun p : Y × A => F (Ψ T (p.2, p.1)) :=
    hF.comp (hT.comp (measurable_snd.prodMk measurable_fst))
  exact this.lintegral_prod_right'

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem g_succ (hT : Measurable (Ψ T)) {F : Y → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (y : Y) :
    gn ν T (n + 1) F y = gn ν T n (P ν T F) y := by
  have hZ : Measurable fun ω : ℕ → A => Zb T n ω y := Zb_measurable hT y n
  have hG : Measurable fun q : A × (ℕ → A) => F (Ψ T (q.1, Zb T n q.2 y)) :=
    hF.comp (hT.comp (measurable_fst.prodMk (hZ.comp measurable_snd)))
  have hpair : Measurable fun ω : ℕ → A => (ω 0, shift ω) :=
    (measurable_pi_apply 0).prodMk measurable_shift
  unfold gn P
  calc ∫⁻ ω, F (Zb T (n + 1) ω y) ∂(μ∞)
      = ∫⁻ ω, (fun q : A × (ℕ → A) => F (Ψ T (q.1, Zb T n q.2 y))) (ω 0, shift ω) ∂(μ∞) := rfl
    _ = ∫⁻ q, F (Ψ T (q.1, Zb T n q.2 y)) ∂((μ∞).map fun ω : ℕ → A => (ω 0, shift ω)) :=
        (lintegral_map hG hpair).symm
    _ = ∫⁻ q, F (Ψ T (q.1, Zb T n q.2 y)) ∂(ν.prod (μ∞)) := by rw [head_shift_law ν]
    _ = ∫⁻ ω', ∫⁻ a, F (Ψ T (a, Zb T n ω' y)) ∂ν ∂(μ∞) :=
        lintegral_prod_symm _ hG.aemeasurable

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem stat_iter (hT : Measurable (Ψ T)) {π' : Measure Y} [IsProbabilityMeasure π']
    (hst : π' = (ν.prod π').map (Ψ T)) :
    ∀ n (F : Y → ℝ≥0∞), Measurable F → ∫⁻ y, gn ν T n F y ∂π' = ∫⁻ y, F y ∂π' := by
  intro n
  induction n with
  | zero =>
    intro F hF
    unfold gn
    simp [Zb, lintegral_const, measure_univ]
  | succ n ih =>
    intro F hF
    have hPF := P_measurable ν hT hF
    have h1 : ∫⁻ y, P ν T F y ∂π' = ∫⁻ y, F y ∂π' := by
      have hFΨ : Measurable fun q : A × Y => F (Ψ T q) := hF.comp hT
      calc ∫⁻ y, P ν T F y ∂π' = ∫⁻ q, F (Ψ T q) ∂(ν.prod π') := by
            unfold P
            exact (lintegral_prod_symm _ hFΨ.aemeasurable).symm
        _ = ∫⁻ z, F z ∂((ν.prod π').map (Ψ T)) := (lintegral_map hF hT).symm
        _ = ∫⁻ y, F y ∂π' := by rw [← hst]
    simp_rw [g_succ ν hT hF n]
    rw [ih _ hPF, h1]

/-- (iii) Uniqueness of the stationary law among laws carried by `K`. -/
theorem unique (hc : Contracting T K C κ) (hT : Measurable (Ψ T)) {x₀ : Y} (hx : x₀ ∈ K)
    {π' : Measure Y} [IsProbabilityMeasure π'] (hst : π' = (ν.prod π').map (Ψ T))
    (hsupp : ∀ᵐ y ∂π', y ∈ K) : π' = (μ∞).map (Zlim T x₀) := by
  have hZ : Measurable (Zlim T x₀) := Zlim_measurable hc hT hx
  have : IsProbabilityMeasure ((μ∞).map (Zlim T x₀)) := inferInstance
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  set F : Y → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hFdef
  have hF : Measurable F := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  set c : ℝ≥0∞ := ∫⁻ z, F z ∂((μ∞).map (Zlim T x₀)) with hc'
  have hcω : c = ∫⁻ ω, F (Zlim T x₀ ω) ∂(μ∞) := lintegral_map hF hZ
  have hbound : ∀ z, F z ≤ (nndist f 0 : ℝ≥0∞) := fun z =>
    ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f z)
  have hinner : ∀ y, y ∈ K → Tendsto (fun n => gn ν T n F y) atTop (𝓝 c) := by
    intro y hy
    rw [hcω]
    unfold gn
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
      (fun n => hF.comp (Zb_measurable hT y n)) (fun n => Eventually.of_forall fun ω => hbound _)
      (by simp [lintegral_const, measure_univ]) (Eventually.of_forall fun ω => ?_)
    have ht := Zb_tendsto hc hy ω
    rw [Zlim_indep hc hy hx ω] at ht
    exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp ht
  have houter : Tendsto (fun n => ∫⁻ y, gn ν T n F y ∂π') atTop (𝓝 (∫⁻ _y, c ∂π')) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
      (fun n => ?_) (fun n => Eventually.of_forall fun y => ?_)
      (by simp [lintegral_const, measure_univ]) (hsupp.mono fun y hy => hinner y hy)
    · exact (hF.comp (Zb_measurable₂ hT n)).lintegral_prod_left' (μ := μ∞)
    · unfold gn
      calc ∫⁻ ω, F (Zb T n ω y) ∂(μ∞) ≤ ∫⁻ _ω, (nndist f 0 : ℝ≥0∞) ∂(μ∞) :=
            lintegral_mono fun ω => hbound _
        _ = (nndist f 0 : ℝ≥0∞) := by simp [lintegral_const, measure_univ]
  have hconst : (fun n => ∫⁻ y, gn ν T n F y ∂π') = fun _ => ∫⁻ y, F y ∂π' :=
    funext fun n => stat_iter ν hT hst n F hF
  rw [hconst] at houter
  have := tendsto_nhds_unique tendsto_const_nhds houter
  simp only [lintegral_const, measure_univ, mul_one] at this
  exact this.trans hc'

/-! (iv) The forward chain. -/

/-- Forward chain: `X 0 ω x = x`, `X (n+1) ω x = X n (shift ω) (T (ω 0) x)`. -/
def X (T : A → Y → Y) : ℕ → (ℕ → A) → Y → Y
  | 0, _, x => x
  | n + 1, ω, x => X T n (shift ω) (T (ω 0) x)

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [MeasurableSpace A] [MeasurableSpace Y] [BorelSpace Y] in
/-- The forward chain applies the states in time order. -/
theorem X_succ' (n : ℕ) (ω : ℕ → A) (x : Y) : X T (n + 1) ω x = T (ω n) (X T n ω x) := by
  induction n generalizing ω x with
  | zero => rfl
  | succ n ih => exact ih (shift ω) (T (ω 0) x)

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem X_measurable₂ (hT : Measurable (Ψ T)) :
    ∀ n, Measurable fun p : (ℕ → A) × Y => X T n p.1 p.2 := by
  intro n
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have : (fun p : (ℕ → A) × Y => X T (n + 1) p.1 p.2)
        = (fun p : (ℕ → A) × Y => X T n p.1 p.2) ∘ fun p => (shift p.1, Ψ T (p.1 0, p.2)) := rfl
    rw [this]
    exact ih.comp ((measurable_shift.comp measurable_fst).prodMk
      (hT.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)))

/-- Forward average. -/
def hn (T : A → Y → Y) (n : ℕ) (F : Y → ℝ≥0∞) (x : Y) : ℝ≥0∞ := ∫⁻ ω, F (X T n ω x) ∂(μ∞)

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem h_succ (hT : Measurable (Ψ T)) {F : Y → ℝ≥0∞} (hF : Measurable F) (n : ℕ) (x : Y) :
    hn ν T (n + 1) F x = P ν T (hn ν T n F) x := by
  have hG : Measurable fun q : A × (ℕ → A) => F (X T n q.2 (Ψ T (q.1, x))) :=
    hF.comp ((X_measurable₂ hT n).comp (measurable_snd.prodMk
      (hT.comp (measurable_fst.prodMk measurable_const))))
  have hpair : Measurable fun ω : ℕ → A => (ω 0, shift ω) :=
    (measurable_pi_apply 0).prodMk measurable_shift
  unfold hn P
  calc ∫⁻ ω, F (X T (n + 1) ω x) ∂(μ∞)
      = ∫⁻ ω, (fun q : A × (ℕ → A) => F (X T n q.2 (Ψ T (q.1, x)))) (ω 0, shift ω) ∂(μ∞) := rfl
    _ = ∫⁻ q, F (X T n q.2 (Ψ T (q.1, x))) ∂((μ∞).map fun ω : ℕ → A => (ω 0, shift ω)) :=
        (lintegral_map hG hpair).symm
    _ = ∫⁻ q, F (X T n q.2 (Ψ T (q.1, x))) ∂(ν.prod (μ∞)) := by rw [head_shift_law ν]
    _ = ∫⁻ a, ∫⁻ ω', F (X T n ω' (Ψ T (a, x))) ∂(μ∞) ∂ν := lintegral_prod _ hG.aemeasurable

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem g_iter (hT : Measurable (Ψ T)) :
    ∀ n (F : Y → ℝ≥0∞), Measurable F → gn ν T n F = (P ν T)^[n] F := by
  intro n
  induction n with
  | zero =>
    intro F _
    funext y
    simp [gn, Zb, lintegral_const, measure_univ]
  | succ n ih =>
    intro F hF
    funext y
    rw [g_succ ν hT hF n y, ih _ (P_measurable ν hT hF), Function.iterate_succ_apply]

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
theorem h_iter (hT : Measurable (Ψ T)) :
    ∀ n (F : Y → ℝ≥0∞), Measurable F → hn ν T n F = (P ν T)^[n] F := by
  intro n
  induction n with
  | zero =>
    intro F _
    funext y
    simp [hn, X, lintegral_const, measure_univ]
  | succ n ih =>
    intro F hF
    funext y
    rw [h_succ ν hT hF n y, ih F hF, Function.iterate_succ_apply']

/-- (iv) Convergence in law from every start in `K`. -/
theorem converge (hc : Contracting T K C κ) (hT : Measurable (Ψ T)) {x₀ : Y} (hx₀ : x₀ ∈ K)
    {x : Y} (hx : x ∈ K) (f : Y →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, (f (X T n ω x) : ℝ≥0∞) ∂(μ∞)) atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂((μ∞).map (Zlim T x₀)))) := by
  set F : Y → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hFdef
  have hF : Measurable F := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have hZ : Measurable (Zlim T x₀) := Zlim_measurable hc hT hx₀
  have hseq : (fun n => ∫⁻ ω, F (X T n ω x) ∂(μ∞)) = fun n => gn ν T n F x :=
    funext fun n => by
      show hn ν T n F x = gn ν T n F x
      rw [h_iter ν hT n F hF, g_iter ν hT n F hF]
  rw [hseq, lintegral_map hF hZ]
  unfold gn
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
    (fun n => hF.comp (Zb_measurable hT x n))
    (fun n => Eventually.of_forall fun ω =>
      ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _))
    (by simp [lintegral_const, measure_univ]) (Eventually.of_forall fun ω => ?_)
  have ht := Zb_tendsto hc hx ω
  rw [Zlim_indep hc hx hx₀ ω] at ht
  exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp ht

end LetacGeneral

end

#print axioms LetacGeneral.Zlim_fixed
#print axioms LetacGeneral.stationary
#print axioms LetacGeneral.unique
#print axioms LetacGeneral.converge
