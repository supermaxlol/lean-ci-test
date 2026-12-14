import GapStationary
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.Ergodic.Conservative

/-! Stage 622 (draft): share dynamics in a stationary, dependent environment (Loynes–Brandt construction).

Stages 618–621 need windows drawn i.i.d. Here windows form a two-sided sequence `ω : ℤ → B` whose law `μ` is only
stationary: shifting time does not change it. Windows may depend on each other in any way.

Abstract part (any random map `T`, closed `K`, uniform a.s. merging):
(i)   `pst ω k = ω (−(k+1))` is the past read backwards; `Zp ω = lim Zb n (pst ω)` is the backward limit from the
      infinite past (`Zl` of stage 620).
(ii)  `Xf_eq`: the forward chain started at time `0` and run `n` windows equals the backward composition over the
      past of the time-shifted path. With stationarity the two have the same law (`law_eq`).
(iii) `converge`: from every start in `K`, the forward chain converges in law to `law (Zp)`.
(iv)  `Zp_shift`: `Zp (θ ω) = T (ω 0) (Zp ω)` almost surely, a stationary solution driven by the environment.
(v)   `unique`: any other solution `Z'` with values in `K`, `Z' (θ ω) = T (ω 0) (Z' ω)` a.s., equals `Zp` a.s.
      (needs merging uniform over starts in `K`).

Share part:
(vi)  `shares`: with the bounds of stage 621 in every window, convergence in law, the stationary solution and its
      uniqueness hold whenever almost every path has infinitely many good windows in the past.
(vii) `ergodic_full`: that hypothesis holds when the backward shift is ergodic and good windows have positive
      probability (Poincaré recurrence plus ergodicity).

Status: PROVED ON PAPER, Lean draft not yet compiled. No ergodic theorem for averages is used. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Filter

namespace EnvStationary
open StationaryShares (shift)
open LetacGeneral (Zb Ψ Zb_measurable)
open LetacAe (AeContracting Zl Zl_tendsto Zb_tendsto Zl_mem Zl_fixed Zl_measurable Zb_mem)

variable {A : Type*} {Y : Type*} [MetricSpace Y]

/-- Time shift forward. -/
def θ (ω : ℤ → A) : ℤ → A := fun k => ω (k + 1)

/-- Time shift backward. -/
def θ' (ω : ℤ → A) : ℤ → A := fun k => ω (k - 1)

/-- Shift forward by `n`. -/
def θn (n : ℕ) (ω : ℤ → A) : ℤ → A := fun k => ω (k + n)

/-- The past, read backwards from time `−1`. -/
def pst (ω : ℤ → A) : ℕ → A := fun k => ω (-((k : ℤ) + 1))

/-- The forward chain over windows `ω 0, ω 1, …`. -/
def Xf (T : A → Y → Y) : ℕ → (ℤ → A) → Y → Y
  | 0, _, x => x
  | n + 1, ω, x => T (ω n) (Xf T n ω x)

theorem θθ' (ω : ℤ → A) : θ (θ' ω) = ω := funext fun k => by simp [θ, θ']

theorem θ'θ (ω : ℤ → A) : θ' (θ ω) = ω := funext fun k => by simp [θ, θ']

theorem pst_shift (n : ℕ) (ω : ℤ → A) : shift (pst (θn (n + 1) ω)) = pst (θn n ω) := by
  funext k
  simp only [shift, pst, θn]
  congr 1
  push_cast
  ring

theorem pst_head (n : ℕ) (ω : ℤ → A) : pst (θn (n + 1) ω) 0 = ω n := by
  simp only [pst, θn]
  congr 1
  push_cast
  ring

theorem pst_θ (ω : ℤ → A) : pst (θ ω) 0 = ω 0 ∧ shift (pst (θ ω)) = pst ω := by
  refine ⟨by simp [pst, θ], funext fun k => ?_⟩
  simp only [shift, pst, θ]
  congr 1

omit [MetricSpace Y] in
/-- (ii) The forward chain is the backward composition over the past of the shifted path. -/
theorem Xf_eq (T : A → Y → Y) (x : Y) : ∀ n ω, Xf T n ω x = Zb T n (pst (θn n ω)) x := by
  intro n
  induction n with
  | zero => intro ω; rfl
  | succ n ih =>
    intro ω
    show T (ω n) (Xf T n ω x) = T (pst (θn (n + 1) ω) 0) (Zb T n (shift (pst (θn (n + 1) ω))) x)
    rw [pst_head, pst_shift, ih]

theorem θn_succ (n : ℕ) (ω : ℤ → A) : θn (n + 1) ω = θ (θn n ω) := funext fun k => by
  simp only [θn, θ]
  congr 1
  push_cast
  ring

variable {T : A → Y → Y} {K : Set Y} {Ω₀ : Set (ℕ → A)}

/-- Merging uniform over starts in `K`. -/
def UMerge (T : A → Y → Y) (K : Set Y) (Ω₀ : Set (ℕ → A)) : Prop :=
  ∀ ω ∈ Ω₀, ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, ∀ y ∈ K, dist (Zb T n ω x) (Zb T n ω y) < δ

/-- (i) The backward limit from the infinite past. -/
def Zp [Nonempty Y] (T : A → Y → Y) (Ω₀ : Set (ℕ → A)) (x₀ : Y) (ω : ℤ → A) : Y := Zl T Ω₀ x₀ (pst ω)

variable [CompleteSpace Y] [Nonempty Y]

variable [MeasurableSpace A] (μ : Measure (ℤ → A)) [IsProbabilityMeasure μ]

theorem measurable_pst : Measurable (pst : (ℤ → A) → ℕ → A) :=
  measurable_pi_iff.2 fun _k => measurable_pi_apply _

theorem measurable_θ : Measurable (θ : (ℤ → A) → ℤ → A) :=
  measurable_pi_iff.2 fun _k => measurable_pi_apply _

theorem measurable_θ' : Measurable (θ' : (ℤ → A) → ℤ → A) :=
  measurable_pi_iff.2 fun _k => measurable_pi_apply _

omit [IsProbabilityMeasure μ] in
theorem θ'_preserves (hθ : MeasurePreserving θ μ μ) : MeasurePreserving θ' μ μ := by
  refine ⟨measurable_θ', ?_⟩
  conv_lhs => rw [← hθ.map_eq]
  rw [Measure.map_map measurable_θ' measurable_θ]
  have : (θ' ∘ θ : (ℤ → A) → ℤ → A) = id := funext θ'θ
  rw [this, Measure.map_id]

omit [IsProbabilityMeasure μ] in
theorem θn_preserves (hθ : MeasurePreserving θ μ μ) : ∀ n, MeasurePreserving (θn n) μ μ := by
  intro n
  induction n with
  | zero =>
    have : (θn 0 : (ℤ → A) → ℤ → A) = id := funext fun ω => funext fun k => by simp [θn]
    rw [this]; exact MeasurePreserving.id μ
  | succ n ih =>
    have : (θn (n + 1) : (ℤ → A) → ℤ → A) = θ ∘ θn n := funext fun ω => θn_succ n ω
    rw [this]; exact hθ.comp ih

variable [MeasurableSpace Y] [BorelSpace Y]

omit [IsProbabilityMeasure μ] [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [BorelSpace Y] in
/-- (ii) Forward chain and backward composition have the same law. -/
theorem law_eq (hθ : MeasurePreserving θ μ μ) (hT : Measurable (Ψ T)) (x : Y) (n : ℕ) {F : Y → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ ω, F (Xf T n ω x) ∂μ = ∫⁻ ω, F (Zb T n (pst ω) x) ∂μ := by
  simp_rw [Xf_eq T x n]
  exact (θn_preserves μ hθ n).lintegral_comp (f := fun ω => F (Zb T n (pst ω) x))
    (hF.comp ((Zb_measurable hT x n).comp measurable_pst))

/-- (iii) Convergence in law from every start in `K`. -/
theorem converge (hc : AeContracting T K Ω₀) (hΩ : MeasurableSet Ω₀) (hθ : MeasurePreserving θ μ μ)
    (hfull : ∀ᵐ ω ∂μ, pst ω ∈ Ω₀) (hT : Measurable (Ψ T)) {x₀ : Y} (hx₀ : x₀ ∈ K) {x : Y} (hx : x ∈ K)
    (f : Y →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, (f (Xf T n ω x) : ℝ≥0∞) ∂μ) atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂(μ.map (Zp T Ω₀ x₀)))) := by
  set F : Y → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hFdef
  have hF : Measurable F := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have hZ : Measurable (Zp T Ω₀ x₀) := (Zl_measurable hc hΩ hT hx₀).comp measurable_pst
  have hseq : (fun n => ∫⁻ ω, F (Xf T n ω x) ∂μ) = fun n => ∫⁻ ω, F (Zb T n (pst ω) x) ∂μ :=
    funext fun n => law_eq μ hθ hT x n hF
  rw [hseq, lintegral_map hF hZ]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
    (fun n => hF.comp ((Zb_measurable hT x n).comp measurable_pst))
    (fun n => Eventually.of_forall fun ω =>
      ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _))
    (by simp [lintegral_const, measure_univ]) (hfull.mono fun ω hω => ?_)
  exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp (Zb_tendsto hc hx₀ hx hω)

omit [IsProbabilityMeasure μ] [MeasurableSpace Y] [BorelSpace Y] in
/-- (iv) The backward limit is a stationary solution driven by the environment. -/
theorem Zp_shift (hc : AeContracting T K Ω₀) (hθ : MeasurePreserving θ μ μ)
    (hfull : ∀ᵐ ω ∂μ, pst ω ∈ Ω₀) {x₀ : Y} (hx₀ : x₀ ∈ K) :
    ∀ᵐ ω ∂μ, Zp T Ω₀ x₀ (θ ω) = T (ω 0) (Zp T Ω₀ x₀ ω) := by
  have h2 : ∀ᵐ ω ∂μ, pst (θ ω) ∈ Ω₀ := hθ.quasiMeasurePreserving.ae hfull
  filter_upwards [h2] with ω hω
  obtain ⟨h0, hs⟩ := pst_θ ω
  unfold Zp
  rw [Zl_fixed hc hx₀ hω, h0, hs]

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] in
omit [IsProbabilityMeasure μ] in
/-- One step back: `Z' ω = T (ω (−1)) (Z' (θ' ω))`. -/
theorem back_step {Z' : (ℤ → A) → Y} (hθ : MeasurePreserving θ μ μ)
    (hZ' : ∀ᵐ ω ∂μ, Z' (θ ω) = T (ω 0) (Z' ω)) : ∀ᵐ ω ∂μ, Z' ω = T (ω (-1)) (Z' (θ' ω)) := by
  filter_upwards [(θ'_preserves μ hθ).quasiMeasurePreserving.ae hZ'] with ω hω
  rw [θθ'] at hω
  rw [hω]
  rfl

omit [MetricSpace Y] [CompleteSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] [IsProbabilityMeasure μ] in
/-- Unrolling a solution over the past. -/
theorem unroll {Z' : (ℤ → A) → Y} (hθ : MeasurePreserving θ μ μ)
    (hZ' : ∀ᵐ ω ∂μ, Z' (θ ω) = T (ω 0) (Z' ω)) :
    ∀ n, ∀ᵐ ω ∂μ, Z' ω = Zb T n (pst ω) (Z' ((θ')^[n] ω)) := by
  have hθ' := θ'_preserves μ hθ
  intro n
  induction n with
  | zero => exact Eventually.of_forall fun ω => rfl
  | succ n ih =>
    filter_upwards [back_step μ hθ hZ', hθ'.quasiMeasurePreserving.ae ih] with ω h1 h2
    have e0 : pst ω 0 = ω (-1) := by simp [pst]
    have e1 : shift (pst ω) = pst (θ' ω) := funext fun k => by
      simp only [shift, pst, θ']
      congr 1
    show Z' ω = T (pst ω 0) (Zb T n (shift (pst ω)) (Z' ((θ')^[n + 1] ω)))
    rw [e0, e1, Function.iterate_succ_apply, ← h2, ← h1]

omit [MeasurableSpace Y] [BorelSpace Y] [IsProbabilityMeasure μ] in
/-- (v) Uniqueness of the stationary solution. -/
theorem unique (hc : AeContracting T K Ω₀) (hu : UMerge T K Ω₀) (hθ : MeasurePreserving θ μ μ)
    (hfull : ∀ᵐ ω ∂μ, pst ω ∈ Ω₀) {x₀ : Y} (hx₀ : x₀ ∈ K) {Z' : (ℤ → A) → Y}
    (hK : ∀ᵐ ω ∂μ, Z' ω ∈ K) (hZ' : ∀ᵐ ω ∂μ, Z' (θ ω) = T (ω 0) (Z' ω)) :
    ∀ᵐ ω ∂μ, Z' ω = Zp T Ω₀ x₀ ω := by
  have hθ' := θ'_preserves μ hθ
  have hKn : ∀ n, ∀ᵐ ω ∂μ, Z' ((θ')^[n] ω) ∈ K := fun n =>
    (hθ'.iterate n).quasiMeasurePreserving.ae hK
  filter_upwards [ae_all_iff.2 hKn, ae_all_iff.2 (unroll μ hθ hZ'), hfull] with ω hKω hUω hω
  have ht := Metric.tendsto_atTop.1 (Zb_tendsto hc hx₀ hx₀ hω)
  refine eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨N₁, hN₁⟩ := ht (δ / 2) (half_pos hδ)
  obtain ⟨N₂, hN₂⟩ := hu (pst ω) hω (δ / 2) (half_pos hδ)
  set n := max N₁ N₂
  have h1 := hN₁ n (le_max_left _ _)
  have h2 := hN₂ n (le_max_right _ _) _ (hKω n) _ hx₀
  have e := hUω n
  unfold Zp
  calc dist (Z' ω) (Zl T Ω₀ x₀ (pst ω))
      ≤ dist (Zb T n (pst ω) (Z' ((θ')^[n] ω))) (Zb T n (pst ω) x₀)
          + dist (Zb T n (pst ω) x₀) (Zl T Ω₀ x₀ (pst ω)) := by
        rw [← e]; exact dist_triangle _ _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add h2.le h1.le
    _ = δ := add_halves δ

/-! (vi) Share chains. -/

section Shares
open GapStationary
open WindowStationary (Tw Sx)

variable {H : Type*} [Fintype H] [Nonempty H] {B : Type*}
variable {gW eW : B → ℕ → H → ℝ} {gmin G ε Dt : ℝ} {L : ℕ} {Gd : Set B}

/-- Merging is uniform over share vectors. -/
theorem umerge (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε) (hne : Gd.Nonempty) :
    UMerge (Tw gW eW (L + L)) Sx (GapStationary.Ω₀ Gd) := by
  intro ω hω δ hδ
  have hev := (tendsto_order.1 (κC_tendsto gb hε hgood hne)).2 δ hδ
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((cnt_tendsto hω).eventually_ge_atTop (M + 1))
  refine ⟨N, fun n hn x hx y hy => ?_⟩
  have hc : M + 1 ≤ cnt Gd n ω := hN n hn
  exact (back_dist gb hε hgood hx hy (by omega)).trans_lt (hM _ (by omega))

variable [MeasurableSpace B] (μ : Measure (ℤ → B)) [IsProbabilityMeasure μ]

/-- (vi) Shares in a stationary environment: convergence in law, stationary solution, uniqueness. -/
theorem shares (gb : GBounds gW eW gmin G Dt) (hε : 0 < ε) (hgood : Good Gd eW L ε) (hne : Gd.Nonempty)
    (hGd : MeasurableSet Gd) (hθ : MeasurePreserving θ μ μ) (hfull : ∀ᵐ ω ∂μ, pst ω ∈ GapStationary.Ω₀ Gd)
    (hΦ : ∀ s, Measurable fun p : B × (H → ℝ) => ShareDynamics.next p.2 (gW p.1 s) (eW p.1 s))
    {x₀ : H → ℝ} (hx₀ : x₀ ∈ Sx) :
    (∀ x ∈ Sx, ∀ f : (H → ℝ) →ᵇ ℝ≥0,
      Tendsto (fun n => ∫⁻ ω, (f (Xf (Tw gW eW (L + L)) n ω x) : ℝ≥0∞) ∂μ) atTop
        (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂(μ.map (Zp (Tw gW eW (L + L)) (GapStationary.Ω₀ Gd) x₀))))) ∧
    (∀ᵐ ω ∂μ, Zp (Tw gW eW (L + L)) (GapStationary.Ω₀ Gd) x₀ (θ ω)
      = Tw gW eW (L + L) (ω 0) (Zp (Tw gW eW (L + L)) (GapStationary.Ω₀ Gd) x₀ ω)) ∧
    (∀ Z' : (ℤ → B) → H → ℝ, (∀ᵐ ω ∂μ, Z' ω ∈ Sx) →
      (∀ᵐ ω ∂μ, Z' (θ ω) = Tw gW eW (L + L) (ω 0) (Z' ω)) →
      ∀ᵐ ω ∂μ, Z' ω = Zp (Tw gW eW (L + L)) (GapStationary.Ω₀ Gd) x₀ ω) := by
  have hc := aeContracting gb hε hgood hne
  have hT := WindowStationary.Tw_measurable (D := L + L) hΦ
  refine ⟨fun x hx f => converge μ hc (Ω₀_measurable hGd) hθ hfull hT hx₀ hx f,
    Zp_shift μ hc hθ hfull hx₀, fun Z' hK hZ' => unique μ hc (umerge gb hε hgood hne) hθ hfull hx₀ hK hZ'⟩

/-- (vii) Ergodicity gives infinitely many good windows in the past. -/
theorem ergodic_full (hGd : MeasurableSet Gd) (hθ : MeasurePreserving θ μ μ) (herg : Ergodic θ' μ)
    (hp : μ {ω | ω (-1) ∈ Gd} ≠ 0) : ∀ᵐ ω ∂μ, pst ω ∈ GapStationary.Ω₀ Gd := by
  have hθ' := θ'_preserves μ hθ
  set s : Set (ℤ → B) := {ω | ω (-1) ∈ Gd}
  have hs : MeasurableSet s := measurable_pi_apply (-1 : ℤ) hGd
  -- paths whose past visits `Gd` infinitely often
  set E : Set (ℤ → B) := {ω | ∃ᶠ n in atTop, (θ')^[n] ω ∈ s}
  have hpE : ∀ ω, ω ∈ E → pst ω ∈ GapStationary.Ω₀ Gd := by
    intro ω hω
    rw [mem_Ω₀]
    intro a
    obtain ⟨n, hn, hns⟩ := (frequently_atTop.1 hω) a
    refine ⟨n, hn, ?_⟩
    have e : ((θ')^[n] ω) (-1) = ω (-((n : ℤ) + 1)) := by
      clear hns hn
      induction n generalizing ω with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', show θ' ((θ')^[n] ω) (-1) = ((θ')^[n] ω) (-1 - 1) from rfl]
        have : ∀ j : ℤ, ((θ')^[n] ω) j = ω (j - n) := by
          intro j
          clear ih
          induction n generalizing j with
          | zero => simp
          | succ m ihm =>
            rw [Function.iterate_succ_apply']
            show ((θ')^[m] ω) (j - 1) = _
            rw [ihm]; congr 1; push_cast; ring
        rw [this]; congr 1; push_cast; ring
    show ω (-((n : ℤ) + 1)) ∈ Gd
    rw [← e]; exact hns
  have hEm : MeasurableSet E := by
    have : E = ⋂ a : ℕ, ⋃ n : ℕ, ⋃ (_ : a ≤ n), ((θ')^[n]) ⁻¹' s := by
      ext ω; simp [E, frequently_atTop]
    rw [this]
    exact MeasurableSet.iInter fun a => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
      (hθ'.iterate n).measurable hs
  have hinv : θ' ⁻¹' E = E := by
    ext ω
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact (frequently_atTop.2 fun a => by
        obtain ⟨n, hn, hns⟩ := frequently_atTop.1 h a
        exact ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply]⟩)
    · intro h
      exact (frequently_atTop.2 fun a => by
        obtain ⟨n, hn, hns⟩ := frequently_atTop.1 h (a + 1)
        refine ⟨n - 1, by omega, ?_⟩
        rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega]
        exact hns)
  -- Poincaré recurrence: almost every point of `s` returns to `s` infinitely often
  have hcons : Conservative θ' μ := hθ'.conservative
  have hrec := hcons.ae_mem_imp_frequently_image_mem hs.nullMeasurableSet
  have hsE : μ (s \ E) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hrec)
    exact fun h => hω.2 (h hω.1)
  have hE0 : μ E ≠ 0 := by
    intro h
    apply hp
    have hsub : s ⊆ (s \ E) ∪ E := fun ω hω => by
      by_cases h' : ω ∈ E
      · exact Or.inr h'
      · exact Or.inl ⟨hω, h'⟩
    exact measure_mono_null hsub (measure_union_null hsE h)
  -- ergodicity: an invariant set of positive measure has full measure
  have hfullE : μ Eᶜ = 0 := by
    rcases herg.toPreErgodic.measure_self_or_compl_eq_zero hEm.nullMeasurableSet (Filter.EventuallyEq.of_eq hinv) with h | h
    · exact absurd h hE0
    · exact h
  exact (measure_eq_zero_iff_ae_notMem.1 hfullE).mono fun ω hω => hpE ω (by simpa using hω)

end Shares

end EnvStationary

end

#print axioms EnvStationary.converge
#print axioms EnvStationary.unique
#print axioms EnvStationary.shares
#print axioms EnvStationary.ergodic_full
