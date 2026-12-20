import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import StationaryLaw

/-! Stage 614: the stationary share law of stage 613 is unique.

Setting as in 613: i.i.d. states with law `ν`, sequence law `μ = infinitePi (fun _ ↦ ν)`, measurable one-step map
`Φ (a, z) = next z (g a) (e a)`, and `π = μ.map Zlim`.

Let `π'` be any probability law of shares with `π' = (ν ⊗ π').map Φ` (stationary) that sits on share vectors above the
floor `ε / D` (every law reached after one step does; see 612 `next_floor`). Then `π' = π`.

Proof (coupling, by Lebesgue integrals, so no integrability side conditions):
(i)   `head_shift_law`: `μ.map (ω ↦ (ω 0, shift ω)) = ν ⊗ μ` (613 (i), (ii)).
(ii)  `g_succ`: with `g n F y = ∫⁻ F (Z n ω y) dμ` and `P F y = ∫⁻ F (Φ (a, y)) dν`, `g (n+1) F = g n (P F)`.
(iii) `stat_iter`: `∫⁻ g n F dπ' = ∫⁻ F dπ'` for every `n` and measurable `F` (stationarity, n times).
(iv)  For bounded continuous `F`, `g n F y → ∫⁻ F dπ` for every `y` above the floor (612 `Z_tendsto`,
      `Zlim_indep`, dominated convergence); integrating over `π'` and using (iii) gives `∫⁻ F dπ' = ∫⁻ F dπ`.
(v)   `unique`: bounded continuous functions determine a finite measure, so `π' = π`.
Status: PARTIAL. Integrated and compiled in the library. Convergence in law from every start: PROVED ON PAPER only. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter

namespace StationaryUnique
open ShareDynamics StationaryShares StationaryLaw

variable {H : Type*} [Fintype H] [Nonempty H] {A : Type*} [MeasurableSpace A]
variable (ν : Measure A) [IsProbabilityMeasure ν]
variable {g e : A → H → ℝ}

local notation "μ∞" => Measure.infinitePi fun _ : ℕ => ν

/-- (i) Head and tail of an i.i.d. sequence. -/
theorem head_shift_law : (μ∞).map (fun ω : ℕ → A => (ω 0, shift ω)) = ν.prod (μ∞) := by
  rw [(head_indep_shift ν).map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    measurable_shift.aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ => ν) 0, shift_preserves ν]

omit [Nonempty H] in
/-- The backward iterates are jointly measurable in (states, start). -/
theorem Z_measurable₂ (hΦ : Measurable (Φ g e)) :
    ∀ n, Measurable fun p : (ℕ → A) × (H → ℝ) => Z g e n p.1 p.2 := by
  intro n
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have : (fun p : (ℕ → A) × (H → ℝ) => Z g e (n + 1) p.1 p.2)
        = Φ g e ∘ fun p => (p.1 0, Z g e n (shift p.1) p.2) := rfl
    rw [this]
    exact hΦ.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk
      (ih.comp ((measurable_shift.comp measurable_fst).prodMk measurable_snd)))

/-- One-step averaging operator. -/
def P (g e : A → H → ℝ) (F : (H → ℝ) → ℝ≥0∞) (y : H → ℝ) : ℝ≥0∞ := ∫⁻ a, F (Φ g e (a, y)) ∂ν

/-- `n`-step backward average. -/
def gn (g e : A → H → ℝ) (n : ℕ) (F : (H → ℝ) → ℝ≥0∞) (y : H → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, F (Z g e n ω y) ∂(μ∞)

omit [Nonempty H] in
theorem P_measurable (hΦ : Measurable (Φ g e)) {F : (H → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    Measurable (P ν g e F) := by
  have : Measurable fun p : (H → ℝ) × A => F (Φ g e (p.2, p.1)) :=
    hF.comp (hΦ.comp (measurable_snd.prodMk measurable_fst))
  exact this.lintegral_prod_right'

omit [Nonempty H] in
/-- (ii) One more backward step = one more averaging inside. -/
theorem g_succ (hΦ : Measurable (Φ g e)) {F : (H → ℝ) → ℝ≥0∞} (hF : Measurable F) (n : ℕ)
    (y : H → ℝ) : gn ν g e (n + 1) F y = gn ν g e n (P ν g e F) y := by
  have hZ : Measurable fun ω : ℕ → A => Z g e n ω y := Z_measurable hΦ y n
  have hG : Measurable fun q : A × (ℕ → A) => F (Φ g e (q.1, Z g e n q.2 y)) :=
    hF.comp (hΦ.comp (measurable_fst.prodMk (hZ.comp measurable_snd)))
  have hpair : Measurable fun ω : ℕ → A => (ω 0, shift ω) :=
    (measurable_pi_apply 0).prodMk measurable_shift
  unfold gn P
  calc ∫⁻ ω, F (Z g e (n + 1) ω y) ∂(μ∞)
      = ∫⁻ ω, (fun q : A × (ℕ → A) => F (Φ g e (q.1, Z g e n q.2 y))) (ω 0, shift ω) ∂(μ∞) := rfl
    _ = ∫⁻ q, F (Φ g e (q.1, Z g e n q.2 y)) ∂((μ∞).map fun ω : ℕ → A => (ω 0, shift ω)) :=
        (lintegral_map hG hpair).symm
    _ = ∫⁻ q, F (Φ g e (q.1, Z g e n q.2 y)) ∂(ν.prod (μ∞)) := by rw [head_shift_law ν]
    _ = ∫⁻ ω', ∫⁻ a, F (Φ g e (a, Z g e n ω' y)) ∂ν ∂(μ∞) :=
        lintegral_prod_symm _ hG.aemeasurable

omit [Nonempty H] in
/-- (iii) A stationary law is preserved by `n` backward steps, in the averaged sense. -/
theorem stat_iter (hΦ : Measurable (Φ g e)) {π' : Measure (H → ℝ)} [IsProbabilityMeasure π']
    (hst : π' = (ν.prod π').map (Φ g e)) :
    ∀ n (F : (H → ℝ) → ℝ≥0∞), Measurable F → ∫⁻ y, gn ν g e n F y ∂π' = ∫⁻ y, F y ∂π' := by
  intro n
  induction n with
  | zero =>
    intro F hF
    unfold gn
    simp [Z, lintegral_const, measure_univ]
  | succ n ih =>
    intro F hF
    have hPF := P_measurable ν hΦ hF
    have h1 : ∫⁻ y, P ν g e F y ∂π' = ∫⁻ y, F y ∂π' := by
      have hFΦ : Measurable fun q : A × (H → ℝ) => F (Φ g e q) := hF.comp hΦ
      calc ∫⁻ y, P ν g e F y ∂π' = ∫⁻ q, F (Φ g e q) ∂(ν.prod π') := by
            unfold P
            exact (lintegral_prod_symm _ hFΦ.aemeasurable).symm
        _ = ∫⁻ z, F z ∂((ν.prod π').map (Φ g e)) := (lintegral_map hF hΦ).symm
        _ = ∫⁻ y, F y ∂π' := by rw [← hst]
    simp_rw [g_succ ν hΦ hF n]
    rw [ih _ hPF, h1]

/-- (v) Uniqueness of the stationary law. -/
theorem unique {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] (hΦ : Measurable (Φ g e))
    {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1)
    {π' : Measure (H → ℝ)} [IsProbabilityMeasure π'] (hst : π' = (ν.prod π').map (Φ g e))
    (hsupp : ∀ᵐ y ∂π', (∀ h, ε / D ≤ y h) ∧ ∑ k, y k = 1) :
    π' = (μ∞).map (Zlim g e x₀) := by
  have hZ : Measurable (Zlim g e x₀) := Zlim_measurable hb hxφ hx1 (Z_measurable hΦ x₀)
  have : IsProbabilityMeasure ((μ∞).map (Zlim g e x₀)) := inferInstance
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  set F : (H → ℝ) → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hFdef
  have hF : Measurable F := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  set c : ℝ≥0∞ := ∫⁻ z, F z ∂((μ∞).map (Zlim g e x₀)) with hc
  have hc' : c = ∫⁻ ω, F (Zlim g e x₀ ω) ∂(μ∞) := lintegral_map hF hZ
  have hbound : ∀ z, F z ≤ (nndist f 0 : ℝ≥0∞) := fun z =>
    ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f z)
  -- (iv) inner limit, for every start above the floor
  have hinner : ∀ y, (∀ h, ε / D ≤ y h) → ∑ k, y k = 1 →
      Tendsto (fun n => gn ν g e n F y) atTop (𝓝 c) := by
    intro y hyφ hy1
    rw [hc']
    unfold gn
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
      (fun n => hF.comp (Z_measurable hΦ y n)) (fun n => Eventually.of_forall fun ω => hbound _)
      (by simp [lintegral_const, measure_univ]) (Eventually.of_forall fun ω => ?_)
    have ht := Z_tendsto hb hyφ hy1 ω
    rw [Zlim_indep hb hyφ hxφ hy1 hx1 ω] at ht
    exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp ht
  -- outer limit
  have houter : Tendsto (fun n => ∫⁻ y, gn ν g e n F y ∂π') atTop (𝓝 (∫⁻ _y, c ∂π')) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
      (fun n => ?_) (fun n => Eventually.of_forall fun y => ?_)
      (by simp [lintegral_const, measure_univ]) (hsupp.mono fun y hy => hinner y hy.1 hy.2)
    · exact (hF.comp (Z_measurable₂ hΦ n)).lintegral_prod_left' (μ := μ∞)
    · unfold gn
      calc ∫⁻ ω, F (Z g e n ω y) ∂(μ∞) ≤ ∫⁻ _ω, (nndist f 0 : ℝ≥0∞) ∂(μ∞) :=
            lintegral_mono fun ω => hbound _
        _ = (nndist f 0 : ℝ≥0∞) := by simp [lintegral_const, measure_univ]
  have hconst : (fun n => ∫⁻ y, gn ν g e n F y ∂π') = fun _ => ∫⁻ y, F y ∂π' :=
    funext fun n => stat_iter ν hΦ hst n F hF
  rw [hconst] at houter
  have := tendsto_nhds_unique tendsto_const_nhds houter
  simp only [lintegral_const, measure_univ, mul_one] at this
  exact this.trans hc

/-! ## Concrete witness and NEGATIVE

The chain is the stage 613 witness chain.
The candidate stationary law is the point mass at the starting shares.
One step does not move those shares. Returns and contributions are `1`.
So that point mass is stationary. -/

theorem phi_witnessX0 (a : Fin 2) :
    Φ StationaryLaw.witnessG StationaryLaw.witnessE (a, StationaryLaw.witnessX0) = StationaryLaw.witnessX0 := by
  funext h
  norm_num [Φ, ShareDynamics.next, ShareDynamics.raw, StationaryLaw.witnessG, StationaryLaw.witnessE, StationaryLaw.witnessX0,
    Fin.sum_univ_two]

theorem dirac_witnessX0_stationary :
    Measure.dirac StationaryLaw.witnessX0
      = ((Measure.dirac (0 : Fin 2)).prod (Measure.dirac StationaryLaw.witnessX0)).map
          (Φ StationaryLaw.witnessG StationaryLaw.witnessE) := by
  show Measure.dirac StationaryLaw.witnessX0
      = ((Measure.dirac (0 : Fin 2)).prod (Measure.dirac StationaryLaw.witnessX0)).map
          (Φ (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => 1))
  rw [Measure.prod_dirac,
    Measure.map_map (StationaryLaw.measurable_phi_const 1 1)
      (by fun_prop : Measurable fun a : Fin 2 => (a, StationaryLaw.witnessX0))]
  have hcomp : Φ (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => 1) ∘ (fun a : Fin 2 => (a, StationaryLaw.witnessX0))
      = fun _ => StationaryLaw.witnessX0 :=
    funext fun a => phi_witnessX0 a
  rw [hcomp, Measure.map_const]
  simp

/-- Non-vacuity witness. Every hypothesis of `unique` holds
for the concrete chain and the point mass at the starting shares.
The conclusion identifies that point mass with the backward limit law. -/
theorem unique_witness :
    Measure.dirac StationaryLaw.witnessX0
      = (Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)).map
          (Zlim StationaryLaw.witnessG StationaryLaw.witnessE StationaryLaw.witnessX0) :=
  unique (Measure.dirac (0 : Fin 2)) StationaryLaw.witnessBounds (StationaryLaw.measurable_phi_const 1 1)
    (fun h => by norm_num [StationaryLaw.witnessX0])
    (by norm_num [StationaryLaw.witnessX0, Fin.sum_univ_two])
    dirac_witnessX0_stationary
    ((ae_dirac_iff (StationaryLaw.measurableSet_witness_floor (1 / 4))).2
      ⟨fun h => by norm_num [StationaryLaw.witnessX0],
        by norm_num [StationaryLaw.witnessX0, Fin.sum_univ_two]⟩)

/-- NEGATIVE. The contribution floor in `Bounds` is dropped.
Returns are `1` and contributions are `0`.
The point mass at `StationaryLaw.witnessY` is stationary and sits above the floor.
It is not the backward limit law from `StationaryLaw.witnessX0`.
So uniqueness fails. -/
theorem unique_NEGATIVE :
    (Measure.dirac StationaryLaw.witnessY
      = ((Measure.dirac (0 : Fin 2)).prod (Measure.dirac StationaryLaw.witnessY)).map
          (Φ StationaryLaw.witnessG (fun _ _ => 0))) ∧
    (∀ᵐ y ∂Measure.dirac StationaryLaw.witnessY, (∀ h, (1 : ℝ) / 4 ≤ y h) ∧ ∑ k, y k = 1) ∧
    Measure.dirac StationaryLaw.witnessY
      ≠ (Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)).map
          (Zlim StationaryLaw.witnessG (fun _ _ => 0) StationaryLaw.witnessX0) := by
  have hsumY : ∑ k, StationaryLaw.witnessY k = 1 := by
    norm_num [StationaryLaw.witnessY, Fin.sum_univ_two]
  have hsumX0 : ∑ k, StationaryLaw.witnessX0 k = 1 := by
    norm_num [StationaryLaw.witnessX0, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · show Measure.dirac StationaryLaw.witnessY
        = ((Measure.dirac (0 : Fin 2)).prod (Measure.dirac StationaryLaw.witnessY)).map
            (Φ (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => 0))
    rw [Measure.prod_dirac,
      Measure.map_map (StationaryLaw.measurable_phi_const 1 0)
        (by fun_prop : Measurable fun a : Fin 2 => (a, StationaryLaw.witnessY))]
    have hcomp : Φ (fun _ _ : Fin 2 => (1 : ℝ)) (fun _ _ => (0 : ℝ)) ∘ (fun a : Fin 2 => (a, StationaryLaw.witnessY))
        = fun _ => StationaryLaw.witnessY :=
      funext fun a => StationaryLaw.next_witness_NEGATIVE hsumY
    rw [hcomp, Measure.map_const]
    simp
  · exact (ae_dirac_iff (StationaryLaw.measurableSet_witness_floor (1 / 4))).2
      ⟨fun h => by fin_cases h <;> norm_num [StationaryLaw.witnessY], hsumY⟩
  · have hZ : Zlim StationaryLaw.witnessG (fun _ _ => 0) StationaryLaw.witnessX0 = fun _ => StationaryLaw.witnessX0 :=
      funext fun ω => StationaryLaw.Zlim_witness_NEGATIVE hsumX0 ω
    rw [hZ, Measure.map_const]
    simp only [measure_univ, one_smul]
    intro h
    have h1 : Measure.dirac StationaryLaw.witnessY {StationaryLaw.witnessY} = 1 :=
      Measure.dirac_apply_of_mem (Set.mem_singleton StationaryLaw.witnessY)
    have hne : StationaryLaw.witnessX0 ≠ StationaryLaw.witnessY := by
      intro hxy
      have h0 := congrFun hxy 0
      norm_num [StationaryLaw.witnessX0, StationaryLaw.witnessY] at h0
    have h2 : Measure.dirac StationaryLaw.witnessX0 {StationaryLaw.witnessY} = 0 := by
      simp [hne]
    rw [h, h2] at h1
    exact zero_ne_one h1

end StationaryUnique

end

#print axioms StationaryUnique.g_succ
#print axioms StationaryUnique.stat_iter
#print axioms StationaryUnique.unique
#print axioms StationaryUnique.unique_witness
#print axioms StationaryUnique.unique_NEGATIVE
