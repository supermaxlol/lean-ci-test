import StationaryUnique

/-! Stage 615: from every start above the floor, the forward share chain converges in law to the stationary
law `π` of stages 612–614.

Forward chain: `X 0 ω x = x`, `X (n+1) ω x = X n (shift ω) (Φ (ω 0, x))`. By `X_succ'`,
`X (n+1) ω x = Φ (ω n, X n ω x)`: this is the share path `x_{t+1} = next x_t (g (ω t)) (e (ω t))` of stage 531.

(i)   `g_iter`: the backward average is `gₙ F = Pⁿ F` (614 `g_succ`).
(ii)  `h_succ`, `h_iter`: the forward average `hₙ F x = ∫⁻ F (X n ω x) dμ` satisfies `hₙ₊₁ F = P (hₙ F)`, so
      `hₙ F = Pⁿ F` as well. Forward and backward compositions have the same law at every `n`; no time reversal of
      the state sequence is needed.
(iii) `converge`: for every bounded continuous `f ≥ 0`, `∫⁻ f (X n ω x) dμ → ∫⁻ f dπ`. That is convergence in law
      from every start above the floor (and every positive start reaches the floor in one step, 612 `next_floor`).
Status: PARTIAL. Integrated and compiled in the library. With 612–614, the all-contribute share chain with i.i.d.
states has a unique stationary law and converges to it in law from every start. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology BoundedContinuousFunction
open MeasureTheory ProbabilityTheory Filter

namespace ShareLawConvergence
open ShareDynamics StationaryShares StationaryLaw StationaryUnique

variable {H : Type*} [Fintype H] [Nonempty H] {A : Type*} [MeasurableSpace A]
variable (ν : Measure A) [IsProbabilityMeasure ν]
variable {g e : A → H → ℝ}

local notation "μ∞" => Measure.infinitePi fun _ : ℕ => ν

variable (g e) in
/-- Forward share chain. -/
def X : ℕ → (ℕ → A) → (H → ℝ) → (H → ℝ)
  | 0, _, x => x
  | n + 1, ω, x => X n (shift ω) (Φ g e (ω 0, x))

omit [Nonempty H] [MeasurableSpace A] in
/-- The forward chain applies the states in time order. -/
theorem X_succ' (n : ℕ) (ω : ℕ → A) (x : H → ℝ) :
    X g e (n + 1) ω x = Φ g e (ω n, X g e n ω x) := by
  induction n generalizing ω x with
  | zero => rfl
  | succ n ih =>
    change X g e (n + 1) (shift ω) (Φ g e (ω 0, x)) = _
    rw [ih (shift ω)]
    rfl

omit [Nonempty H] in
theorem X_measurable₂ (hΦ : Measurable (Φ g e)) :
    ∀ n, Measurable fun p : (ℕ → A) × (H → ℝ) => X g e n p.1 p.2 := by
  intro n
  induction n with
  | zero => exact measurable_snd
  | succ n ih =>
    have : (fun p : (ℕ → A) × (H → ℝ) => X g e (n + 1) p.1 p.2)
        = (fun p : (ℕ → A) × (H → ℝ) => X g e n p.1 p.2) ∘
          fun p => (shift p.1, Φ g e (p.1 0, p.2)) := rfl
    rw [this]
    exact ih.comp ((measurable_shift.comp measurable_fst).prodMk
      (hΦ.comp (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)))

/-- Forward average. -/
def hn (g e : A → H → ℝ) (n : ℕ) (F : (H → ℝ) → ℝ≥0∞) (x : H → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, F (X g e n ω x) ∂(μ∞)

omit [Nonempty H] in
/-- (ii) One more forward step = averaging the next state first. -/
theorem h_succ (hΦ : Measurable (Φ g e)) {F : (H → ℝ) → ℝ≥0∞} (hF : Measurable F) (n : ℕ)
    (x : H → ℝ) : hn ν g e (n + 1) F x = P ν g e (hn ν g e n F) x := by
  have hG : Measurable fun q : A × (ℕ → A) => F (X g e n q.2 (Φ g e (q.1, x))) :=
    hF.comp ((X_measurable₂ hΦ n).comp (measurable_snd.prodMk
      (hΦ.comp (measurable_fst.prodMk measurable_const))))
  have hpair : Measurable fun ω : ℕ → A => (ω 0, shift ω) :=
    (measurable_pi_apply 0).prodMk measurable_shift
  unfold hn P
  calc ∫⁻ ω, F (X g e (n + 1) ω x) ∂(μ∞)
      = ∫⁻ ω, (fun q : A × (ℕ → A) => F (X g e n q.2 (Φ g e (q.1, x)))) (ω 0, shift ω) ∂(μ∞) := rfl
    _ = ∫⁻ q, F (X g e n q.2 (Φ g e (q.1, x))) ∂((μ∞).map fun ω : ℕ → A => (ω 0, shift ω)) :=
        (lintegral_map hG hpair).symm
    _ = ∫⁻ q, F (X g e n q.2 (Φ g e (q.1, x))) ∂(ν.prod (μ∞)) := by rw [head_shift_law ν]
    _ = ∫⁻ a, ∫⁻ ω', F (X g e n ω' (Φ g e (a, x))) ∂(μ∞) ∂ν :=
        lintegral_prod _ hG.aemeasurable

omit [Nonempty H] in
/-- (i) Backward average = `n`-fold averaging. -/
theorem g_iter (hΦ : Measurable (Φ g e)) :
    ∀ n (F : (H → ℝ) → ℝ≥0∞), Measurable F → gn ν g e n F = (P ν g e)^[n] F := by
  intro n
  induction n with
  | zero =>
    intro F _
    funext y
    simp [gn, Z, lintegral_const, measure_univ]
  | succ n ih =>
    intro F hF
    funext y
    rw [g_succ ν hΦ hF n y, ih _ (P_measurable ν hΦ hF), Function.iterate_succ_apply]

omit [Nonempty H] in
/-- (ii) Forward average = `n`-fold averaging. -/
theorem h_iter (hΦ : Measurable (Φ g e)) :
    ∀ n (F : (H → ℝ) → ℝ≥0∞), Measurable F → hn ν g e n F = (P ν g e)^[n] F := by
  intro n
  induction n with
  | zero =>
    intro F _
    funext y
    simp [hn, X, lintegral_const, measure_univ]
  | succ n ih =>
    intro F hF
    funext y
    rw [h_succ ν hΦ hF n y, ih F hF, Function.iterate_succ_apply']

/-- (iii) Convergence in law from every start above the floor. -/
theorem converge {G ε D : ℝ} (hb : Bounds g e G ε D) [Nonempty A] (hΦ : Measurable (Φ g e))
    {x₀ : H → ℝ} (hxφ : ∀ h, ε / D ≤ x₀ h) (hx1 : ∑ k, x₀ k = 1)
    {x : H → ℝ} (hφ : ∀ h, ε / D ≤ x h) (h1 : ∑ k, x k = 1) (f : (H → ℝ) →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, (f (X g e n ω x) : ℝ≥0∞) ∂(μ∞)) atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂((μ∞).map (Zlim g e x₀)))) := by
  set F : (H → ℝ) → ℝ≥0∞ := fun z => (f z : ℝ≥0∞) with hFdef
  have hF : Measurable F := measurable_coe_nnreal_ennreal.comp f.continuous.measurable
  have hZ : Measurable (Zlim g e x₀) := Zlim_measurable hb hxφ hx1 (Z_measurable hΦ x₀)
  have hfb : ∀ n, hn ν g e n F x = gn ν g e n F x := fun n => by
    rw [h_iter ν hΦ n F hF, g_iter ν hΦ n F hF]
  have hseq : (fun n => ∫⁻ ω, F (X g e n ω x) ∂(μ∞)) = fun n => gn ν g e n F x :=
    funext fun n => hfb n
  rw [hseq, lintegral_map hF hZ]
  unfold gn
  refine tendsto_lintegral_of_dominated_convergence (fun _ => (nndist f 0 : ℝ≥0∞))
    (fun n => hF.comp (Z_measurable hΦ x n))
    (fun n => Eventually.of_forall fun ω =>
      ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _))
    (by simp [lintegral_const, measure_univ]) (Eventually.of_forall fun ω => ?_)
  have ht := Z_tendsto hb hφ h1 ω
  rw [Zlim_indep hb hφ hxφ h1 hx1 ω] at ht
  exact (ENNReal.continuous_coe.comp f.continuous).continuousAt.tendsto.comp ht

/-! ## Concrete witness and NEGATIVE

The chain is the stage 613 witness chain.
The start is `StationaryLaw.witnessY`. The reference start is `StationaryLaw.witnessX0`.
Both sit above the floor `1 / 4` and sum to `1`. -/

/-- Non-vacuity witness. Every hypothesis of `converge` holds
for the concrete chain and start. The conclusion is the headline
conclusion for every bounded continuous test function. -/
theorem converge_witness (f : (Fin 2 → ℝ) →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ ω, (f (X StationaryLaw.witnessG StationaryLaw.witnessE n ω StationaryLaw.witnessY) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)))
      atTop
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞)
        ∂((Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)).map
          (Zlim StationaryLaw.witnessG StationaryLaw.witnessE StationaryLaw.witnessX0)))) :=
  converge (Measure.dirac (0 : Fin 2)) StationaryLaw.witnessBounds (StationaryLaw.measurable_phi_const 1 1)
    (fun h => by norm_num [StationaryLaw.witnessX0])
    (by norm_num [StationaryLaw.witnessX0, Fin.sum_univ_two])
    (fun h => by fin_cases h <;> norm_num [StationaryLaw.witnessY])
    (by norm_num [StationaryLaw.witnessY, Fin.sum_univ_two]) f

/-- A bounded continuous test function. It reads the first share,
capped at `1`. -/
def witnessF : (Fin 2 → ℝ) →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z : Fin 2 → ℝ => (⟨min |z 0| 1, le_min (abs_nonneg _) zero_le_one⟩ : ℝ≥0),
      by fun_prop⟩ 1 (fun z w => by
      show dist (⟨min |z 0| 1, le_min (abs_nonneg _) zero_le_one⟩ : ℝ≥0)
          (⟨min |w 0| 1, le_min (abs_nonneg _) zero_le_one⟩ : ℝ≥0) ≤ 1
      simp only [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
      have hz : (0 : ℝ) ≤ min |z 0| 1 := le_min (abs_nonneg _) zero_le_one
      have hw : (0 : ℝ) ≤ min |w 0| 1 := le_min (abs_nonneg _) zero_le_one
      constructor <;> linarith [min_le_right |z 0| (1 : ℝ), min_le_right |w 0| (1 : ℝ)])

theorem witnessF_witnessY : (witnessF StationaryLaw.witnessY : ℝ≥0∞)
    = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  show ENNReal.ofNNReal ⟨min |StationaryLaw.witnessY 0| 1,
    le_min (abs_nonneg _) zero_le_one⟩ = ((3 / 4 : ℝ≥0) : ℝ≥0∞)
  congr 1
  apply Subtype.ext
  norm_num [StationaryLaw.witnessY]

theorem witnessF_witnessX0 : (witnessF StationaryLaw.witnessX0 : ℝ≥0∞)
    = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
  show ENNReal.ofNNReal ⟨min |StationaryLaw.witnessX0 0| 1,
    le_min (abs_nonneg _) zero_le_one⟩ = ((1 / 2 : ℝ≥0) : ℝ≥0∞)
  congr 1
  apply Subtype.ext
  norm_num [StationaryLaw.witnessX0]

theorem X_witness_NEGATIVE (n : ℕ) (ω : ℕ → Fin 2) :
    X StationaryLaw.witnessG (fun _ _ => 0) n ω StationaryLaw.witnessY = StationaryLaw.witnessY := by
  have hsumY : ∑ k, StationaryLaw.witnessY k = 1 := by
    norm_num [StationaryLaw.witnessY, Fin.sum_univ_two]
  induction n generalizing ω with
  | zero => rfl
  | succ n ih =>
    show X StationaryLaw.witnessG (fun _ _ => 0) n (shift ω)
        (Φ StationaryLaw.witnessG (fun _ _ => 0) (ω 0, StationaryLaw.witnessY)) = StationaryLaw.witnessY
    have hstep : Φ StationaryLaw.witnessG (fun _ _ => 0) (ω 0, StationaryLaw.witnessY) = StationaryLaw.witnessY :=
      StationaryLaw.next_witness_NEGATIVE hsumY
    rw [hstep]
    exact ih (shift ω)

/-- NEGATIVE. The contribution floor in `Bounds` is dropped.
Returns are `1` and contributions are `0`.
The forward chain stays at `StationaryLaw.witnessY` forever.
Its test integral stays at `3 / 4`.
The backward limit law from `StationaryLaw.witnessX0` gives `1 / 2`.
So convergence to that law fails. -/
theorem converge_NEGATIVE :
    ¬ Tendsto (fun n => ∫⁻ ω, (witnessF (X StationaryLaw.witnessG (fun _ _ => 0) n ω StationaryLaw.witnessY) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)))
      atTop
      (𝓝 (∫⁻ z, (witnessF z : ℝ≥0∞)
        ∂((Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)).map
          (Zlim StationaryLaw.witnessG (fun _ _ => 0) StationaryLaw.witnessX0)))) := by
  intro hlim
  have hconst : (fun n => ∫⁻ ω,
        (witnessF (X StationaryLaw.witnessG (fun _ _ => 0) n ω StationaryLaw.witnessY) : ℝ≥0∞)
        ∂(Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)))
      = fun _ => ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
    funext n
    have hfun : (fun ω => (witnessF (X StationaryLaw.witnessG (fun _ _ => 0) n ω StationaryLaw.witnessY) : ℝ≥0∞))
        = fun _ => ((3 / 4 : ℝ≥0) : ℝ≥0∞) :=
      funext fun ω => by rw [X_witness_NEGATIVE n ω]; exact witnessF_witnessY
    rw [hfun]
    simp
  have hsumX0 : ∑ k, StationaryLaw.witnessX0 k = 1 := by
    norm_num [StationaryLaw.witnessX0, Fin.sum_univ_two]
  have hZ : Zlim StationaryLaw.witnessG (fun _ _ => 0) StationaryLaw.witnessX0 = fun _ => StationaryLaw.witnessX0 :=
    funext fun ω => StationaryLaw.Zlim_witness_NEGATIVE hsumX0 ω
  have hRHS : (∫⁻ z, (witnessF z : ℝ≥0∞)
        ∂((Measure.infinitePi fun _ : ℕ => Measure.dirac (0 : Fin 2)).map
          (Zlim StationaryLaw.witnessG (fun _ _ => 0) StationaryLaw.witnessX0)))
      = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [hZ, Measure.map_const]
    simp only [measure_univ, one_smul]
    simp [witnessF_witnessX0]
  rw [hconst, hRHS] at hlim
  have heq := tendsto_nhds_unique tendsto_const_nhds hlim
  have hle := ENNReal.coe_le_coe.1 heq.le
  exact absurd (NNReal.coe_le_coe.2 hle) (by norm_num)

end ShareLawConvergence

end

#print axioms ShareLawConvergence.X_succ'
#print axioms ShareLawConvergence.h_iter
#print axioms ShareLawConvergence.converge
#print axioms ShareLawConvergence.converge_witness
#print axioms ShareLawConvergence.converge_NEGATIVE
