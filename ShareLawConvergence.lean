import StationaryUnique

/-! Stage 615 (draft): from every start above the floor, the forward share chain converges in law to the stationary
law `π` of stages 612–614.

Forward chain: `X 0 ω x = x`, `X (n+1) ω x = X n (shift ω) (Φ (ω 0, x))`. By `X_succ'`,
`X (n+1) ω x = Φ (ω n, X n ω x)`: this is the share path `x_{t+1} = next x_t (g (ω t)) (e (ω t))` of stage 531.

(i)   `g_iter`: the backward average is `gₙ F = Pⁿ F` (614 `g_succ`).
(ii)  `h_succ`, `h_iter`: the forward average `hₙ F x = ∫⁻ F (X n ω x) dμ` satisfies `hₙ₊₁ F = P (hₙ F)`, so
      `hₙ F = Pⁿ F` as well. Forward and backward compositions have the same law at every `n`; no time reversal of
      the state sequence is needed.
(iii) `converge`: for every bounded continuous `f ≥ 0`, `∫⁻ f (X n ω x) dμ → ∫⁻ f dπ`. That is convergence in law
      from every start above the floor (and every positive start reaches the floor in one step, 612 `next_floor`).
Status: PROVED ON PAPER, Lean draft not yet compiled. With 612–614, the all-contribute share chain with i.i.d.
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

end ShareLawConvergence

end

#print axioms ShareLawConvergence.X_succ'
#print axioms ShareLawConvergence.h_iter
#print axioms ShareLawConvergence.converge
