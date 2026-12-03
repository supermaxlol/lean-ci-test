import CRRAValueIteration

/-! Stage 770 (draft): the CRRA saver of Stage 768 with a CONTINUOUS shock distribution (partly closes the
"continuous shock distributions" item).

Shocks are now drawn from any probability measure `μ` on `ℝ` with `μ`-almost every shock `ρ > 0` (lognormal, gamma,
any law on `(0, ∞)`). Next wealth is `ρ R s W`, and the continuation is the integral `∫ v(ρ R s W) dμ(ρ)`. Let
`κ = β R^{1−γ} ∫ ρ^{1−γ} dμ` and assume `0 < κ < 1` (this forces `ρ^{1−γ}` to be integrable).
The point is that for homogeneous values the integral factors, so the maximisation is the same one-dimensional
problem as in 768 and no measurable-selection theorem is needed:
(i)   `obj_hom`: `objμ (A W^{1−γ}/(1−γ)) W s = W^{1−γ} ((1−s)^{1−γ} + κ A s^{1−γ})/(1−γ)`.
(ii)  `T_hom`: the Bellman operator maps `A W^{1−γ}/(1−γ)` to `(1 + (κA)^{1/γ})^γ W^{1−γ}/(1−γ)`; the sup is attained
      at `s = a/(1+a)`, `a = (κA)^{1/γ}`.
(iii) `bellman`: `v* = A* W^{1−γ}/(1−γ)`, `A* = (1 − κ^{1/γ})^{−γ}`, solves the Bellman equation.
(iv)  `iterate_hom`, `value_iteration`: from every homogeneous start `A₀ > 0`, `Tⁿ v₀` is homogeneous with the 768
      coefficients and converges to `v*` at every `W > 0`. `unique_hom`: `v*` is the only homogeneous fixed point.
Not claimed: value iteration from non-homogeneous starts (comparison of integrals needs integrability of `v₀`
along shocks, not assumed here); the 739/746 log-reward models with continuous shocks (those need a measurable
selection of maximisers, still OPEN); a verification theorem with continuous shocks.
Status: draft. -/
noncomputable section
open scoped BigOperators
open Set Filter Topology MeasureTheory

namespace CRRAContinuous
open CRRAValueIteration

/-- Bellman objective with shock law `μ`. -/
def objμ (γ β R : ℝ) (μ : Measure ℝ) (v : ℝ → ℝ) (W s : ℝ) : ℝ :=
  ((1 - s) * W) ^ (1 - γ) / (1 - γ) + β * ∫ x, v (x * R * s * W) ∂μ

def Tμ (γ β R : ℝ) (μ : Measure ℝ) (v : ℝ → ℝ) (W : ℝ) : ℝ := sSup (objμ γ β R μ v W '' Ioo 0 1)

/-- `κ = β R^{1−γ} ∫ ρ^{1−γ} dμ`. -/
def kapμ (γ β R : ℝ) (μ : Measure ℝ) : ℝ := β * R ^ (1 - γ) * ∫ x, x ^ (1 - γ) ∂μ

structure Hyp (γ β R : ℝ) (μ : Measure ℝ) : Prop where
  hγ : 0 < γ
  hγ1 : γ ≠ 1
  hR : 0 < R
  hpos : ∀ᵐ x ∂μ, 0 < x
  hκ0 : 0 < kapμ γ β R μ
  hκ : kapμ γ β R μ < 1

variable {γ β R : ℝ} {μ : Measure ℝ}

/-- (i) The integral factors for homogeneous values. -/
lemma obj_hom (H : Hyp γ β R μ) (A : ℝ) {W s : ℝ} (hW : 0 < W) (hs0 : 0 < s) (hs1 : s < 1) :
    objμ γ β R μ (hom γ A) W s =
      W ^ (1 - γ) * (((1 - s) ^ (1 - γ) + kapμ γ β R μ * A * s ^ (1 - γ)) / (1 - γ)) := by
  have hRsW : 0 < R * s * W := mul_pos (mul_pos H.hR hs0) hW
  have hint : (fun x => hom γ A (x * R * s * W)) =ᵐ[μ]
      fun x => A * (R * s * W) ^ (1 - γ) / (1 - γ) * x ^ (1 - γ) := by
    filter_upwards [H.hpos] with x hx
    unfold hom
    rw [show x * R * s * W = x * (R * s * W) by ring, Real.mul_rpow hx.le hRsW.le]
    ring
  unfold objμ kapμ
  rw [integral_congr_ae hint, integral_const_mul, Real.mul_rpow (mul_pos H.hR hs0).le hW.le,
    Real.mul_rpow H.hR.le hs0.le, Real.mul_rpow (sub_pos.2 hs1).le hW.le]
  ring

/-- (ii) Homogeneous values map to homogeneous values; the supremum is attained. -/
theorem T_hom (H : Hyp γ β R μ) {A : ℝ} (hA : 0 < A) {W : ℝ} (hW : 0 < W) :
    IsGreatest (objμ γ β R μ (hom γ A) W '' Ioo 0 1) (hom γ (next γ (kapμ γ β R μ) A) W) := by
  have hK := mul_pos H.hκ0 hA
  have hWe := Real.rpow_pos_of_pos hW (1 - γ)
  obtain ⟨h0, h1, heq⟩ := attain H.hγ hK
  refine ⟨⟨_, ⟨h0, h1⟩, ?_⟩, ?_⟩
  · rw [obj_hom H A hW h0 h1, heq]; unfold hom next; ring
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rw [obj_hom H A hW hs0 hs1]
    have := mul_le_mul_of_nonneg_left (bound H.hγ H.hγ1 hK hs0 hs1) hWe.le
    refine this.trans (le_of_eq ?_)
    unfold hom next
    ring

lemma T_hom_eq (H : Hyp γ β R μ) {A : ℝ} (hA : 0 < A) {W : ℝ} (hW : 0 < W) :
    Tμ γ β R μ (hom γ A) W = hom γ (next γ (kapμ γ β R μ) A) W :=
  (T_hom H hA hW).csSup_eq

/-- (iii) `v*` solves the Bellman equation. -/
theorem bellman (H : Hyp γ β R μ) {W : ℝ} (hW : 0 < W) :
    Tμ γ β R μ (hom γ (Astar γ (kapμ γ β R μ))) W = hom γ (Astar γ (kapμ γ β R μ)) W := by
  rw [T_hom_eq H (Astar_pos H.hγ H.hκ0 H.hκ) hW, next_Astar H.hγ H.hκ0 H.hκ]

/-- (iv) Iterates of a homogeneous start stay homogeneous (on `W > 0`). -/
theorem iterate_hom (H : Hyp γ β R μ) {A0 : ℝ} (hA0 : 0 < A0) :
    ∀ n W, 0 < W → (Tμ γ β R μ)^[n] (hom γ A0) W = hom γ (coef γ (kapμ γ β R μ) A0 n) W := by
  intro n
  induction n with
  | zero => intro W _; rfl
  | succ n ih =>
    intro W hW
    rw [Function.iterate_succ_apply']
    have hpos := coef_pos (γ := γ) H.hκ0.le hA0 n
    have e : Tμ γ β R μ ((Tμ γ β R μ)^[n] (hom γ A0)) W =
        Tμ γ β R μ (hom γ (coef γ (kapμ γ β R μ) A0 n)) W := by
      unfold Tμ
      congr 1
      refine image_congr fun s hs => ?_
      unfold objμ
      congr 2
      refine integral_congr_ae ?_
      filter_upwards [H.hpos] with x hx
      exact ih _ (mul_pos (mul_pos (mul_pos hx H.hR) hs.1) hW)
    rw [e, T_hom_eq H hpos hW]
    rfl

/-- (iv) Value iteration converges from every homogeneous start. -/
theorem value_iteration (H : Hyp γ β R μ) {A0 : ℝ} (hA0 : 0 < A0) {W : ℝ} (hW : 0 < W) :
    Tendsto (fun n => (Tμ γ β R μ)^[n] (hom γ A0) W) atTop
      (𝓝 (hom γ (Astar γ (kapμ γ β R μ)) W)) := by
  have h := ((coef_tendsto H.hγ H.hκ0 H.hκ hA0).mul_const (W ^ (1 - γ))).div_const (1 - γ)
  refine h.congr fun n => ?_
  rw [iterate_hom H hA0 n W hW]
  rfl

/-- (iv) The only homogeneous fixed point with positive coefficient is `v*`. -/
theorem unique_hom (H : Hyp γ β R μ) {A : ℝ} (hA : 0 < A) (hfix : Tμ γ β R μ (hom γ A) 1 = hom γ A 1) :
    A = Astar γ (kapμ γ β R μ) := by
  rw [T_hom_eq H hA one_pos] at hfix
  have hne : (1 - γ) ≠ 0 := fun h => H.hγ1 (by linarith)
  unfold hom at hfix
  simp only [Real.one_rpow, mul_one] at hfix
  have hn : next γ (kapμ γ β R μ) A = A := (div_left_inj' hne).mp hfix
  have h := coef_tendsto H.hγ H.hκ0 H.hκ hA
  have hc : ∀ n, coef γ (kapμ γ β R μ) A n = A := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => show next γ _ (coef γ _ A n) = A; rw [ih, hn]
  have hc' : coef γ (kapμ γ β R μ) A = fun _ => A := funext hc
  rw [hc'] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

end CRRAContinuous

end

#print axioms CRRAContinuous.obj_hom
#print axioms CRRAContinuous.T_hom
#print axioms CRRAContinuous.bellman
#print axioms CRRAContinuous.iterate_hom
#print axioms CRRAContinuous.value_iteration
#print axioms CRRAContinuous.unique_hom
