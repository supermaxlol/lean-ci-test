import CRRAContinuous

/-! Stage 786 (draft): the LOG saver with a CONTINUOUS shock distribution (ledger item 10, "continuous distributions
for the log reward"), the `γ = 1` companion of stage 770.

Wealth `W > 0`; the saver keeps a fraction `s ∈ (0, 1)`, consumes `(1 − s) W` with reward `log((1 − s) W)`, and next
wealth is `ρ R s W` with the shock `ρ` drawn from any probability measure `μ` with `ρ > 0` almost surely and
`log ρ` integrable (lognormal, gamma, any law on `(0, ∞)` with a finite log-mean `m = ∫ log ρ dμ`). The reward is
unbounded above and below. For log-homogeneous values `A + log W/(1 − β)` the integral factors, so no
measurable-selection theorem is needed:
(i)   `obj_hom`: the objective equals `log W/(1 − β) + log(1 − s) + β/(1 − β) log s + β A + β/(1 − β)(log R + m)`.
(ii)  `T_hom`: the Bellman operator maps `A + log W/(1−β)` to `c₀ + β A + log W/(1−β)` and the sup is attained at
      `s = β` (`bound`: `log(1 − s) + β/(1−β) log s ≤ log(1 − β) + β/(1−β) log β`).
(iii) `bellman`: `v* = A* + log W/(1 − β)`, `A* = c₀/(1 − β)`, solves the Bellman equation.
(iv)  `iterate_hom`, `value_iteration`: from every start `A₀ + log W/(1−β)` (any real `A₀`), value iteration stays
      log-homogeneous and converges to `v*` at every `W > 0` (`coef_sub`: the error is `βⁿ (A₀ − A*)`).
      `unique_hom`: `v*` is the only log-homogeneous fixed point.

Not claimed: 746's price-impact model with continuous shocks (its value is not log-homogeneous; a measurable
selection of maximisers is still needed there, OPEN); value iteration from non-homogeneous starts; a verification
theorem over history-dependent policies with continuous shocks. -/
noncomputable section
open scoped BigOperators
open Set Filter Topology MeasureTheory

namespace LogContinuous

/-- Bellman objective with shock law `μ`. -/
def obj (β R : ℝ) (μ : Measure ℝ) (v : ℝ → ℝ) (W s : ℝ) : ℝ :=
  Real.log ((1 - s) * W) + β * ∫ x, v (x * R * s * W) ∂μ

def T (β R : ℝ) (μ : Measure ℝ) (v : ℝ → ℝ) (W : ℝ) : ℝ := sSup (obj β R μ v W '' Ioo 0 1)

/-- Log-homogeneous values. -/
def lhom (β A W : ℝ) : ℝ := A + Real.log W / (1 - β)

/-- Log-mean of the shock. -/
def m (μ : Measure ℝ) : ℝ := ∫ x, Real.log x ∂μ

def c0 (β R : ℝ) (μ : Measure ℝ) : ℝ :=
  Real.log (1 - β) + β / (1 - β) * (Real.log β + Real.log R + m μ)

def next (β R : ℝ) (μ : Measure ℝ) (A : ℝ) : ℝ := c0 β R μ + β * A

def Astar (β R : ℝ) (μ : Measure ℝ) : ℝ := c0 β R μ / (1 - β)

def coef (β R : ℝ) (μ : Measure ℝ) (A0 : ℝ) (n : ℕ) : ℝ := (next β R μ)^[n] A0

structure Hyp (β R : ℝ) (μ : Measure ℝ) : Prop where
  hβ0 : 0 < β
  hβ1 : β < 1
  hR : 0 < R
  hpos : ∀ᵐ x ∂μ, 0 < x
  hint : Integrable (fun x => Real.log x) μ

variable {β R : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- (i) The integral factors for log-homogeneous values. -/
lemma obj_hom (H : Hyp β R μ) (A : ℝ) {W s : ℝ} (hW : 0 < W) (hs0 : 0 < s) (hs1 : s < 1) :
    obj β R μ (lhom β A) W s = Real.log W / (1 - β) + (Real.log (1 - s) + β / (1 - β) * Real.log s)
      + β * A + β / (1 - β) * (Real.log R + m μ) := by
  have hb : (1 - β) ≠ 0 := (sub_pos.2 H.hβ1).ne'
  have hRsW : 0 < R * s * W := mul_pos (mul_pos H.hR hs0) hW
  have hae : (fun x => lhom β A (x * R * s * W)) =ᵐ[μ]
      fun x => (A + Real.log (R * s * W) / (1 - β)) + Real.log x / (1 - β) := by
    filter_upwards [H.hpos] with x hx
    unfold lhom
    rw [show x * R * s * W = x * (R * s * W) by ring, Real.log_mul hx.ne' hRsW.ne']
    ring
  have hI : ∫ x, lhom β A (x * R * s * W) ∂μ = (A + Real.log (R * s * W) / (1 - β)) + m μ / (1 - β) := by
    rw [integral_congr_ae hae, integral_add (integrable_const _) (H.hint.div_const _), integral_div]
    simp [m]
  unfold obj
  rw [hI, Real.log_mul (sub_pos.2 hs1).ne' hW.ne', Real.log_mul (mul_pos H.hR hs0).ne' hW.ne',
    Real.log_mul H.hR.ne' hs0.ne']
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
/-- (ii) The one-dimensional bound, attained at `s = β`. -/
lemma bound (H : Hyp β R μ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Real.log (1 - s) + β / (1 - β) * Real.log s ≤ Real.log (1 - β) + β / (1 - β) * Real.log β := by
  have h1β : 0 < 1 - β := sub_pos.2 H.hβ1
  have h1s : 0 < 1 - s := sub_pos.2 hs1
  have e1 : Real.log (1 - s) - Real.log (1 - β) ≤ (1 - s) / (1 - β) - 1 := by
    rw [← Real.log_div h1s.ne' h1β.ne']; exact Real.log_le_sub_one_of_pos (div_pos h1s h1β)
  have e2 : Real.log s - Real.log β ≤ s / β - 1 := by
    rw [← Real.log_div hs0.ne' H.hβ0.ne']; exact Real.log_le_sub_one_of_pos (div_pos hs0 H.hβ0)
  have hb : 0 ≤ β / (1 - β) := div_nonneg H.hβ0.le h1β.le
  have e3 := mul_le_mul_of_nonneg_left e2 hb
  have z : (1 - s) / (1 - β) - 1 + β / (1 - β) * (s / β - 1) = 0 := by
    have n1 : (1 - β) ≠ 0 := h1β.ne'
    have n2 : β ≠ 0 := H.hβ0.ne'
    field_simp; ring
  nlinarith

/-- (ii) Log-homogeneous values map to log-homogeneous values; the supremum is attained at `s = β`. -/
theorem T_hom (H : Hyp β R μ) (A : ℝ) {W : ℝ} (hW : 0 < W) :
    IsGreatest (obj β R μ (lhom β A) W '' Ioo 0 1) (lhom β (next β R μ A) W) := by
  have hb : (1 - β) ≠ 0 := (sub_pos.2 H.hβ1).ne'
  refine ⟨⟨β, ⟨H.hβ0, H.hβ1⟩, ?_⟩, ?_⟩
  · rw [obj_hom H A hW H.hβ0 H.hβ1]; unfold lhom next c0; field_simp; ring
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rw [obj_hom H A hW hs0 hs1]
    have := bound H hs0 hs1
    have e : lhom β (next β R μ A) W = Real.log W / (1 - β)
        + (Real.log (1 - β) + β / (1 - β) * Real.log β) + β * A + β / (1 - β) * (Real.log R + m μ) := by
      unfold lhom next c0; field_simp; ring
    rw [e]; linarith

lemma T_hom_eq (H : Hyp β R μ) (A : ℝ) {W : ℝ} (hW : 0 < W) :
    T β R μ (lhom β A) W = lhom β (next β R μ A) W :=
  (T_hom H A hW).csSup_eq

omit [IsProbabilityMeasure μ] in
lemma next_Astar (H : Hyp β R μ) : next β R μ (Astar β R μ) = Astar β R μ := by
  have hb : (1 - β) ≠ 0 := (sub_pos.2 H.hβ1).ne'
  unfold next Astar; field_simp; ring

/-- (iii) `v*` solves the Bellman equation. -/
theorem bellman (H : Hyp β R μ) {W : ℝ} (hW : 0 < W) :
    T β R μ (lhom β (Astar β R μ)) W = lhom β (Astar β R μ) W := by
  rw [T_hom_eq H _ hW, next_Astar H]

/-- (iv) Iterates of a log-homogeneous start stay log-homogeneous (on `W > 0`). -/
theorem iterate_hom (H : Hyp β R μ) (A0 : ℝ) :
    ∀ n W, 0 < W → (T β R μ)^[n] (lhom β A0) W = lhom β (coef β R μ A0 n) W := by
  intro n
  induction n with
  | zero => intro W _; rfl
  | succ n ih =>
    intro W hW
    rw [Function.iterate_succ_apply']
    have e : T β R μ ((T β R μ)^[n] (lhom β A0)) W = T β R μ (lhom β (coef β R μ A0 n)) W := by
      unfold T
      congr 1
      refine image_congr fun s hs => ?_
      unfold obj
      congr 2
      refine integral_congr_ae ?_
      filter_upwards [H.hpos] with x hx
      exact ih _ (mul_pos (mul_pos (mul_pos hx H.hR) hs.1) hW)
    rw [e, T_hom_eq H _ hW]
    unfold coef
    rw [Function.iterate_succ_apply']

omit [IsProbabilityMeasure μ] in
/-- (iv) The coefficient error contracts by `β` each step. -/
lemma coef_sub (H : Hyp β R μ) (A0 : ℝ) (n : ℕ) :
    coef β R μ A0 n - Astar β R μ = β ^ n * (A0 - Astar β R μ) := by
  induction n with
  | zero => simp [coef]
  | succ n ih =>
    unfold coef at ih ⊢
    rw [Function.iterate_succ_apply', pow_succ]
    have e : next β R μ ((next β R μ)^[n] A0) - Astar β R μ
        = β * ((next β R μ)^[n] A0 - Astar β R μ) := by
      conv_lhs => rw [← next_Astar H]
      unfold next; ring
    rw [e, ih]; ring

/-- (iv) Value iteration converges from every log-homogeneous start. -/
theorem value_iteration (H : Hyp β R μ) (A0 : ℝ) {W : ℝ} (hW : 0 < W) :
    Tendsto (fun n => (T β R μ)^[n] (lhom β A0) W) atTop (𝓝 (lhom β (Astar β R μ) W)) := by
  have hp : Tendsto (fun n : ℕ => β ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one H.hβ0.le H.hβ1
  have h : Tendsto (fun n : ℕ => Astar β R μ + β ^ n * (A0 - Astar β R μ) + Real.log W / (1 - β)) atTop
      (𝓝 (Astar β R μ + 0 * (A0 - Astar β R μ) + Real.log W / (1 - β))) :=
    ((tendsto_const_nhds.add (hp.mul_const _))).add tendsto_const_nhds
  rw [zero_mul, add_zero] at h
  refine h.congr fun n => ?_
  rw [iterate_hom H A0 n W hW]
  unfold lhom
  have := coef_sub H A0 n
  linarith

/-- (iv) The only log-homogeneous fixed point is `v*`. -/
theorem unique_hom (H : Hyp β R μ) {A : ℝ} (hfix : T β R μ (lhom β A) 1 = lhom β A 1) :
    A = Astar β R μ := by
  rw [T_hom_eq H A one_pos] at hfix
  unfold lhom at hfix
  have hn : next β R μ A = A := by linarith
  have hb : (1 - β) ≠ 0 := (sub_pos.2 H.hβ1).ne'
  unfold next at hn
  unfold Astar
  field_simp
  linarith

#print axioms LogContinuous.obj_hom
#print axioms LogContinuous.bound
#print axioms LogContinuous.T_hom
#print axioms LogContinuous.bellman
#print axioms LogContinuous.iterate_hom
#print axioms LogContinuous.coef_sub
#print axioms LogContinuous.value_iteration
#print axioms LogContinuous.unique_hom

end LogContinuous

end
