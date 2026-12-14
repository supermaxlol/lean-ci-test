import ForeseenSurplus
import StepSlope

/-! Stage 836: uniqueness of the foreseen-surplus step with several states and increasing returns.

785 settled the one-state case: the step is unique when `Σ_h k_h/(1+γ_h) < 1`, where `k_h` bounds how fast the
ratio `c/a` falls as the anticipated aggregate `A` rises, and the bound is sharp. With several states the optimum
has no closed form. Here:

(i)   `V_eq`: 654's value is `W(x) + γ Σ_t π_t log a_t` with `W(x) = log(y − x) + γ Σ_t π_t log(x + r_t)` and
      `r_t = c_t / a_t`; so the optimum depends on the ratios only.
(ii)  `tang`: `W(z) − W(w) ≤ (z − w) φ(w)` with `φ(w) = γ Σ_t π_t/(w + r_t) − 1/(y − w)`.
(iii) `shift`: if every ratio falls by at most `e ≥ 0` (`r'_t ≥ r_t − e`), the optimal saving rises by at most `e`.
      No closed form and no derivative of the optimum are used: the proof compares `φ` at the two optima.
(iv)  `step_unique_multi`: if each household's ratios fall at most at rate `k_h` in every state
      (`r_ht(A) − r_ht(B) ≤ k_h (B − A)` for `A ≤ B`) and `Σ_h k_h < 1`, the step is unique: at most one
      anticipated aggregate equals the aggregate saved. Ratios may fall, so returns to pooling may increase.

Not claimed: that `Σ_h k_h < 1` is the weakest condition for a given distribution of states (with one state the
weaker `Σ_h k_h/(1+γ_h) < 1` suffices, 785; at `Σ_h k_h/(1+γ_h) = 1` uniqueness fails, 785 `continuum`). -/
noncomputable section
open scoped BigOperators
open Set Finset

namespace StepMultiState

variable {T : Type*} [Fintype T]

/-- The value in ratio form. -/
def W (γ : ℝ) (π r : T → ℝ) (y x : ℝ) : ℝ := Real.log (y - x) + γ * ∑ t, π t * Real.log (x + r t)

/-- Its slope. -/
def φ (γ : ℝ) (π r : T → ℝ) (y x : ℝ) : ℝ := γ * ∑ t, π t / (x + r t) - 1 / (y - x)

/-- (i) 654's value is the ratio form plus a constant. -/
theorem V_eq (γ : ℝ) (π : T → ℝ) {a c : T → ℝ} (ha : ∀ t, 0 < a t) (hc : ∀ t, 0 < c t) (y : ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    ForeseenSurplus.V γ π a c y x = W γ π (fun t => c t / a t) y x + γ * ∑ t, π t * Real.log (a t) := by
  unfold ForeseenSurplus.V W
  have e : ∀ t, Real.log (a t * x + c t) = Real.log (x + c t / a t) + Real.log (a t) := fun t => by
    have h1 : 0 < x + c t / a t := by have := div_pos (hc t) (ha t); linarith
    rw [← Real.log_mul h1.ne' (ha t).ne']
    congr 1; field_simp [(ha t).ne']
  simp_rw [e, mul_add, sum_add_distrib]
  ring

/-- (ii) The tangent bound. -/
theorem tang {γ : ℝ} (hγ : 0 ≤ γ) {π r : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (hr : ∀ t, 0 < r t) {y z w : ℝ}
    (hz : z ∈ Ico (0 : ℝ) y) (hw : w ∈ Ico (0 : ℝ) y) :
    W γ π r y z - W γ π r y w ≤ (z - w) * φ γ π r y w := by
  have hA : 0 < y - w := by linarith [hw.2]
  have hA' : 0 < y - z := by linarith [hz.2]
  have hB : ∀ t, 0 < w + r t := fun t => by linarith [hw.1, hr t]
  have hB' : ∀ t, 0 < z + r t := fun t => by linarith [hz.1, hr t]
  have l1 := Real.log_le_sub_one_of_pos (div_pos hA' hA)
  rw [Real.log_div hA'.ne' hA.ne'] at l1
  have l2 : ∀ t, π t * Real.log (z + r t) - π t * Real.log (w + r t) ≤ (z - w) * (π t / (w + r t)) := by
    intro t
    have l := Real.log_le_sub_one_of_pos (div_pos (hB' t) (hB t))
    rw [Real.log_div (hB' t).ne' (hB t).ne'] at l
    have e : (z + r t) / (w + r t) - 1 = (z - w) / (w + r t) := by field_simp [(hB t).ne']; ring
    rw [e] at l
    rw [← mul_sub]
    calc π t * (Real.log (z + r t) - Real.log (w + r t)) ≤ π t * ((z - w) / (w + r t)) :=
          mul_le_mul_of_nonneg_left l (hπ t)
      _ = (z - w) * (π t / (w + r t)) := by ring
  have hs := sum_le_sum (fun t (_ : t ∈ Finset.univ) => l2 t)
  rw [sum_sub_distrib, ← mul_sum] at hs
  have hs' := mul_le_mul_of_nonneg_left hs hγ
  have e1 : (y - z) / (y - w) - 1 = -((z - w) * (1 / (y - w))) := by field_simp [hA.ne']; ring
  rw [e1] at l1
  unfold W φ
  have : (z - w) * (γ * ∑ t, π t / (w + r t) - 1 / (y - w))
      = γ * ((z - w) * ∑ t, π t / (w + r t)) - (z - w) * (1 / (y - w)) := by ring
  rw [this]
  nlinarith [hs']

/-- An optimal saving. -/
def IsOpt (γ : ℝ) (π r : T → ℝ) (y x : ℝ) : Prop :=
  x ∈ Ico (0 : ℝ) y ∧ ∀ x' ∈ Ico (0 : ℝ) y, W γ π r y x' ≤ W γ π r y x

theorem phi_above {γ : ℝ} (hγ : 0 ≤ γ) {π r : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (hr : ∀ t, 0 < r t) {y x w : ℝ}
    (hx : IsOpt γ π r y x) (hxw : x < w) (hwy : w < y) : φ γ π r y w ≤ 0 := by
  have hw : w ∈ Ico (0 : ℝ) y := ⟨hx.1.1.trans hxw.le, hwy⟩
  have h := tang hγ hπ hr hx.1 hw
  have h2 := hx.2 w hw
  by_contra hc
  push Not at hc
  nlinarith [mul_neg_of_neg_of_pos (sub_neg.2 hxw) hc]

theorem phi_below {γ : ℝ} (hγ : 0 ≤ γ) {π r : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (hr : ∀ t, 0 < r t) {y x v : ℝ}
    (hx : IsOpt γ π r y x) (hv0 : 0 ≤ v) (hvx : v < x) : 0 ≤ φ γ π r y v := by
  have hv : v ∈ Ico (0 : ℝ) y := ⟨hv0, hvx.trans hx.1.2⟩
  have h := tang hγ hπ hr hx.1 hv
  have h2 := hx.2 v hv
  by_contra hc
  push Not at hc
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hvx) hc]

/-- (iii) Strict version of the shift bound. -/
theorem shift_lt {γ : ℝ} (hγ : 0 ≤ γ) {π r r' : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (hr : ∀ t, 0 < r t)
    (hr' : ∀ t, 0 < r' t) {y x x' e : ℝ} (he : 0 < e) (hrr : ∀ t, r t - e ≤ r' t)
    (hx : IsOpt γ π r y x) (hx' : IsOpt γ π r' y x') : x' ≤ x + e := by
  by_contra hc
  push Not at hc
  set v := (x + e + x') / 2
  set w := v - e
  have hvx' : v < x' := by simp only [v]; linarith
  have hxw : x < w := by simp only [w, v]; linarith
  have hwy : w < y := by linarith [hx'.1.2]
  have hv0 : 0 ≤ v := by linarith [hx.1.1]
  have h1 := phi_below hγ hπ hr' hx' hv0 hvx'
  have h2 := phi_above hγ hπ hr hx hxw hwy
  -- compare the slopes
  have hw0 : 0 ≤ w := by linarith [hx.1.1]
  have hterm : ∀ t, π t / (v + r' t) ≤ π t / (w + r t) := fun t => by
    have hp : 0 < w + r t := by linarith [hr t]
    apply div_le_div_of_nonneg_left (hπ t) hp
    simp only [w]; linarith [hrr t]
  have hsum := sum_le_sum (fun t (_ : t ∈ Finset.univ) => hterm t)
  have hyv : 0 < y - v := by linarith [hx'.1.2]
  have hlast : 1 / (y - w) < 1 / (y - v) := one_div_lt_one_div_of_lt hyv (by simp only [w]; linarith)
  have : φ γ π r' y v < φ γ π r y w := by
    unfold φ
    have := mul_le_mul_of_nonneg_left hsum hγ
    linarith
  linarith

/-- (iii) If every ratio falls by at most `e`, saving rises by at most `e`. -/
theorem shift {γ : ℝ} (hγ : 0 ≤ γ) {π r r' : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (hr : ∀ t, 0 < r t)
    (hr' : ∀ t, 0 < r' t) {y x x' e : ℝ} (he : 0 ≤ e) (hrr : ∀ t, r t - e ≤ r' t)
    (hx : IsOpt γ π r y x) (hx' : IsOpt γ π r' y x') : x' ≤ x + e := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have := shift_lt hγ hπ hr hr' (add_pos_of_nonneg_of_pos he hδ) (fun t => by linarith [hrr t]) hx hx'
  linarith

/-- (iv) The step is unique when `Σ_h k_h < 1`. -/
theorem step_unique_multi {Hh : Type*} [Fintype Hh] {γ y k : Hh → ℝ} {π : Hh → T → ℝ}
    {r : Hh → ℝ → T → ℝ} {σ : Hh → ℝ → ℝ}
    (hγ : ∀ h, 0 ≤ γ h) (hπ : ∀ h t, 0 ≤ π h t) (hr : ∀ h A t, 0 < r h A t) (hk : ∀ h, 0 ≤ k h)
    (hK : ∑ h, k h < 1) (hrk : ∀ h A B, A ≤ B → ∀ t, r h A t - r h B t ≤ k h * (B - A))
    (hσ : ∀ h A, IsOpt (γ h) (π h) (r h A) (y h) (σ h A)) {A B : ℝ}
    (hA : ∑ h, σ h A = A) (hB : ∑ h, σ h B = B) : A = B := by
  refine StepSlope.fixed_unique (F := fun A => ∑ h, σ h A) (fun A B hAB => ?_) hA hB
  have hs : ∀ h, σ h B - σ h A ≤ k h * (B - A) := fun h => by
    have := shift (hγ h) (hπ h) (hr h A) (hr h B) (mul_nonneg (hk h) (sub_nonneg.2 hAB.le))
      (fun t => by linarith [hrk h A B hAB.le t]) (hσ h A) (hσ h B)
    linarith
  have hsum := sum_le_sum (fun h (_ : h ∈ Finset.univ) => hs h)
  rw [sum_sub_distrib, ← sum_mul] at hsum
  have := mul_lt_mul_of_pos_right hK (sub_pos.2 hAB)
  show ∑ h, σ h B - ∑ h, σ h A < B - A
  linarith

/-- Optimal savings of 654 are optimal in ratio form. -/
theorem isOpt_of_V {γ : ℝ} {π a c : T → ℝ} (ha : ∀ t, 0 < a t) (hc : ∀ t, 0 < c t) {y x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) y) (hopt : ∀ x' ∈ Ico (0 : ℝ) y, ForeseenSurplus.V γ π a c y x' ≤ ForeseenSurplus.V γ π a c y x) :
    IsOpt γ π (fun t => c t / a t) y x := by
  refine ⟨hx, fun x' hx' => ?_⟩
  have := hopt x' hx'
  rw [V_eq γ π ha hc y hx'.1, V_eq γ π ha hc y hx.1] at this
  linarith

#print axioms StepMultiState.V_eq
#print axioms StepMultiState.tang
#print axioms StepMultiState.phi_above
#print axioms StepMultiState.phi_below
#print axioms StepMultiState.shift_lt
#print axioms StepMultiState.shift
#print axioms StepMultiState.step_unique_multi
#print axioms StepMultiState.isOpt_of_V

end StepMultiState
