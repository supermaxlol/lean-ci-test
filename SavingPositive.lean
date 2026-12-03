import ForeseenSurplus

/-! Stage 664 (draft): when is the foreseen-surplus saving positive? (654's open item "A > 0 not derived".)

In stage 654 a household with income `y > 0` saves `x ∈ [0, y)` to maximise
`V x = log(y − x) + γ Σ π_t log(a_t x + c_t)` with `a_t, c_t > 0`. Let `D = γ Σ π_t a_t / c_t` (the marginal
future value of the first unit saved, per unit of present value `1/y`).

(i)   `saving_zero`: if `D ≤ 1/y` then `0` is optimal (tangent bounds `log u − log v ≤ u/v − 1`), and by 654's
      `opt_unique` it is the only optimum.
(ii)  `saving_pos`: if `D > 1/y` then every optimum is strictly positive (lower bounds `log u − log v ≥ 1 − v/u`
      give `V x − V 0 ≥ x · b x` with `b` continuous, `b 0 = D − 1/y > 0`).
(iii) `agg_pos`: in 654's cycle, if at the anticipated aggregate some household has `γ Σ π a/c > 1/y`, the
      aggregate saved is positive, so 510's `Good` (`A > 0`) holds at the fixed point.

So the exact criterion is `γ Σ_t π_t a_t / c_t > 1 / y` for some household: saving is positive iff the first unit
saved is worth more tomorrow than today. It always holds when foreseen outside income `c` is small.
No derivatives are used. Status: PROVED ON PAPER, Lean draft not yet compiled. -/
noncomputable section
open Set Finset Filter Topology

namespace SavingPositive
open ForeseenSurplus

variable {T : Type*} [Fintype T]

/-- `log u − log v ≤ u/v − 1`. -/
lemma log_sub_le {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : Real.log u - Real.log v ≤ u / v - 1 := by
  rw [← Real.log_div hu.ne' hv.ne']; exact Real.log_le_sub_one_of_pos (div_pos hu hv)

/-- `1 − v/u ≤ log u − log v`. -/
lemma log_sub_ge {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 1 - v / u ≤ Real.log u - Real.log v := by
  have := log_sub_le hv hu
  linarith

/-- (i) Weak first-unit value: zero saving is optimal. -/
theorem saving_zero {γ : ℝ} (hγ : 0 ≤ γ) {π a c : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (ha : ∀ t, 0 < a t)
    (hc : ∀ t, 0 < c t) {y : ℝ} (hy : 0 < y) (hD : γ * ∑ t, π t * (a t / c t) ≤ 1 / y) :
    ∀ x ∈ Ico (0 : ℝ) y, V γ π a c y x ≤ V γ π a c y 0 := by
  intro x hx
  have hyx : 0 < y - x := sub_pos.2 hx.2
  have h1 : Real.log (y - x) - Real.log y ≤ -(x / y) := by
    have := log_sub_le hyx hy
    rw [sub_div, div_self hy.ne'] at this; linarith
  have h2 : ∀ t, Real.log (a t * x + c t) - Real.log (c t) ≤ x * (a t / c t) := fun t => by
    have := log_sub_le (by nlinarith [ha t, hc t, hx.1] : 0 < a t * x + c t) (hc t)
    rw [add_div, div_self (hc t).ne'] at this
    have e : a t * x / c t = x * (a t / c t) := by ring
    linarith
  have hsum : γ * ∑ t, π t * Real.log (a t * x + c t) - γ * ∑ t, π t * Real.log (a t * 0 + c t)
      ≤ x * (γ * ∑ t, π t * (a t / c t)) := by
    rw [← mul_sub, ← sum_sub_distrib, mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun t _ => ?_
    simp only [mul_zero, zero_add]
    rw [← mul_sub]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 t) (hπ t)) hγ
    nlinarith [this]
  have hxD : x * (γ * ∑ t, π t * (a t / c t)) ≤ x / y := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hD hx.1
  unfold V
  rw [sub_zero]
  linarith

/-- (i) and 654: zero is then the unique optimum. -/
theorem saving_zero_unique {γ : ℝ} (hγ : 0 ≤ γ) {π a c : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (ha : ∀ t, 0 < a t)
    (hc : ∀ t, 0 < c t) {y : ℝ} (hy : 0 < y) (hD : γ * ∑ t, π t * (a t / c t) ≤ 1 / y) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) y) (hm : ∀ x' ∈ Ico (0 : ℝ) y, V γ π a c y x' ≤ V γ π a c y x) : x = 0 :=
  opt_unique hγ hπ ha hc hx ⟨le_rfl, hy⟩ hm (saving_zero hγ hπ ha hc hy hD)

/-- The lower bracket `b x` with `V x − V 0 ≥ x · b x`. -/
def b (γ : ℝ) (π a c : T → ℝ) (y x : ℝ) : ℝ := -(1 / (y - x)) + γ * ∑ t, π t * (a t / (a t * x + c t))

lemma gain_ge {γ : ℝ} (hγ : 0 ≤ γ) {π a c : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (ha : ∀ t, 0 < a t)
    (hc : ∀ t, 0 < c t) {y x : ℝ} (hx : x ∈ Ico (0 : ℝ) y) :
    x * b γ π a c y x ≤ V γ π a c y x - V γ π a c y 0 := by
  have hyx : 0 < y - x := sub_pos.2 hx.2
  have hy : 0 < y := hx.1.trans_lt hx.2
  have h1 : -(x / (y - x)) ≤ Real.log (y - x) - Real.log y := by
    have := log_sub_ge hyx hy
    have e : 1 - y / (y - x) = -(x / (y - x)) := by field_simp; ring
    linarith
  have h2 : ∀ t, x * (a t / (a t * x + c t)) ≤ Real.log (a t * x + c t) - Real.log (c t) := fun t => by
    have hp : 0 < a t * x + c t := by nlinarith [ha t, hc t, hx.1]
    have := log_sub_ge hp (hc t)
    have e : 1 - c t / (a t * x + c t) = x * (a t / (a t * x + c t)) := by field_simp; ring
    linarith
  have hsum : x * (γ * ∑ t, π t * (a t / (a t * x + c t)))
      ≤ γ * ∑ t, π t * Real.log (a t * x + c t) - γ * ∑ t, π t * Real.log (a t * 0 + c t) := by
    rw [← mul_sub, ← sum_sub_distrib, mul_left_comm, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) hγ
    simp only [mul_zero, zero_add]
    rw [← mul_sub, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h2 t) (hπ t)
  unfold V b
  rw [sub_zero, mul_add, mul_neg, ← mul_div_assoc, mul_one]
  linarith

/-- (ii) Strong first-unit value: every optimum is positive. -/
theorem saving_pos {γ : ℝ} (hγ : 0 ≤ γ) {π a c : T → ℝ} (hπ : ∀ t, 0 ≤ π t) (ha : ∀ t, 0 < a t)
    (hc : ∀ t, 0 < c t) {y : ℝ} (hy : 0 < y) (hD : 1 / y < γ * ∑ t, π t * (a t / c t)) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) y) (hm : ∀ x' ∈ Ico (0 : ℝ) y, V γ π a c y x' ≤ V γ π a c y x) : 0 < x := by
  -- `b` is continuous at `0` with `b 0 > 0`
  have hcont : ContinuousAt (b γ π a c y) 0 := by
    unfold b
    refine ((continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using hy.ne')).neg).add
      (continuousAt_const.mul (continuousAt_finset_sum fun t _ => continuousAt_const.mul
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id |>.add continuousAt_const)
          (by simpa using (hc t).ne'))))
  have hb0 : 0 < b γ π a c y 0 := by
    unfold b; simp only [sub_zero, mul_zero, zero_add]; linarith
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < b γ π a c y z ∧ z < y :=
    nhdsWithin_le_nhds ((hcont.eventually (lt_mem_nhds hb0)).and (gt_mem_nhds hy))
  obtain ⟨z, ⟨hbz, hzy⟩, hz0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hzI : z ∈ Ico (0 : ℝ) y := ⟨le_of_lt hz0, hzy⟩
  have hgain : V γ π a c y 0 < V γ π a c y z := by
    have := gain_ge hγ hπ ha hc hzI
    nlinarith [mul_pos (show (0 : ℝ) < z from hz0) hbz]
  rcases hx.1.lt_or_eq with h | h
  · exact h
  · exfalso
    have := hm z hzI
    rw [← h] at this
    linarith

/-- (iii) The aggregate saved at a fixed point is positive when one household values the first unit enough. -/
theorem agg_pos {Hh : Type*} [Fintype Hh] {σ : Hh → ℝ → ℝ} {A : ℝ} (hσ0 : ∀ h, 0 ≤ σ h A)
    {h : Hh} (hh : 0 < σ h A) : 0 < ∑ k, σ k A :=
  lt_of_lt_of_le hh (single_le_sum (fun k _ => hσ0 k) (mem_univ h))

/-- (iii) combined: if `σ h A` is household `h`'s optimum and its first-unit value beats `1/y`, the aggregate
is positive. -/
theorem agg_pos_of_D {Hh : Type*} [Fintype Hh] {γ : Hh → ℝ} {π : T → ℝ} {a c : Hh → T → ℝ} {y : Hh → ℝ}
    {σ : Hh → ℝ → ℝ} {A : ℝ} (hσ : ∀ k, σ k A ∈ Ico (0 : ℝ) (y k)) (hγ : ∀ k, 0 ≤ γ k) (hπ : ∀ t, 0 ≤ π t)
    (ha : ∀ k t, 0 < a k t) (hc : ∀ k t, 0 < c k t)
    (hopt : ∀ k, ∀ x' ∈ Ico (0 : ℝ) (y k), V (γ k) π (a k) (c k) (y k) x' ≤ V (γ k) π (a k) (c k) (y k) (σ k A))
    {h : Hh} (hD : 1 / y h < γ h * ∑ t, π t * (a h t / c h t)) : 0 < ∑ k, σ k A :=
  agg_pos (fun k => (hσ k).1)
    (saving_pos (hγ h) hπ (ha h) (hc h) ((hσ h).1.trans_lt (hσ h).2) hD (hσ h) (hopt h))

end SavingPositive

end

#print axioms SavingPositive.saving_zero_unique
#print axioms SavingPositive.saving_pos
#print axioms SavingPositive.agg_pos_of_D
