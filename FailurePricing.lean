import Mathlib

/-! Stage 556 (draft): an equilibrium that prices project failure.

Stage 552 adds failure states to the accounts but leaves open an equilibrium in which holdings price failure. Here is
the simplest such economy. A project pays `X > 0` on success (probability `π`) and nothing on failure. Households with
log utility and total wealth `W` hold shares `a` at price `q` and keep the rest as cash (no interest: cash pays one in
both states). Final wealth is `W − q a + a X` on success and `W − q a` on failure.

(i) `demand_optimal`: for `0 < q < π X`, the holding `a* = W (π X − q) / (q (X − q))` maximises expected log wealth over
    all holdings that keep wealth positive in both states.
(ii) `clearing_exists`: some price `q ∈ (0, π X)` makes `a* = 1` (one share outstanding).
(iii) `discount`: at that price `q < π X`: the share sells below its expected payoff, by a margin that comes from the
      failure risk borne by owners, not from any interest rate.
(iv) `pi_raises_demand`: at a given price, demand rises with the success probability.

Status: PROVED for one project, two outcomes, log utility, a representative household. Several projects and CRRA are not covered
(disagreeing households: stage 562 `BeliefAggregation`; price rising with `π`: stage 558 `PriceMonotone`); embedding this into stage 524 remains OPEN. -/
noncomputable section
open Set

namespace FailurePricing

/-- Expected log final wealth. -/
def V (π W X q a : ℝ) : ℝ := π * Real.log (W - q * a + a * X) + (1 - π) * Real.log (W - q * a)

/-- Optimal holding. -/
def astar (π W X q : ℝ) : ℝ := W * (π * X - q) / (q * (X - q))

/-- (i) The holding `a*` is optimal. -/
theorem demand_optimal {π W X q : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hW : 0 < W) (hX : 0 < X)
    (hq : 0 < q) (hqX : q < π * X) {a : ℝ} (hs : 0 < W - q * a + a * X) (hf : 0 < W - q * a) :
    V π W X q a ≤ V π W X q (astar π W X q) := by
  have hXq : 0 < X - q := by nlinarith
  set cs := W * π * X / q with hcs
  set cf := W * (1 - π) * X / (X - q) with hcf
  have hcs0 : 0 < cs := by positivity
  have hcf0 : 0 < cf := div_pos (mul_pos (mul_pos hW (by linarith)) hX) hXq
  have es : W - q * astar π W X q + astar π W X q * X = cs := by
    unfold astar; rw [hcs]; field_simp; ring
  have ef : W - q * astar π W X q = cf := by
    unfold astar; rw [hcf]; field_simp; ring
  unfold V
  rw [es, ef]
  have l1 := Real.log_le_sub_one_of_pos (div_pos hs hcs0)
  have l2 := Real.log_le_sub_one_of_pos (div_pos hf hcf0)
  rw [Real.log_div hs.ne' hcs0.ne'] at l1
  rw [Real.log_div hf.ne' hcf0.ne'] at l2
  have key : π * ((W - q * a + a * X) / cs - 1) + (1 - π) * ((W - q * a) / cf - 1) = 0 := by
    rw [hcs, hcf]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left l1 hπ0.le, mul_le_mul_of_nonneg_left l2 (by linarith : (0:ℝ) ≤ 1 - π)]

/-- (ii) A clearing price exists in `(0, π X)`. -/
theorem clearing_exists {π W X : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hW : 0 < W) (hX : 0 < X) :
    ∃ q ∈ Ioo 0 (π * X), astar π W X q = 1 := by
  let h : ℝ → ℝ := fun q => q * (X - q) - W * (π * X - q)
  have hc : ContinuousOn h (Icc 0 (π * X)) := by fun_prop
  have h0 : h 0 < 0 := by simp only [h]; nlinarith [mul_pos hπ0 hX]
  have h1 : 0 < h (π * X) := by
    simp only [h]; have : 0 < 1 - π := by linarith
    nlinarith [mul_pos (mul_pos hπ0 hX) (mul_pos this hX)]
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Ioo (by positivity : (0:ℝ) ≤ π * X) hc ⟨h0, h1⟩
  refine ⟨q, hq, ?_⟩
  have hqp := hq.1
  have hXq : 0 < X - q := by nlinarith [hq.2]
  simp only [h] at hq0
  unfold astar
  rw [div_eq_one_iff_eq (by positivity)]
  linarith

/-- (iii) The clearing price is below the expected payoff. -/
theorem discount {π W X : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) (hW : 0 < W) (hX : 0 < X) :
    ∃ q, 0 < q ∧ q < π * X ∧ astar π W X q = 1 := by
  obtain ⟨q, hq, h⟩ := clearing_exists hπ0 hπ1 hW hX
  exact ⟨q, hq.1, hq.2, h⟩

/-- (iv) Demand rises with the success probability. -/
theorem pi_raises_demand {π π' W X q : ℝ} (hW : 0 < W) (hq : 0 < q) (hqX : q < X) (hX : 0 < X)
    (hππ : π < π') : astar π W X q < astar π' W X q := by
  unfold astar
  have hXq : 0 < X - q := by linarith
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hππ hX) hW]

end FailurePricing

end

#print axioms FailurePricing.demand_optimal
#print axioms FailurePricing.clearing_exists
#print axioms FailurePricing.discount
#print axioms FailurePricing.pi_raises_demand
