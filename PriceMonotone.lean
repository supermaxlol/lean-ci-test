import FailurePricing

/-! Stage 558 (draft): the price of a risky project rises with its success probability.

Stage 556 finds a clearing price `q ∈ (0, π X)` for a project that fails with probability `1 − π`. Here:

(i) `clear_iff`: `a* = 1` exactly when `h π q = q (X − q) − W (π X − q) = 0`.
(ii) `price_rises`: if `π < π'` and `q`, `q'` clear at `π`, `π'` (each below its expected payoff), then `q < q'`:
     a safer project sells for more.

Status: PROVED for stage 556's economy (one project, log utility, representative household). -/
noncomputable section
open Set

namespace PriceMonotone
open FailurePricing

/-- Clearing gap. -/
def gap (π W X q : ℝ) : ℝ := q * (X - q) - W * (π * X - q)

/-- (i) Clearing in terms of the gap. -/
theorem clear_iff {π W X q : ℝ} (hq : 0 < q) (hXq : q < X) :
    astar π W X q = 1 ↔ gap π W X q = 0 := by
  have : 0 < q * (X - q) := mul_pos hq (by linarith)
  unfold astar gap
  rw [div_eq_one_iff_eq this.ne']
  constructor <;> intro h <;> linarith

/-- (ii) Higher success probability, higher clearing price. -/
theorem price_rises {π π' W X q q' : ℝ} (hW : 0 < W) (hX : 0 < X) (hππ : π < π')
    (hq : 0 < q) (hqπ : q < π * X) (_hq' : 0 < q') (hqπ' : q' < π' * X)
    (h : gap π W X q = 0) (h' : gap π' W X q' = 0) (hπ' : π' < 1) : q < q' := by
  by_contra hle
  push Not at hle
  have hneg : gap π' W X q < 0 := by
    have : gap π' W X q = gap π W X q - W * (π' - π) * X := by unfold gap; ring
    rw [this, h]; nlinarith [mul_pos hW (sub_pos.2 hππ)]
  have hπ0 : 0 < π := by
    by_contra hc; push Not at hc; nlinarith
  have hend : 0 < gap π' W X (π' * X) := by
    have e : gap π' W X (π' * X) = (π' * X) * (X * (1 - π')) := by unfold gap; ring
    rw [e]
    exact mul_pos (mul_pos (by linarith) hX) (mul_pos hX (by linarith))
  have hqX : q < π' * X := by nlinarith
  have chord : (π' * X - q') * gap π' W X q
      = (π' * X - q) * gap π' W X q' + (q - q') * gap π' W X (π' * X)
        + (π' * X - q') * (q - q') * (π' * X - q) := by unfold gap; ring
  rw [h'] at chord
  have h1 : 0 < π' * X - q' := by linarith
  have h2 : 0 ≤ (q - q') * gap π' W X (π' * X) := mul_nonneg (by linarith) hend.le
  have h3 : 0 ≤ (π' * X - q') * (q - q') * (π' * X - q) :=
    mul_nonneg (mul_nonneg h1.le (by linarith)) (by linarith)
  nlinarith [mul_neg_of_pos_of_neg h1 hneg]

end PriceMonotone

end

#print axioms PriceMonotone.clear_iff
#print axioms PriceMonotone.price_rises
