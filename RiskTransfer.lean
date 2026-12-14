import ShockIncidence

/-! Stage 808 : ownership moves revenue risk to the investor; it does not remove it.

The honest counterpart of 807. Debt with face `D ≥ 0` pays the investor `min D r`; ownership with share
`α ∈ (0, 1]` pays `α r`. With `t = D / α`:

(i)   `low_states`: in every state with `0 ≤ r ≤ t` debt pays the investor at least as much as ownership;
(ii)  `high_states`: in every state with `r ≥ t` ownership pays at least as much. The difference
      `min D r − α r` crosses zero once, from above, at `t`.
(iii) `low_strict`: when `0 < r < D` and `α < 1`, ownership pays the investor strictly less than debt, which in that
      state takes all of the revenue.
(iv)  `owner_low`, `owner_floor`: the enterprise's owner keeps `max (r − D) 0` under debt and `(1 − α) r` under
      ownership: the owner is never worse off under ownership in states with `r ≤ D`, and keeps a positive amount
      whenever `r > 0` and `α < 1`, while under debt it keeps nothing in every state with `r ≤ D`.
(v)   `investor_total`, `zero_state`: both contracts split `r` exactly, and when `r = 0` both pay nothing: the bottom
      state's loss is borne by whoever holds the claim.

So at equal expected value (807 (iii)) debt protects the investor in bad states and ownership protects the owner;
the shortfall that debt leaves for the owner, the creditor or the public under ownership is shared in proportion. -/
noncomputable section

namespace RiskTransfer

theorem low_states {α D r : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hr : 0 ≤ r) (ht : r ≤ D / α) :
    α * r ≤ min D r := by
  have hαr : α * r ≤ D := by
    have := mul_le_mul_of_nonneg_left ht hα.le
    rwa [mul_div_cancel₀ D hα.ne'] at this
  exact le_min hαr (by nlinarith)

theorem high_states {α D r : ℝ} (hα : 0 < α) (ht : D / α ≤ r) : min D r ≤ α * r := by
  have hαr : D ≤ α * r := by
    have := mul_le_mul_of_nonneg_left ht hα.le
    rwa [mul_div_cancel₀ D hα.ne'] at this
  exact le_trans (min_le_left _ _) hαr

theorem low_strict {α D r : ℝ} (hα1 : α < 1) (hr : 0 < r) (hrD : r < D) : α * r < min D r := by
  rw [min_eq_right hrD.le]; nlinarith

theorem owner_low {α D r : ℝ} (hα1 : α ≤ 1) (hr : 0 ≤ r) (hrD : r ≤ D) :
    max (r - D) 0 ≤ (1 - α) * r := by
  rw [max_eq_right (by linarith)]; nlinarith

theorem owner_floor {α r : ℝ} (hα1 : α < 1) (hr : 0 < r) : 0 < (1 - α) * r :=
  mul_pos (by linarith) hr

theorem investor_total (α D r : ℝ) :
    min D r + max (r - D) 0 = r ∧ α * r + (1 - α) * r = r :=
  ⟨ShockIncidence.debt_split D r, by ring⟩

theorem zero_state {α D : ℝ} (hD : 0 ≤ D) : min D 0 = 0 ∧ α * 0 = 0 :=
  ⟨min_eq_right hD, mul_zero α⟩

#print axioms RiskTransfer.low_states
#print axioms RiskTransfer.high_states
#print axioms RiskTransfer.low_strict
#print axioms RiskTransfer.owner_low
#print axioms RiskTransfer.owner_floor
#print axioms RiskTransfer.investor_total
#print axioms RiskTransfer.zero_state

end RiskTransfer
