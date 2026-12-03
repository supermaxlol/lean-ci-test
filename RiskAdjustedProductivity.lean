import RuleProductivity
import Mathlib.Analysis.SpecificLimits.Basic

/-! Stage 461 (draft): rule-dependent productivity with risk-averse contributors, and the
stationary infinite horizon.

Stage 460 had risk-neutral contributors, for whom pro rata (`α = 1`) maximises surplus. Here
(as in stage 454) a household bearing fraction `α` of its contribution's risk pays a risk cost
`v α² c²/2` and contributes `c* = θα/(κ + vα²)`. Risk-adjusted surplus per household is

  `rsurplus(α) = θ c − κ c²/2 − v α² c²/2 = θ²α(2−α)/(2(κ + vα²))`   (`rs_closed`).

(i) `rs_no_risk`: with `v = 0` this is stage 460's surplus.
(ii) `rs_beats_pro_rata`: if `v > 0` there are better rules than pro rata: every `α < 1` with
     `κ(1−α) < 2vα` (i.e. `α > κ/(κ+2v)`) gives strictly higher risk-adjusted surplus than
     `α = 1`. Exactly: `rs(α) − rs(1)` has the sign of `(1−α)(2vα − κ(1−α))`.
(iii) `rs_not_beat`: conversely if `α ≤ 1` and `2vα ≤ κ(1−α)`, `α` does no better than pro rata.
(iv) `rs_example`: `θ = κ = 1`, `v = 4`, `n = 2`: equal split gives 3/16 against 1/10 under
     pro rata. Risk sharing reverses stage 460's ranking.
(v) `discounted_total`, `discounted_rank`: in a stationary economy with discount `β ∈ [0,1)`,
    the discounted total of a constant per-period surplus `s` is `s/(1−β)`, and any strict
    per-period ranking of rules carries over to the infinite horizon.

So whether pro rata maximises output depends on how much risk contributors bear: with
risk-neutral contributors it does (460); with enough risk aversion partial sharing does better.
The size of `v` is an empirical matter.

Not proved: the infinite horizon WITH feedback (rules that change holdings, which change later
contributions); here the per-period surplus is stationary. -/
noncomputable section

namespace RiskAdjustedProductivity

def cstar (θ κ v α : ℝ) : ℝ := θ * α / (κ + v * α ^ 2)

def rsurplus (θ κ v α : ℝ) : ℝ :=
  θ * cstar θ κ v α - κ * cstar θ κ v α ^ 2 / 2 - v * α ^ 2 * cstar θ κ v α ^ 2 / 2

theorem rs_closed {θ κ v : ℝ} (hκ : 0 < κ) (hv : 0 ≤ v) (α : ℝ) :
    rsurplus θ κ v α = θ ^ 2 * α * (2 - α) / (2 * (κ + v * α ^ 2)) := by
  have : 0 < κ + v * α ^ 2 := by positivity
  unfold rsurplus cstar; field_simp; ring

theorem rs_no_risk {θ κ : ℝ} (hκ : 0 < κ) (α : ℝ) :
    rsurplus θ κ 0 α = RuleProductivity.surplus θ κ α := by
  rw [rs_closed hκ le_rfl, RuleProductivity.surplus_at_best hκ]; simp

theorem rs_beats_pro_rata {θ κ v α : ℝ} (hθ : θ ≠ 0) (hκ : 0 < κ) (hv : 0 ≤ v) (hα : α < 1)
    (hlo : κ * (1 - α) < 2 * v * α) : rsurplus θ κ v 1 < rsurplus θ κ v α := by
  have hα0 : 0 < α := by
    by_contra h
    have h' : α ≤ 0 := not_lt.1 h
    nlinarith [mul_nonneg hv (neg_nonneg.2 h')]
  rw [rs_closed hκ hv, rs_closed hκ hv, div_lt_div_iff₀ (by positivity) (by positivity)]
  have hθ2 : 0 < θ ^ 2 := by positivity
  have key : 0 < (1 - α) * (2 * v * α - κ * (1 - α)) := mul_pos (by linarith) (by linarith)
  nlinarith [mul_pos hθ2 key]

theorem rs_not_beat {θ κ v α : ℝ} (hκ : 0 < κ) (hv : 0 ≤ v) (hα : α ≤ 1)
    (hhi : 2 * v * α ≤ κ * (1 - α)) : rsurplus θ κ v α ≤ rsurplus θ κ v 1 := by
  have hden : 0 < κ + v * α ^ 2 := by positivity
  rw [rs_closed hκ hv, rs_closed hκ hv, div_le_div_iff₀ (by positivity) (by positivity)]
  have hθ2 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have key : 0 ≤ (1 - α) * (κ * (1 - α) - 2 * v * α) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hθ2 key]

theorem rs_example :
    rsurplus 1 1 4 (ConvexContribution.alpha 0 2) = 3 / 16 ∧
      rsurplus 1 1 4 (ConvexContribution.alpha 1 2) = 1 / 10 := by
  constructor <;> norm_num [rsurplus, cstar, ConvexContribution.alpha]

theorem discounted_total {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (s : ℝ) :
    ∑' t : ℕ, β ^ t * s = s / (1 - β) := by
  rw [tsum_mul_right, tsum_geometric_of_lt_one h0 h1]; ring

theorem discounted_rank {β a b : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) (hab : a < b) :
    ∑' t : ℕ, β ^ t * a < ∑' t : ℕ, β ^ t * b := by
  rw [discounted_total h0 h1, discounted_total h0 h1]
  exact (div_lt_div_iff_of_pos_right (by linarith)).2 hab

end RiskAdjustedProductivity

#print axioms RiskAdjustedProductivity.rs_closed
#print axioms RiskAdjustedProductivity.rs_no_risk
#print axioms RiskAdjustedProductivity.rs_beats_pro_rata
#print axioms RiskAdjustedProductivity.rs_not_beat
#print axioms RiskAdjustedProductivity.rs_example
#print axioms RiskAdjustedProductivity.discounted_total
#print axioms RiskAdjustedProductivity.discounted_rank
