/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CapitalOutput
import ComputeCapitalTransition

/-!
# Autonomous capital investment (Stage 1422)

Roadmap 1417--1466, Milestone 22 (1422--1426), Stage 1422:
autonomous-system-directed investment and capital allocation. The
milestone's target is that the productive system maintains and
replaces its own machinery, infrastructure and computational
capacity; automation is not modelled as a costless, permanently
available input. This stage derives where a given investment budget
goes. Where the budget comes from is Stage 1425; what wear does to
the stock is Stage 1423.

The restricted layer is one allocation decision. A budget `I` is
split between autonomous capital `x` and conventional capital
`I - x`, at supplied gross returns `rA` and `rH`, with a convex
concentration cost `(k / 2) * (x - I / 2) ^ 2` penalising departure
from an even split (installation capacity, integration risk and
diversification in reduced form). The optimal allocation, its exact
value gap, its feasibility corners and its comparative statics are
derived by completing the square. Nothing here says the allocator is
a machine rather than a human committee; the mathematics is the
allocation rule, and who or what executes it is an institutional
question for Milestone 29.

**Results.**

* `value_gap`: value at the derived allocation
  `xStar = I / 2 + (rA - rH) / k` exceeds value at every other `x`
  by exactly `(k / 2) * (x - xStar) ^ 2`.
* `xStar_maximises`: `xStar` is the unique global maximiser.
* `budget_split`: at every `x`, autonomous plus conventional
  investment is exactly the budget; allocation creates no funds.
* `xStar_mono_returnA`, `xStar_anti_returnH`: a higher autonomous
  return shifts investment toward autonomous capital; a higher
  conventional return shifts it away.
* `xStar_nonpos_iff`: the optimum puts nothing into autonomous
  capital exactly when its return disadvantage covers the
  concentration scale over the budget.
* `corner_zero_optimal`: under that condition, every feasible
  positive autonomous allocation is worth no more than none.
* `over_budget_infeasible` (NEGATIVE): allocating more than the
  budget to autonomous capital forces conventional investment
  negative. The budget binds; directed investment does not relax it.
* `autonomous_not_always_funded` (NEGATIVE): at stated returns the
  derived optimum funds autonomous capital not at all, so directed
  allocation does not automatically expand the autonomous stock.
* `capital_output_bridge`: by Stage 936, the stationary
  capital--output ratio depends on the capital share, patience and
  wear, not on productivity; allocation at a given budget does not
  change that ratio's determinants.
* `witness_nonvacuous`: at stated numbers the optimum splits a
  budget of `100` as `60` autonomous and `40` conventional.

**Built on.** Stage 936 (`CapitalOutput.capital_output` -- the
stationary capital--output ratio). Stage 1417 in prose: `x` is
investment in the autonomous stock aggregated there. Stage 1419 in
prose: the same completing-the-square derivation, applied to
allocation rather than to the automation fraction.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| investment budget `I` | optimal autonomous allocation `xStar` |
| returns `rA`, `rH` on the two stocks | exact value gap at every other split |
| concentration-cost scale `k > 0` | corner condition for zero autonomous funding |
| even-split reference point | comparative statics in both returns |

**Status: PARTIAL.** One allocation decision is derived exactly from
supplied returns and a supplied budget. Returns are not derived from
production, the budget is not derived from retained output (Stage
1425), and there is no dynamics, uncertainty or strategic interaction
between allocators.

**Not claimed.** That autonomous allocators outperform human ones,
that any real return takes these values, or that the autonomous
stock grows.
-/

noncomputable section

namespace AutonomousCapitalInvestment

/-- Value of allocating `x` of budget `I` to autonomous capital at
returns `rA`, `rH`, with convex concentration cost. -/
def value (I rA rH k x : ℝ) : ℝ :=
  rA * x + rH * (I - x) - (k / 2) * (x - I / 2) ^ 2

/-- The derived optimal autonomous allocation. -/
def xStar (I rA rH k : ℝ) : ℝ :=
  I / 2 + (rA - rH) / k

/-- Completing the square: the exact value gap. -/
theorem value_gap {I rA rH k x : ℝ} (hk : k ≠ 0) :
    value I rA rH k (xStar I rA rH k) - value I rA rH k x
      = (k / 2) * (x - xStar I rA rH k) ^ 2 := by
  unfold value xStar
  field_simp
  ring

theorem xStar_maximises {I rA rH k : ℝ} (hk : 0 < k) (x : ℝ) :
    value I rA rH k x ≤ value I rA rH k (xStar I rA rH k) ∧
      (value I rA rH k x = value I rA rH k (xStar I rA rH k)
        → x = xStar I rA rH k) := by
  have hgap := value_gap (I := I) (rA := rA) (rH := rH) (k := k)
    (x := x) hk.ne'
  constructor
  · have h : 0 ≤ (k / 2) * (x - xStar I rA rH k) ^ 2 := by positivity
    linarith
  · intro h
    rw [h, sub_self] at hgap
    have h2 : (x - xStar I rA rH k) ^ 2 = 0 := by
      rcases mul_eq_zero.1 hgap.symm with h3 | h3
      · linarith
      · exact h3
    have h4 : x - xStar I rA rH k = 0 :=
      (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    linarith

/-- Allocation creates no funds: the two parts sum to the budget. -/
theorem budget_split (I x : ℝ) : x + (I - x) = I := by ring

theorem xStar_mono_returnA {I rA rA' rH k : ℝ} (hk : 0 < k)
    (h : rA ≤ rA') :
    xStar I rA rH k ≤ xStar I rA' rH k := by
  unfold xStar
  have h2 : (rA - rH) / k ≤ (rA' - rH) / k :=
    div_le_div_of_nonneg_right (by linarith) hk.le
  linarith

theorem xStar_anti_returnH {I rA rH rH' k : ℝ} (hk : 0 < k)
    (h : rH ≤ rH') :
    xStar I rA rH' k ≤ xStar I rA rH k := by
  unfold xStar
  have h2 : (rA - rH') / k ≤ (rA - rH) / k :=
    div_le_div_of_nonneg_right (by linarith) hk.le
  linarith

theorem xStar_nonpos_iff {I rA rH k : ℝ} (hk : 0 < k) :
    xStar I rA rH k ≤ 0 ↔ rA - rH ≤ -(k * I / 2) := by
  unfold xStar
  rw [show I / 2 + (rA - rH) / k ≤ 0 ↔ (rA - rH) / k ≤ -(I / 2) by
    constructor <;> intro h <;> linarith]
  rw [div_le_iff₀ hk]
  constructor <;> intro h <;> nlinarith

/-- Corner at zero autonomous funding. -/
theorem corner_zero_optimal {I rA rH k x : ℝ} (hk : 0 < k)
    (h : rA - rH ≤ -(k * I / 2)) (hx : 0 ≤ x) :
    value I rA rH k x ≤ value I rA rH k 0 := by
  unfold value
  nlinarith [mul_nonneg hx (show (0 : ℝ) ≤ -(rA - rH) - k * I / 2 by
      linarith),
    mul_nonneg hk.le (sq_nonneg (x - I / 2)),
    mul_nonneg hk.le (sq_nonneg (I / 2)),
    mul_nonneg hk.le (sq_nonneg x)]

/-- NEGATIVE: allocating beyond the budget forces the other stock's
investment negative. -/
theorem over_budget_infeasible {I x : ℝ} (h : I < x) :
    I - x < 0 := by linarith

/-- NEGATIVE: at stated returns, directed allocation funds
autonomous capital not at all. -/
theorem autonomous_not_always_funded :
    xStar 10 1 30 2 ≤ 0 ∧ value 10 1 30 2 10 < value 10 1 30 2 0 := by
  constructor
  · unfold xStar; norm_num
  · unfold value; norm_num

/-- Bridge to Stage 936: the stationary capital--output ratio and
its determinants. -/
theorem capital_output_bridge {α A β δ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hA : 0 < A) (hβ : 0 < β)
    (hβ1 : β < 1) (hδ0 : 0 ≤ δ) :
    DepreciationGolden.kstar_d α A β δ
        / (A * DepreciationGolden.kstar_d α A β δ ^ α)
      = α * β / (1 - β * (1 - δ)) :=
  CapitalOutput.capital_output α A β δ hα hα1 hA hβ hβ1 hδ0

/-- Non-vacuity: a budget of `100` split `60` / `40` at the derived
optimum. -/
theorem witness_nonvacuous :
    xStar 100 11 1 1 = 60 ∧ 100 - xStar 100 11 1 1 = 40 ∧
      value 100 11 1 1 50 < value 100 11 1 1 60 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [xStar, value]


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `ComputeCapitalTransition.spending_split`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {ι : Type*} [inst : Fintype ι] {A α β K0 q : ℝ},
  q ≠ 0 →
    ∀ (θ lam : ℝ) (h : JointHouseholdSaving.Households ι K0) (t : ℕ),
      q * ComputeCapitalTransition.inv A α β K0 θ lam q h t + ComputeCapitalTransition.resourceCost A α β K0 θ lam h t =
        ComputationalOwnershipEquilibrium.M A α β K0 θ h t :=
  @ComputeCapitalTransition.spending_split
#print axioms AutonomousCapitalInvestment.headline_bridge

end AutonomousCapitalInvestment

#print axioms AutonomousCapitalInvestment.value_gap
#print axioms AutonomousCapitalInvestment.xStar_maximises
#print axioms AutonomousCapitalInvestment.autonomous_not_always_funded
#print axioms AutonomousCapitalInvestment.witness_nonvacuous
