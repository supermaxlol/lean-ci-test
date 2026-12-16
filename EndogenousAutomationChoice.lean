/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import FirmOperatorJointOptimality

/-!
# Endogenous automation choice (Stage 1419)

Roadmap 1417--1466, Milestone 21 (1417--1421), Stage 1419: derive
firms' automation decisions from costs, productivity and constraints.
Stage 1418 classified tasks by supplied costs; this stage derives the
automated fraction itself as a cost-minimising choice, so automation
is an outcome of relative prices, not an assumption.

The restricted layer is one firm choosing an automated fraction `a`
to minimise unit cost `(1 - a) * wL + a * cM + (k / 2) * a ^ 2`,
where `wL` is the human labour cost per unit, `cM` the machine cost
per unit and `k > 0` a convex adjustment, integration and oversight
cost. The quadratic term is what makes the choice interior rather
than bang-bang. The optimum, its threshold form and its comparative
statics are derived exactly, by completing the square: cost above the
optimum is `(k / 2) * (a - aStar) ^ 2`, with no approximation.

**Results.**

* `cost_gap`: for every `a`, unit cost exceeds cost at
  `aStar = (wL - cM) / k` by exactly `(k / 2) * (a - aStar) ^ 2`.
* `aStar_minimises`: `aStar` is the unique global cost minimiser.
* `aStar_nonpos_iff`: the unconstrained optimum is non-positive
  exactly when machine cost is at least human labour cost; then the
  constrained optimum on `[0, 1]` is the corner `a = 0`
  (`corner_zero_optimal`).
* `aStar_ge_one_iff`: the optimum reaches full automation exactly
  when the cost saving `wL - cM` is at least the adjustment scale
  `k`; then `a = 1` beats every smaller fraction in `[0, 1]`
  (`corner_one_optimal`).
* `aStar_mono_wage`, `aStar_anti_machineCost`: dearer human labour
  raises chosen automation; dearer machines lower it.
* `no_automation_when_machine_dearer` (NEGATIVE): when `cM ≥ wL`,
  every positive automated fraction costs strictly more than none.
  Automation is not inevitable; at these prices a cost-minimising
  firm does not automate at all.
* `automation_not_always_full` (NEGATIVE): at stated interior prices
  full automation costs strictly more than the optimum, so "automate
  everything" is not the derived choice either.
* `witness_nonvacuous`: at `wL = 10`, `cM = 4`, `k = 12` the derived
  optimum is `aStar = 1 / 2` with unit cost `17 / 2`, below both
  corners.

**Built on.** Stage 1418 in prose (the task classification whose
aggregate fraction is chosen here); Stage 251
(`AutomationOwnership.income_total` -- whatever fraction is chosen,
total household income is the revenue split, not created by the
choice). No result of either is needed in the proofs, and none is
cited as if it were.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| human labour cost per unit `wL` | optimal automated fraction `aStar` |
| machine cost per unit `cM` | exact cost gap at every other fraction |
| adjustment-cost scale `k > 0` | corner conditions at `a = 0` and `a = 1` |
| quadratic adjustment-cost form | comparative statics in `wL` and `cM` |

**Status: PARTIAL.** One firm's automation choice is derived exactly
from supplied costs. Wages, machine prices and the adjustment scale
are not derived; there is no competition, no entry, no general
equilibrium and no dynamics of learning by automating. Those belong
to Stages 1420--1421 and the equilibrium milestones.

**Not claimed.** That any real firm faces these costs, that
automation will or will not happen in any real sector, or any
employment effect.
-/

noncomputable section

namespace EndogenousAutomationChoice

/-- Unit cost at automated fraction `a`: human labour cost on the
retained share, machine cost on the automated share, and convex
adjustment cost. -/
def unitCost (wL cM k a : ℝ) : ℝ :=
  (1 - a) * wL + a * cM + (k / 2) * a ^ 2

/-- The derived optimal automated fraction. -/
def aStar (wL cM k : ℝ) : ℝ :=
  (wL - cM) / k

/-- Completing the square: cost above the optimum is exactly
`(k / 2) * (a - aStar) ^ 2`. -/
theorem cost_gap {wL cM k a : ℝ} (hk : k ≠ 0) :
    unitCost wL cM k a - unitCost wL cM k (aStar wL cM k)
      = (k / 2) * (a - aStar wL cM k) ^ 2 := by
  unfold unitCost aStar
  field_simp
  ring

/-- The derived fraction is the unique global cost minimiser. -/
theorem aStar_minimises {wL cM k : ℝ} (hk : 0 < k) (a : ℝ) :
    unitCost wL cM k (aStar wL cM k) ≤ unitCost wL cM k a ∧
      (unitCost wL cM k a = unitCost wL cM k (aStar wL cM k)
        → a = aStar wL cM k) := by
  have hgap := cost_gap (wL := wL) (cM := cM) (k := k) (a := a) hk.ne'
  constructor
  · have h : 0 ≤ (k / 2) * (a - aStar wL cM k) ^ 2 := by positivity
    linarith
  · intro h
    rw [h, sub_self] at hgap
    have h2 : (a - aStar wL cM k) ^ 2 = 0 := by
      rcases mul_eq_zero.1 hgap.symm with h3 | h3
      · linarith
      · exact h3
    have : a - aStar wL cM k = 0 :=
      (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    linarith

theorem aStar_nonpos_iff {wL cM k : ℝ} (hk : 0 < k) :
    aStar wL cM k ≤ 0 ↔ cM ≥ wL := by
  unfold aStar
  constructor
  · intro h
    rcases div_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · linarith
    · linarith
  · intro h
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk.le

theorem aStar_ge_one_iff {wL cM k : ℝ} (hk : 0 < k) :
    1 ≤ aStar wL cM k ↔ k ≤ wL - cM := by
  unfold aStar
  rw [le_div_iff₀ hk]
  constructor <;> intro h <;> linarith

/-- Corner at zero: when machines are no cheaper, no fraction in
`[0, 1]` beats automating nothing. -/
theorem corner_zero_optimal {wL cM k a : ℝ} (hk : 0 < k)
    (h : cM ≥ wL) (ha0 : 0 ≤ a) :
    unitCost wL cM k 0 ≤ unitCost wL cM k a := by
  unfold unitCost
  nlinarith [mul_nonneg ha0 (sub_nonneg.2 h), sq_nonneg a, hk.le,
    mul_nonneg hk.le (sq_nonneg a)]

/-- Corner at one: when the cost saving covers the adjustment scale,
full automation beats every fraction up to one. -/
theorem corner_one_optimal {wL cM k a : ℝ} (hk : 0 < k)
    (h : k ≤ wL - cM) (ha1 : a ≤ 1) :
    unitCost wL cM k 1 ≤ unitCost wL cM k a := by
  have hge : 1 ≤ aStar wL cM k := (aStar_ge_one_iff hk).2 h
  have hgap1 := cost_gap (wL := wL) (cM := cM) (k := k) (a := 1) hk.ne'
  have hgapa := cost_gap (wL := wL) (cM := cM) (k := k) (a := a) hk.ne'
  have hsq : (1 - aStar wL cM k) ^ 2 ≤ (a - aStar wL cM k) ^ 2 := by
    have h1 : aStar wL cM k - 1 ≤ aStar wL cM k - a := by linarith
    have h2 : (0 : ℝ) ≤ aStar wL cM k - 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 ha1)
      (show (0 : ℝ) ≤ 2 * aStar wL cM k - a - 1 by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ k / 2)]

theorem aStar_mono_wage {wL wL' cM k : ℝ} (hk : 0 < k) (h : wL ≤ wL') :
    aStar wL cM k ≤ aStar wL' cM k := by
  unfold aStar
  exact div_le_div_of_nonneg_right (by linarith) hk.le

theorem aStar_anti_machineCost {wL cM cM' k : ℝ} (hk : 0 < k)
    (h : cM ≤ cM') :
    aStar wL cM' k ≤ aStar wL cM k := by
  unfold aStar
  exact div_le_div_of_nonneg_right (by linarith) hk.le

/-- NEGATIVE: when machines are no cheaper than human labour, every
positive automated fraction costs strictly more than none. -/
theorem no_automation_when_machine_dearer {wL cM k a : ℝ} (hk : 0 < k)
    (h : cM ≥ wL) (ha : 0 < a) :
    unitCost wL cM k 0 < unitCost wL cM k a := by
  unfold unitCost
  nlinarith [mul_pos ha (show (0 : ℝ) < k / 2 * a by positivity),
    mul_nonneg ha.le (sub_nonneg.2 h)]

/-- NEGATIVE: at interior prices, automating everything costs
strictly more than the derived optimum. -/
theorem automation_not_always_full :
    unitCost 10 4 12 (aStar 10 4 12) < unitCost 10 4 12 1 := by
  unfold unitCost aStar
  norm_num

/-- Non-vacuity: the derived optimum at stated prices is one half,
with unit cost below both corners. -/
theorem witness_nonvacuous :
    aStar 10 4 12 = 1 / 2 ∧ unitCost 10 4 12 (1 / 2) = 17 / 2 ∧
      unitCost 10 4 12 (1 / 2) < unitCost 10 4 12 0 ∧
      unitCost 10 4 12 (1 / 2) < unitCost 10 4 12 1 := by
  unfold aStar unitCost
  norm_num


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `FirmOperatorJointOptimality.compute_eq_cstar`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {J : Type*} {ι : Type*} [inst : Fintype J]
  [inst_1 : DecidableEq J] [inst_2 : Fintype ι] (e : FirmOperatorJointOptimality.Environment J ι)
  (ch : FirmOperatorJointOptimality.Choice J ι),
  FirmOperatorJointOptimality.JointOptimal e ch →
    0 < e.A →
      0 < e.K →
        0 < e.L → 0 < e.γ → e.γ < 1 → 0 < e.p → ch.compute = FirmOptimalComputeDemand.Cstar e.A e.α e.γ e.K e.L e.p :=
  @FirmOperatorJointOptimality.compute_eq_cstar
#print axioms EndogenousAutomationChoice.headline_bridge

end EndogenousAutomationChoice

#print axioms EndogenousAutomationChoice.cost_gap
#print axioms EndogenousAutomationChoice.aStar_minimises
#print axioms EndogenousAutomationChoice.no_automation_when_machine_dearer
#print axioms EndogenousAutomationChoice.witness_nonvacuous
