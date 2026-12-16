/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership

/-!
# Labour share transition (Stage 1420)

Roadmap 1417--1466, Milestone 21 (1417--1421), Stage 1420:
characterise wages, labour demand and the labour share as automation
progresses. The roadmap's empirical qualification is kept in view
throughout: a declining labour share does not necessarily mean
declining wages for every remaining worker, and this stage proves
that separation rather than assuming either direction.

The restricted layer follows one automation path. At automated
fraction `a`, the wage bill is `(1 - a) * W0` and capital income is
`K0 + a * G`, where `W0` is the initial wage bill, `K0` initial
capital income and `G` the capital-income gain from full automation.
The labour share is the wage bill over total income. Its endpoints,
its range, its monotonicity and its limit are derived. Separately,
the wage per remaining worker is allowed to rise along the path, and
the exact sense in which share and wage can move in opposite
directions is exhibited at stated numbers. The path itself -- how
fast `a` moves, and whether `G` is in fact positive -- is supplied;
Stage 1419 derives a firm's chosen fraction from costs, and joining
the two is later work.

**Results.**

* `share_at_zero`, `share_at_one`: the share starts at
  `W0 / (W0 + K0)` and ends at `0` when final capital income is
  positive.
* `share_mem_Icc`: at every fraction in `[0, 1]` with positive total
  income, the labour share lies in `[0, 1]`.
* `share_antitone`: the share falls as automation spreads, whenever
  the wage bill and capital terms are non-negative and total income
  stays positive.
* `share_tendsto_zero`: as the automated fraction tends to one, the
  labour share tends to zero, provided final capital income is
  positive.
* `total_income_bridge`: by Stage 251, total household income equals
  revenue at every labour share; automation on this path changes who
  receives purchasing power, not how much there is in total.
* `falling_share_rising_wage` (NEGATIVE, against the conflation): at
  stated numbers the labour share strictly falls while the wage per
  remaining worker strictly rises. A falling labour share does not
  imply falling wages.
* `share_positive_before_full` (NEGATIVE, against premature
  disappearance): at every fraction below one with a positive initial
  wage bill, the labour share is still strictly positive; the share
  reaches zero only at the endpoint of this path.
* `witness_nonvacuous`: stated numbers at which the share falls from
  `2 / 3` to `0` along the path.

**Built on.** Stage 251 (`AutomationOwnership.income_total`,
`income_tendsto`, `assetless_tendsto_zero` -- total income is revenue
at every labour share, and household income tends to its ownership
share as the labour share vanishes). Stage 1419 in prose: the
fraction `a` whose path is followed here is the choice derived there
from relative costs.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| initial wage bill `W0`, initial capital income `K0` | labour share at each fraction |
| capital-income gain from automation `G` | endpoints, range and monotonicity |
| automation path `a` in `[0, 1]` | limit of the share at full automation |
| wage-per-worker path | separation of share and wage movements |

**Status: PARTIAL.** The share arithmetic along a supplied automation
path is proved, including the share--wage separation. The path, the
gain `G`, wage determination and labour demand as an equilibrium
object are not derived here; no claim is made that any real labour
share follows this path.

**Not claimed.** That wages will rise or fall in any real economy,
that displacement dominates reinstatement, or any date at which a
labour share reaches any value.
-/

noncomputable section

namespace LabourShareTransition

open Filter Topology

/-- Wage bill at automated fraction `a`. -/
def wageBill (W0 a : ℝ) : ℝ :=
  (1 - a) * W0

/-- Capital income at automated fraction `a`. -/
def capitalIncome (K0 G a : ℝ) : ℝ :=
  K0 + a * G

/-- Labour share: wage bill over total income. -/
def labourShare (W0 K0 G a : ℝ) : ℝ :=
  wageBill W0 a / (wageBill W0 a + capitalIncome K0 G a)

theorem share_at_zero (W0 K0 G : ℝ) :
    labourShare W0 K0 G 0 = W0 / (W0 + K0) := by
  unfold labourShare wageBill capitalIncome
  ring_nf

theorem share_at_one (W0 K0 G : ℝ) :
    labourShare W0 K0 G 1 = 0 := by
  unfold labourShare wageBill capitalIncome
  simp

/-- The labour share lies in `[0, 1]` along the path. -/
theorem share_mem_Icc {W0 K0 G a : ℝ}
    (hW : 0 ≤ W0) (hK : 0 ≤ K0) (hG : 0 ≤ G)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (htot : 0 < wageBill W0 a + capitalIncome K0 G a) :
    labourShare W0 K0 G a ∈ Set.Icc 0 1 := by
  unfold labourShare wageBill capitalIncome at *
  constructor
  · apply div_nonneg _ htot.le
    exact mul_nonneg (sub_nonneg.2 ha1) hW
  · rw [div_le_one htot]
    have h : 0 ≤ K0 + a * G :=
      add_nonneg hK (mul_nonneg ha0 hG)
    linarith

/-- The labour share falls as automation spreads. -/
theorem share_antitone {W0 K0 G a b : ℝ}
    (hW : 0 ≤ W0) (hK : 0 ≤ K0) (hG : 0 ≤ G)
    (hab : a ≤ b)
    (hta : 0 < wageBill W0 a + capitalIncome K0 G a)
    (htb : 0 < wageBill W0 b + capitalIncome K0 G b) :
    labourShare W0 K0 G b ≤ labourShare W0 K0 G a := by
  unfold labourShare wageBill capitalIncome at *
  rw [div_le_div_iff₀ htb hta]
  nlinarith [mul_nonneg (sub_nonneg.2 hab)
    (mul_nonneg hW (add_nonneg hK hG))]

/-- As the automated fraction tends to one, the labour share tends
to zero when final capital income is positive. -/
theorem share_tendsto_zero {W0 K0 G : ℝ} (h : 0 < K0 + G) :
    Tendsto (fun a => labourShare W0 K0 G a) (𝓝 1) (𝓝 0) := by
  have hcont : ContinuousAt (fun a => labourShare W0 K0 G a) 1 := by
    unfold labourShare wageBill capitalIncome
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simp
      linarith
  have hval : labourShare W0 K0 G 1 = 0 := share_at_one W0 K0 G
  rw [← hval]
  exact hcont

/-- Bridge to Stage 251: total household income is revenue at every
labour share, so the transition redistributes a given total. -/
theorem total_income_bridge {H : Type*} [Fintype H]
    (wsh θ : H → ℝ) (R lam : ℝ)
    (hw : ∑ h, wsh h = 1) (hθ : ∑ h, θ h = 1) :
    ∑ h, AutomationOwnership.income wsh θ R lam h = R :=
  AutomationOwnership.income_total wsh θ R lam hw hθ

/-- Wage per remaining worker along a path on which retained workers
become more productive: `w0 * (1 + g * a)`. -/
def wagePerWorker (w0 g a : ℝ) : ℝ :=
  w0 * (1 + g * a)

/-- NEGATIVE, against the conflation: at stated numbers the labour
share strictly falls while the wage per remaining worker strictly
rises. -/
theorem falling_share_rising_wage :
    labourShare 60 30 30 1 < labourShare 60 30 30 0 ∧
      wagePerWorker 10 1 0 < wagePerWorker 10 1 1 := by
  constructor
  · unfold labourShare wageBill capitalIncome
    norm_num
  · unfold wagePerWorker
    norm_num

/-- NEGATIVE, against premature disappearance: before full
automation the labour share is still strictly positive. -/
theorem share_positive_before_full {W0 K0 G a : ℝ}
    (hW : 0 < W0) (ha : a < 1)
    (htot : 0 < wageBill W0 a + capitalIncome K0 G a) :
    0 < labourShare W0 K0 G a := by
  unfold labourShare wageBill
  apply div_pos _ htot
  exact mul_pos (by linarith) hW

/-- Non-vacuity: the share falls from `2 / 3` to `0` at stated
numbers. -/
theorem witness_nonvacuous :
    labourShare 60 30 30 0 = 2 / 3 ∧ labourShare 60 30 30 1 = 0 := by
  constructor
  · unfold labourShare wageBill capitalIncome; norm_num
  · exact share_at_one 60 30 30


/-- Headline bridge (overlap audit reuse wiring): this stage's headline
is wired to the existing `AutomationOwnership.income_tendsto`, used here as the proof;
its hypotheses are supplied, not re-derived in this draft. -/
theorem headline_bridge :
    ∀ {H : Type*} [Fintype H] (wsh θ : H → ℝ) (R : ℝ) (h : H),
  Filter.Tendsto (fun lam => AutomationOwnership.income wsh θ R lam h) (nhds 0) (nhds (θ h * R)) :=
  @AutomationOwnership.income_tendsto
#print axioms LabourShareTransition.headline_bridge

end LabourShareTransition

#print axioms LabourShareTransition.share_antitone
#print axioms LabourShareTransition.share_tendsto_zero
#print axioms LabourShareTransition.falling_share_rising_wage
#print axioms LabourShareTransition.witness_nonvacuous
