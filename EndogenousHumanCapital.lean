/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import BalancedGrowthPath
import LabourCapitalCRS
import WageGrant

/-!
# Endogenous human capital (Stage 1373)

Roadmap 1367--1416, Milestone 12 (1372--1376), Stage 1373:
education, skills, training, productivity and human-capital
investment. The landed base has labour supply and hours
derived at a wage, output paid out as capital income plus
wages (`LabourCapitalCRS.exhaust`, `WageGrant.euler_exhaust`),
depreciation of physical capital, and the wage/ownership
incidence split (`AutomationOwnership.income`). No landed
stage derives the skill stock itself: labour arrives with its
productivity supplied. This stage derives skill accumulation,
the investment that builds it, and who receives its returns,
in a scalar human-capital economy, and states exactly where
the derivation stops. Stage 1372 (lifecycle household
economy) is being drafted in parallel and is cited in prose
only, not imported; the horizon result below is the scalar
shadow of the lifecycle margin, not a substitute for it.

A `HumanCapitalEconomy` has a current `skill` stock, a
`learningRate` at which education time converts the existing
stock into new skill, a `depreciation` rate at which skill
obsolesces, a `wagePerSkill` price per effective unit, a
`discount` factor, a `learningEfficiency` converting
investment spending into skill, a quadratic
`investmentCost` curvature, a `capture` fraction of the
return to skill investment appropriated by others (employer
capture of firm-specific skills, credential rents,
non-portability), a `fixedTrainingCost`, and a `wageShare`
splitting revenue between wages and owners. Skill
accumulates as `nextSkill = (1 - depreciation
+ learningRate * ed) * skill` at education time share `ed`;
investment spending `i` buys `learningEfficiency * i` units
of next-period skill at unit price plus quadratic cost.

**Results.**

* `accumulation_law`: next skill is current skill plus
  `(learningRate * ed - depreciation) * skill` -- learning
  adds, obsolescence subtracts, both in proportion to the
  stock. At zero education time the stock simply decays by
  the depreciation fraction; next skill is monotone in
  education time.
* `maintenance_threshold_iff`: skill does not fall exactly
  when education time clears the maintenance threshold
  `depreciation / learningRate`, and is exactly maintained
  at the threshold. Standing still requires positive
  education time whenever depreciation is positive.
* `skill_path`: at constant education time the skill path
  is the landed `BalancedGrowthPath.tech` path at the
  derived growth rate `learningRate * ed - depreciation`,
  now with the rate derived from learning and obsolescence
  instead of supplied; at maintenance time the path is
  constant, above it the path grows each period, and the
  path stays positive while the growth factor does.
* `wage_productivity_link`: earnings are `wagePerSkill`
  times skill, so the skill premium between two workers is
  the wage per skill times the skill gap, the earnings
  ratio is the skill ratio, doubling skill doubles
  earnings, and earnings while training fall by exactly the
  education-time share of full earnings -- foregone earnings
  are the time cost of education.
* `investment_optimum`: human-capital investment is derived,
  not supplied. The private net marginal return is
  `(1 - capture) * discount * wagePerSkill
  * learningEfficiency - 1`; against quadratic cost the
  unique maximiser is that return over `investmentCost`,
  the profit gap at any other spending level is exactly
  `investmentCost / 2` times the squared deviation,
  maximised profit is the squared net return over twice the
  curvature, and positive investment is optimal exactly
  when the captured-adjusted return clears the unit price:
  `(1 - capture) * discount * wagePerSkill
  * learningEfficiency > 1`.
* `capture_wedge`: with capture in `(0, 1)` privately
  optimal investment falls short of the socially optimal
  investment (the same maximisation at the full return) by
  exactly `capture * discount * wagePerSkill
  * learningEfficiency / investmentCost`. Returns captured
  by others are investment not undertaken, quantified
  exactly.
* `credit_constraint`: human capital cannot be pledged, so
  investment is capped by current resources `m`. Below the
  unconstrained optimum the constrained optimum is the cap
  itself, and the profit loss against the unconstrained
  optimum is exactly `investmentCost / 2
  * (optimalInvestment - m) ^ 2`, strictly positive when
  the cap binds. The borrowing constraint, not the return,
  is what binds.
* `training_threshold_iff`: a training programme raising
  skill by `Δ` at fixed cost is weakly worthwhile exactly
  when `Δ` clears `fixedTrainingCost / (discount
  * wagePerSkill)`, and the threshold rises with the fixed
  cost. Small skill gains do not cover fixed training
  costs at any discount factor.
* `obsolescence_and_recovery`: a technology change
  obsoleting the fraction `φ` of skill cuts skill and
  earnings by exactly that fraction; restoring the stock
  requires recovery investment `φ * skill
  / learningEfficiency`, and any smaller investment leaves
  skill strictly below its pre-shock level. Obsolescence
  is a capital loss on the worker's stock, with a priced
  repair.
* `payback_horizon`: a skill gain paying `annual` per
  period against an upfront `cost` pays back exactly when
  the remaining horizon clears `cost / annual`. The same
  investment that pays over a long horizon fails over a
  short one: near the end of working life the return is
  real but the horizon is too short to collect it. This is
  the scalar form of the lifecycle margin Stage 1372 treats
  in full.
* `return_incidence`: a skill-driven revenue gain `ΔR`
  raises household income (landed
  `AutomationOwnership.income`) by the wage channel
  `wageShare * wsh h * ΔR` plus the ownership channel
  `(1 - wageShare) * θ h * ΔR`. Skill raises revenue; the
  split of the gain is decided by wage and ownership
  shares, not by the skill.
* `depreciation_outruns_NEGATIVE` (NEGATIVE): positive
  education does not imply rising skill. Below the
  maintenance threshold, education time is strictly
  positive, skill strictly falls, and earnings strictly
  fall with it. Investment below the replacement rate is
  decline at a slower speed, not growth.
* `capture_NEGATIVE` (NEGATIVE): at full capture the
  private return to skill investment is exactly `-1` per
  unit, the unconstrained private optimum is strictly
  negative, and every positive investment loses money --
  while the social return is positive and the socially
  optimal investment is strictly positive. Skill that only
  others are paid for is skill nobody builds.
* `ownership_unchanged_NEGATIVE` (NEGATIVE): human-capital
  investment does not raise ownership. A household with
  ownership share zero receives zero ownership income
  before and after a skill-driven revenue gain, its
  ownership share is unchanged, and its entire gain is the
  wage channel. Becoming more productive is not becoming
  an owner; the two accumulations are separate.
* `witness_concrete`: non-vacuity at numbers. Skill `4`,
  learning rate `1 / 2`, depreciation `1 / 10`, wage per
  skill `3`, discount `4 / 5`, learning efficiency `1 / 2`,
  investment-cost curvature `2`, capture `1 / 10`, fixed
  training cost `6 / 5`, wage share `3 / 5`: maintenance
  time `1 / 5`, education time `3 / 10` growing skill to
  `21 / 5` and earnings from `12` to `63 / 5`, education
  time `1 / 10` letting skill fall to `19 / 5`, social
  gross return `6 / 5` against private `27 / 25`, optimal
  investment `1 / 25` against a social optimum of `1 / 10`,
  maximised investment profit `1 / 625`, a credit cap of
  `1 / 50` costing exactly `1 / 2500`, training threshold
  skill gain `1 / 2`, obsolescence of a quarter of skill
  cutting earnings `12` to `9` with recovery investment
  `2`, and full capture driving the private optimum to
  `-1 / 2` while the social optimum stays `1 / 10`.

**Supplied:** the learning rate, depreciation rate, wage
per skill, discount factor, learning efficiency,
investment-cost curvature, capture fraction, fixed training
cost, wage share, the linear accumulation law, quadratic
investment cost, and the credit cap in the constraint
result. **Derived:** the maintenance threshold, the skill
path and its growth rate, the wage/productivity link and
skill premium, the optimal investment and its profitability
threshold, the capture wedge, the cost of a binding credit
cap, the training threshold, the obsolescence loss and its
recovery price, the payback horizon, the incidence
decomposition, and all three NEGATIVEs.

**Built on.** `BalancedGrowthPath` (`tech`, `tech_succ`,
`tech_pos`, `tech_zero`: the exogenous technology path whose
form the derived skill path takes), `AutomationOwnership`
(`income`, `income_total`, `assetless_income`,
`income_tendsto`: the wage/ownership incidence split),
`LabourCapitalCRS` (`out`, `scale`, `exhaust`: output in
effective labour, paid out as capital income plus wages --
skill enters production as effective labour), `WageGrant`
(`wage`, `euler_exhaust`, `wage_pos`: the wage as labour's
share of output, exhausting it with capital income). Every
cited statement is used as proved there, not re-derived.

**Status: PARTIAL.** The scalar derivation is complete as
stated: one skill stock, linear accumulation, quadratic
investment cost, capture as a fixed appropriated fraction.
Not yet joined: skill inside the general production
equilibrium (the wage per skill is supplied here, not
cleared against effective labour supply), the lifecycle
household economy of Stage 1372 (age-varying horizons,
retirement, education financed from lifecycle saving),
heterogeneous ability and sorting into education, signalling
versus productivity in the return to credentials, general
versus firm-specific skill with endogenous portability that
would derive the capture fraction, and any empirical
calibration of learning or depreciation rates.

**Not claimed.** No claim that the linear accumulation law
or quadratic cost describes any real education process, no
optimal education subsidy or training policy (the capture
wedge and credit-cap loss are measured, not corrected), no
claim that capture is full or that education time is below
maintenance in any real economy -- only that neither
positive education nor positive social returns alone prevent
decline or non-investment -- and no number about any real
economy's skill stock or returns to schooling.
-/

namespace EndogenousHumanCapital

open scoped BigOperators

/-- A scalar human-capital economy: current `skill` stock,
`learningRate` converting education time and the existing
stock into new skill, `depreciation` rate of obsolescence,
`wagePerSkill` price per effective unit, `discount` factor,
`learningEfficiency` converting investment spending into
skill, quadratic `investmentCost` curvature, `capture`
fraction of the return appropriated by others,
`fixedTrainingCost`, and `wageShare` of revenue. Each field
on its own line with its own type. -/
structure HumanCapitalEconomy where
  skill : ℝ
  learningRate : ℝ
  depreciation : ℝ
  wagePerSkill : ℝ
  discount : ℝ
  learningEfficiency : ℝ
  investmentCost : ℝ
  capture : ℝ
  fixedTrainingCost : ℝ
  wageShare : ℝ

#print axioms EndogenousHumanCapital.HumanCapitalEconomy

/-- Skill growth factor at education time share `ed`:
survival `1 - depreciation` plus learning
`learningRate * ed`. -/
def growthFactor (e : HumanCapitalEconomy) (ed : ℝ) : ℝ :=
  1 - e.depreciation + e.learningRate * ed

#print axioms EndogenousHumanCapital.growthFactor

/-- Next-period skill at education time share `ed`: the
growth factor times the current stock. -/
def nextSkill (e : HumanCapitalEconomy) (ed : ℝ) : ℝ :=
  growthFactor e ed * e.skill

#print axioms EndogenousHumanCapital.nextSkill

/-- Maintenance education time: the time share at which
learning exactly replaces depreciation. -/
noncomputable def maintenanceTime (e : HumanCapitalEconomy) : ℝ :=
  e.depreciation / e.learningRate

#print axioms EndogenousHumanCapital.maintenanceTime

/-- The skill path at constant education time: the landed
balanced-growth technology path at the derived growth rate
`learningRate * ed - depreciation`, scaled by initial
skill. -/
def skillPath (e : HumanCapitalEconomy) (ed : ℝ)
    (t : ℕ) : ℝ :=
  e.skill * BalancedGrowthPath.tech
    (e.learningRate * ed - e.depreciation) t

#print axioms EndogenousHumanCapital.skillPath

/-- Earnings at skill level `x`: wage per skill times
skill. Skill is effective labour, paid at its price. -/
def earningsOf (e : HumanCapitalEconomy) (x : ℝ) : ℝ :=
  e.wagePerSkill * x

#print axioms EndogenousHumanCapital.earningsOf

/-- Current earnings at the current skill stock. -/
def earnings (e : HumanCapitalEconomy) : ℝ :=
  earningsOf e e.skill

#print axioms EndogenousHumanCapital.earnings

/-- Earnings while training at education time share `ed`:
only the remaining time share is sold. -/
def earningsWhileTraining (e : HumanCapitalEconomy)
    (ed : ℝ) : ℝ :=
  e.wagePerSkill * (1 - ed) * e.skill

#print axioms EndogenousHumanCapital.earningsWhileTraining

/-- Social gross return per unit of skill investment:
discounted wage value of the skill one unit of spending
buys, before capture and before the unit price. -/
def socialGrossReturn (e : HumanCapitalEconomy) : ℝ :=
  e.discount * e.wagePerSkill * e.learningEfficiency

#print axioms EndogenousHumanCapital.socialGrossReturn

/-- Private gross return: the share of the social return
the investor keeps after capture by others. -/
def privateGrossReturn (e : HumanCapitalEconomy) : ℝ :=
  (1 - e.capture) * socialGrossReturn e

#print axioms EndogenousHumanCapital.privateGrossReturn

/-- Social net marginal return: gross return less the unit
price of investment. -/
def socialNetReturn (e : HumanCapitalEconomy) : ℝ :=
  socialGrossReturn e - 1

#print axioms EndogenousHumanCapital.socialNetReturn

/-- Private net marginal return: captured-adjusted gross
return less the unit price of investment. -/
def privateNetReturn (e : HumanCapitalEconomy) : ℝ :=
  privateGrossReturn e - 1

#print axioms EndogenousHumanCapital.privateNetReturn

/-- Net private profit of skill investment `i`: private
net marginal return times spending, less quadratic cost. -/
noncomputable def investmentProfit (e : HumanCapitalEconomy)
    (i : ℝ) : ℝ :=
  privateNetReturn e * i - e.investmentCost / 2 * i ^ 2

#print axioms EndogenousHumanCapital.investmentProfit

/-- The privately optimal skill investment: private net
return over cost curvature. -/
noncomputable def optimalInvestment (e : HumanCapitalEconomy) : ℝ :=
  privateNetReturn e / e.investmentCost

#print axioms EndogenousHumanCapital.optimalInvestment

/-- The socially optimal skill investment: the same
maximisation at the full social net return. -/
noncomputable def socialOptimalInvestment (e : HumanCapitalEconomy) : ℝ :=
  socialNetReturn e / e.investmentCost

#print axioms EndogenousHumanCapital.socialOptimalInvestment

/-- Investment under a credit cap `m`: human capital
cannot be pledged, so spending cannot exceed current
resources. -/
noncomputable def constrainedInvestment (e : HumanCapitalEconomy)
    (m : ℝ) : ℝ :=
  min (optimalInvestment e) m

#print axioms EndogenousHumanCapital.constrainedInvestment

/-- Net gain from a training programme raising skill by
`Δ` at the fixed training cost: discounted wage value of
the gain less the fixed cost. -/
def trainingGain (e : HumanCapitalEconomy) (Δ : ℝ) : ℝ :=
  e.discount * e.wagePerSkill * Δ - e.fixedTrainingCost

#print axioms EndogenousHumanCapital.trainingGain

/-- Skill surviving an obsolescence shock that destroys
the fraction `φ` of the stock. -/
def obsoleteSkill (e : HumanCapitalEconomy) (φ : ℝ) : ℝ :=
  (1 - φ) * e.skill

#print axioms EndogenousHumanCapital.obsoleteSkill

/-- Skill after an obsolescence shock `φ` and recovery
investment `i`. -/
def restoredSkill (e : HumanCapitalEconomy) (φ : ℝ)
    (i : ℝ) : ℝ :=
  obsoleteSkill e φ + e.learningEfficiency * i

#print axioms EndogenousHumanCapital.restoredSkill

/-- Recovery investment restoring the pre-shock stock:
the destroyed skill over learning efficiency. -/
noncomputable def recoveryInvestment (e : HumanCapitalEconomy)
    (φ : ℝ) : ℝ :=
  φ * e.skill / e.learningEfficiency

#print axioms EndogenousHumanCapital.recoveryInvestment

/-- Cumulative return of a skill gain paying `annual` per
period over a remaining horizon `t`. -/
def cumulativeReturn (t : ℝ) (annual : ℝ) : ℝ :=
  t * annual

#print axioms EndogenousHumanCapital.cumulativeReturn

/-- **The accumulation law.** Next skill is current skill
plus `(learningRate * ed - depreciation) * skill`: learning
adds and obsolescence subtracts, both in proportion to the
existing stock, so skill compounds on itself. At zero
education time the stock decays by exactly the depreciation
fraction, at zero depreciation it grows by exactly the
learning term, and next skill is monotone in education
time. -/
theorem accumulation_law {e : HumanCapitalEconomy}
    (hB : 0 ≤ e.learningRate) (hh : 0 ≤ e.skill) :
    (∀ ed : ℝ, nextSkill e ed
      = e.skill + (e.learningRate * ed - e.depreciation)
        * e.skill) ∧
    nextSkill e 0 = (1 - e.depreciation) * e.skill ∧
    (e.depreciation = 0 → ∀ ed : ℝ, nextSkill e ed
      = (1 + e.learningRate * ed) * e.skill) ∧
    (∀ ed₁ : ℝ, ∀ ed₂ : ℝ, ed₁ ≤ ed₂ →
      nextSkill e ed₁ ≤ nextSkill e ed₂) := by
  refine ⟨fun ed : ℝ => by
    unfold nextSkill growthFactor
    ring, by
    unfold nextSkill growthFactor
    ring, fun hδ : e.depreciation = 0 => fun ed : ℝ => by
    unfold nextSkill growthFactor
    rw [hδ]
    ring, fun ed₁ : ℝ => fun ed₂ : ℝ =>
    fun h : ed₁ ≤ ed₂ => by
    unfold nextSkill growthFactor
    nlinarith [mul_nonneg (mul_nonneg hB
      (sub_nonneg.mpr h)) hh]⟩

#print axioms EndogenousHumanCapital.accumulation_law

/-- **Maintenance is a threshold.** With positive skill and
learning rate, skill does not fall exactly when education
time clears `depreciation / learningRate`, is exactly
maintained at the threshold, and rises strictly above it.
Whenever depreciation is positive the threshold is
positive: standing still costs education time. -/
theorem maintenance_threshold_iff
    {e : HumanCapitalEconomy}
    (hh : 0 < e.skill) (hB : 0 < e.learningRate) :
    (∀ ed : ℝ, e.skill ≤ nextSkill e ed
      ↔ maintenanceTime e ≤ ed) ∧
    nextSkill e (maintenanceTime e) = e.skill ∧
    (∀ ed : ℝ, maintenanceTime e < ed →
      e.skill < nextSkill e ed) ∧
    (0 < e.depreciation → 0 < maintenanceTime e) := by
  have hB' : e.learningRate ≠ 0 := hB.ne'
  have hkey : ∀ ed : ℝ, nextSkill e ed - e.skill
      = (e.learningRate * ed - e.depreciation) * e.skill := by
    intro ed
    unfold nextSkill growthFactor
    ring
  refine ⟨fun ed : ℝ => by
    constructor
    · intro h
      have hnn : 0 ≤ (e.learningRate * ed
          - e.depreciation) * e.skill := by
        rw [← hkey ed]
        linarith
      have hle : e.depreciation ≤ e.learningRate * ed := by
        by_contra hcon
        push Not at hcon
        have hneg : (e.learningRate * ed
            - e.depreciation) * e.skill < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hh
        linarith
      unfold maintenanceTime
      rw [div_le_iff₀ hB]
      linarith [hle]
    · intro h
      unfold maintenanceTime at h
      have hle : e.depreciation ≤ e.learningRate * ed := by
        have h0 := (div_le_iff₀ hB).mp h
        nlinarith [h0]
      have hnn : 0 ≤ nextSkill e ed - e.skill := by
        rw [hkey ed]
        exact mul_nonneg (by linarith) hh.le
      linarith, by
    unfold nextSkill growthFactor maintenanceTime
    field_simp
    ring, fun ed : ℝ => fun h : maintenanceTime e < ed => by
    unfold maintenanceTime at h
    have hlt : e.depreciation < e.learningRate * ed := by
      have h0 := (div_lt_iff₀ hB).mp h
      nlinarith [h0]
    have hpos : 0 < nextSkill e ed - e.skill := by
      rw [hkey ed]
      exact mul_pos (by linarith) hh
    linarith, fun hδ : 0 < e.depreciation => by
    unfold maintenanceTime
    exact div_pos hδ hB⟩

#print axioms EndogenousHumanCapital.maintenance_threshold_iff

/-- **The skill path.** At constant education time the
skill path is the landed balanced-growth technology path at
the derived growth rate `learningRate * ed - depreciation`,
scaled by initial skill: each period multiplies skill by
the growth factor, the path stays positive while the factor
does, at maintenance time the path is constant forever, and
above maintenance time it grows every period. The growth
rate of the stock is derived from learning and
obsolescence, not supplied. -/
theorem skill_path {e : HumanCapitalEconomy}
    (hh : 0 < e.skill) (hB : 0 < e.learningRate) :
    (∀ ed : ℝ, ∀ t : ℕ, skillPath e ed (t + 1)
      = growthFactor e ed * skillPath e ed t) ∧
    (∀ ed : ℝ, 0 < growthFactor e ed → ∀ t : ℕ,
      0 < skillPath e ed t) ∧
    (∀ t : ℕ, skillPath e (maintenanceTime e) t
      = e.skill) ∧
    skillPath e (maintenanceTime e) 0 = e.skill ∧
    (∀ ed : ℝ, maintenanceTime e < ed → ∀ t : ℕ,
      skillPath e ed t < skillPath e ed (t + 1)) := by
  have hB' : e.learningRate ≠ 0 := hB.ne'
  have hstep : ∀ ed : ℝ, ∀ t : ℕ, skillPath e ed (t + 1)
      = growthFactor e ed * skillPath e ed t := by
    intro ed t
    unfold skillPath growthFactor
    rw [BalancedGrowthPath.tech_succ
      (e.learningRate * ed - e.depreciation) t]
    ring
  refine ⟨hstep, fun ed : ℝ =>
    fun hg : 0 < growthFactor e ed => fun t : ℕ => by
    unfold skillPath
    refine mul_pos hh (BalancedGrowthPath.tech_pos ?_ t)
    unfold growthFactor at hg
    linarith, fun t : ℕ => by
    have hrate : e.learningRate * maintenanceTime e
        - e.depreciation = 0 := by
      unfold maintenanceTime
      field_simp
      ring
    unfold skillPath
    rw [hrate]
    unfold BalancedGrowthPath.tech
    simp, by
    unfold skillPath
    rw [BalancedGrowthPath.tech_zero]
    ring, fun ed : ℝ =>
    fun h : maintenanceTime e < ed => fun t : ℕ => by
    have hfac : 1 < growthFactor e ed := by
      unfold maintenanceTime at h
      have hlt : e.depreciation < e.learningRate * ed := by
        have h0 := (div_lt_iff₀ hB).mp h
        nlinarith [h0]
      unfold growthFactor
      linarith
    have hpos : 0 < skillPath e ed t := by
      unfold skillPath
      refine mul_pos hh (BalancedGrowthPath.tech_pos ?_ t)
      unfold growthFactor at hfac
      linarith [hfac]
    rw [hstep ed t]
    nlinarith [mul_pos (sub_pos.mpr hfac) hpos]⟩

#print axioms EndogenousHumanCapital.skill_path

/-- **The wage/productivity link.** Earnings are the wage
per skill times skill: the premium of a more skilled
worker over a less skilled one is the wage per skill times
the skill gap, the earnings ratio is the skill ratio,
doubling skill doubles earnings, earnings next period at
education time `ed` are the growth factor times current
earnings, and earnings while training fall short of full
earnings by exactly the education-time share -- foregone
earnings are the time cost of education, priced by the
same wage. -/
theorem wage_productivity_link {e : HumanCapitalEconomy}
    (hw : 0 < e.wagePerSkill) :
    (∀ x : ℝ, ∀ y : ℝ, earningsOf e x - earningsOf e y
      = e.wagePerSkill * (x - y)) ∧
    (∀ x : ℝ, ∀ y : ℝ, y ≠ 0 →
      earningsOf e x / earningsOf e y = x / y) ∧
    (∀ x : ℝ, earningsOf e (2 * x) = 2 * earningsOf e x) ∧
    (∀ ed : ℝ, earningsOf e (nextSkill e ed)
      = growthFactor e ed * earnings e) ∧
    (∀ ed : ℝ, earningsWhileTraining e ed
        + ed * earnings e = earnings e) ∧
    (∀ x : ℝ, ∀ y : ℝ, x < y →
      earningsOf e x < earningsOf e y) := by
  have hw' : e.wagePerSkill ≠ 0 := hw.ne'
  refine ⟨fun x : ℝ => fun y : ℝ => by
    unfold earningsOf
    ring, fun x : ℝ => fun y : ℝ => fun hy : y ≠ 0 => by
    unfold earningsOf
    field_simp, fun x : ℝ => by
    unfold earningsOf
    ring, fun ed : ℝ => by
    unfold earningsOf earnings nextSkill
    unfold earningsOf
    ring, fun ed : ℝ => by
    unfold earningsWhileTraining earnings earningsOf
    ring, fun x : ℝ => fun y : ℝ => fun h : x < y => by
    unfold earningsOf
    exact mul_lt_mul_of_pos_left h hw⟩

#print axioms EndogenousHumanCapital.wage_productivity_link

/-- **Skill investment is derived from returns.** At
positive cost curvature, `optimalInvestment` maximises net
private investment profit, the profit gap at any other
spending level is exactly `investmentCost / 2` times the
squared deviation, maximised profit is
`privateNetReturn ^ 2 / (2 * investmentCost)`, and positive
investment is optimal exactly when the captured-adjusted
return clears the unit price of investment. Below that
threshold the optimum is nonpositive however large the
skill stock: investment responds to the return, not the
level. -/
theorem investment_optimum {e : HumanCapitalEconomy}
    (hc : 0 < e.investmentCost) :
    (∀ i : ℝ, investmentProfit e i
      ≤ investmentProfit e (optimalInvestment e)) ∧
    (∀ i : ℝ, investmentProfit e (optimalInvestment e)
        - investmentProfit e i
      = e.investmentCost / 2
        * (i - optimalInvestment e) ^ 2) ∧
    investmentProfit e (optimalInvestment e)
      = privateNetReturn e ^ 2 / (2 * e.investmentCost) ∧
    (0 < optimalInvestment e ↔ 1 < privateGrossReturn e) := by
  have hc' : e.investmentCost ≠ 0 := hc.ne'
  have hgap : ∀ i : ℝ, investmentProfit e (optimalInvestment e)
        - investmentProfit e i
      = e.investmentCost / 2
        * (i - optimalInvestment e) ^ 2 := by
    intro i
    unfold investmentProfit optimalInvestment
    field_simp
    ring
  refine ⟨fun i : ℝ => by
    have h := hgap i
    have hnonneg : 0 ≤ e.investmentCost / 2
        * (i - optimalInvestment e) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith, hgap, by
    unfold investmentProfit optimalInvestment
    field_simp
    ring, by
    unfold optimalInvestment privateNetReturn
    constructor
    · intro h
      have hpos : 0 < privateGrossReturn e - 1 := by
        have hmul := mul_pos h hc
        rw [div_mul_cancel₀ _ hc'] at hmul
        exact hmul
      linarith
    · intro h
      exact div_pos (by linarith) hc⟩

#print axioms EndogenousHumanCapital.investment_optimum

/-- **Capture wedges private investment below the social
optimum.** With capture in `(0, 1)`, positive social gross
return and positive cost curvature, socially optimal
investment exceeds privately optimal investment by exactly
`capture * socialGrossReturn / investmentCost`, hence
strictly. The investor does not receive the captured share
of the return, and investment is underprovided relative to
the social maximisation by exactly the captured amount,
priced through the cost curvature. -/
theorem capture_wedge {e : HumanCapitalEconomy}
    (hτ0 : 0 < e.capture) (_hτ1 : e.capture < 1)
    (hb : 0 < socialGrossReturn e)
    (hc : 0 < e.investmentCost) :
    socialOptimalInvestment e - optimalInvestment e
        = e.capture * socialGrossReturn e
          / e.investmentCost ∧
    optimalInvestment e < socialOptimalInvestment e := by
  have hc' : e.investmentCost ≠ 0 := hc.ne'
  have heq : socialOptimalInvestment e - optimalInvestment e
      = e.capture * socialGrossReturn e
        / e.investmentCost := by
    unfold socialOptimalInvestment optimalInvestment
      socialNetReturn privateNetReturn privateGrossReturn
    field_simp
    ring
  refine ⟨heq, by
    have hpos : 0 < e.capture * socialGrossReturn e
        / e.investmentCost :=
      div_pos (mul_pos hτ0 hb) hc
    linarith [heq, hpos]⟩

#print axioms EndogenousHumanCapital.capture_wedge

/-- **The credit cap binds below the optimum.** Human
capital cannot be pledged as collateral, so investment is
capped at current resources `m`. When the cap is below the
unconstrained optimum the constrained optimum is the cap
itself, every feasible spending level does weakly worse,
and the profit loss against the unconstrained optimum is
exactly `investmentCost / 2 * (optimalInvestment - m) ^ 2`,
strictly positive. When the cap does not bind it costs
nothing. The constraint, not the return, is what binds. -/
theorem credit_constraint {e : HumanCapitalEconomy}
    (hc : 0 < e.investmentCost) {m : ℝ} :
    (m ≤ optimalInvestment e →
      constrainedInvestment e m = m ∧
      (∀ i : ℝ, i ≤ m →
        investmentProfit e i ≤ investmentProfit e m) ∧
      investmentProfit e (optimalInvestment e)
          - investmentProfit e m
        = e.investmentCost / 2
          * (optimalInvestment e - m) ^ 2) ∧
    (m < optimalInvestment e →
      0 < investmentProfit e (optimalInvestment e)
        - investmentProfit e m) ∧
    (optimalInvestment e ≤ m →
      constrainedInvestment e m = optimalInvestment e) := by
  have hc' : e.investmentCost ≠ 0 := hc.ne'
  have hgap : ∀ i : ℝ, investmentProfit e (optimalInvestment e)
        - investmentProfit e i
      = e.investmentCost / 2
        * (i - optimalInvestment e) ^ 2 := by
    intro i
    unfold investmentProfit optimalInvestment
    field_simp
    ring
  refine ⟨fun hm : m ≤ optimalInvestment e => ⟨by
    unfold constrainedInvestment
    exact min_eq_right hm, fun i : ℝ => fun hi : i ≤ m => by
    have h1 := hgap i
    have h2 := hgap m
    have hprod : 0 ≤ (m - i)
        * (2 * optimalInvestment e - i - m) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [h1, h2, hprod, hc], by
    have h := hgap m
    rw [h]
    ring_nf⟩, fun hm : m < optimalInvestment e => by
    have h := hgap m
    rw [h]
    have hsq : 0 < (m - optimalInvestment e) ^ 2 :=
      sq_pos_of_ne_zero (by linarith)
    exact mul_pos (by linarith) hsq, fun hm : optimalInvestment e ≤ m => by
    unfold constrainedInvestment
    exact min_eq_left hm⟩

#print axioms EndogenousHumanCapital.credit_constraint

/-- **Training is a threshold decision.** A programme
raising skill by `Δ` at the fixed training cost is weakly
worthwhile exactly when the skill gain clears
`fixedTrainingCost / (discount * wagePerSkill)`; the
threshold rises with the fixed cost. Small skill gains do
not cover fixed training costs: the extensive margin of
training is a threshold in the gain, not an assumption. -/
theorem training_threshold_iff {e : HumanCapitalEconomy}
    (hβ : 0 < e.discount) (hw : 0 < e.wagePerSkill) :
    (∀ Δ : ℝ, 0 ≤ trainingGain e Δ
      ↔ e.fixedTrainingCost
          / (e.discount * e.wagePerSkill) ≤ Δ) ∧
    (∀ f₁ : ℝ, ∀ f₂ : ℝ, f₁ ≤ f₂ →
      f₁ / (e.discount * e.wagePerSkill)
        ≤ f₂ / (e.discount * e.wagePerSkill)) := by
  have hpos : 0 < e.discount * e.wagePerSkill :=
    mul_pos hβ hw
  refine ⟨fun Δ : ℝ => by
    unfold trainingGain
    constructor
    · intro h
      rw [div_le_iff₀ hpos]
      nlinarith [h]
    · intro h
      have hmul : e.fixedTrainingCost
          ≤ Δ * (e.discount * e.wagePerSkill) :=
        (div_le_iff₀ hpos).mp h
      nlinarith [hmul], fun f₁ : ℝ => fun f₂ : ℝ =>
    fun h : f₁ ≤ f₂ =>
    (div_le_div_iff_of_pos_right hpos).mpr h⟩

#print axioms EndogenousHumanCapital.training_threshold_iff

/-- **Obsolescence is a capital loss on the worker's
stock, with a priced repair.** A technology change
destroying the fraction `φ` of skill leaves
`(1 - φ) * skill`, destroys exactly `φ * skill`, cuts
earnings by the same fraction, and restoring the pre-shock
stock requires recovery investment
`φ * skill / learningEfficiency`; any smaller investment
leaves skill strictly below its pre-shock level, and at
full obsolescence nothing survives. The loss falls on the
holder of the skill, as capital loss falls on the holder
of a machine. -/
theorem obsolescence_and_recovery
    {e : HumanCapitalEconomy} {φ : ℝ}
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (hh : 0 ≤ e.skill) (ha : 0 < e.learningEfficiency) :
    0 ≤ obsoleteSkill e φ ∧
    obsoleteSkill e φ ≤ e.skill ∧
    e.skill - obsoleteSkill e φ = φ * e.skill ∧
    earningsOf e (obsoleteSkill e φ)
      = (1 - φ) * earnings e ∧
    restoredSkill e φ (recoveryInvestment e φ) = e.skill ∧
    (∀ i : ℝ, i < recoveryInvestment e φ →
      restoredSkill e φ i < e.skill) ∧
    (φ = 1 → obsoleteSkill e φ = 0) := by
  have ha' : e.learningEfficiency ≠ 0 := ha.ne'
  refine ⟨by
    unfold obsoleteSkill
    exact mul_nonneg (by linarith) hh, by
    unfold obsoleteSkill
    nlinarith [mul_nonneg hφ0 hh], by
    unfold obsoleteSkill
    ring, by
    unfold earningsOf earnings obsoleteSkill
    unfold earningsOf
    ring, by
    unfold restoredSkill obsoleteSkill recoveryInvestment
    field_simp
    ring, fun i : ℝ => fun hi : i < recoveryInvestment e φ => by
    have hrec : restoredSkill e φ
        (recoveryInvestment e φ) = e.skill := by
      unfold restoredSkill obsoleteSkill recoveryInvestment
      field_simp
      ring
    have hlt : restoredSkill e φ i
        < restoredSkill e φ (recoveryInvestment e φ) := by
      unfold restoredSkill
      have hmul : e.learningEfficiency * i
          < e.learningEfficiency * recoveryInvestment e φ :=
        mul_lt_mul_of_pos_left hi ha
      linarith
    linarith [hrec, hlt], fun hφ : φ = 1 => by
    unfold obsoleteSkill
    rw [hφ]
    ring⟩

#print axioms EndogenousHumanCapital.obsolescence_and_recovery

/-- **The payback horizon.** A skill gain paying `annual`
per period against an upfront `cost` pays back exactly
when the remaining horizon clears `cost / annual`; below
that horizon the cumulative return is strictly short of
the cost, and doubling the horizon doubles the cumulative
return. The same investment that pays over a long working
life fails near its end: the return is real but the
horizon is too short to collect it. This is the scalar
form of the lifecycle margin. -/
theorem payback_horizon {cost : ℝ} {annual : ℝ}
    (hann : 0 < annual) :
    (∀ t : ℝ, cost ≤ cumulativeReturn t annual
      ↔ cost / annual ≤ t) ∧
    (∀ t : ℝ, t < cost / annual →
      cumulativeReturn t annual < cost) ∧
    (∀ t : ℝ, cumulativeReturn (2 * t) annual
      = 2 * cumulativeReturn t annual) := by
  refine ⟨fun t : ℝ => by
    unfold cumulativeReturn
    constructor
    · intro h
      rw [div_le_iff₀ hann]
      nlinarith [h]
    · intro h
      have hmul : cost ≤ t * annual :=
        (div_le_iff₀ hann).mp h
      linarith, fun t : ℝ => fun h : t < cost / annual => by
    unfold cumulativeReturn
    have hmul : t * annual < cost :=
      (lt_div_iff₀ hann).mp h
    linarith, fun t : ℝ => by
    unfold cumulativeReturn
    ring⟩

#print axioms EndogenousHumanCapital.payback_horizon

/-- **Incidence of skill returns: wages against
ownership.** A skill-driven revenue gain `ΔR` raises
household income (landed `AutomationOwnership.income`) by
a wage channel proportional to the household's wage share
and an ownership channel proportional to its ownership
share `θ h`. A wage-only household receives only the wage
channel: skill raises the revenue, but who receives the
gain is decided by shares, not by the skill that produced
it. -/
theorem return_incidence {e : HumanCapitalEconomy}
    {H : Type*} (wsh : H → ℝ) (θ : H → ℝ) (h : H)
    {R : ℝ} {ΔR : ℝ} :
    AutomationOwnership.income wsh θ (R + ΔR)
        e.wageShare h
      - AutomationOwnership.income wsh θ R e.wageShare h
      = e.wageShare * wsh h * ΔR
        + (1 - e.wageShare) * θ h * ΔR ∧
    (θ h = 0 →
      AutomationOwnership.income wsh θ (R + ΔR)
          e.wageShare h
        - AutomationOwnership.income wsh θ R e.wageShare h
        = e.wageShare * wsh h * ΔR) := by
  constructor
  · unfold AutomationOwnership.income
    ring
  · intro hθ
    unfold AutomationOwnership.income
    rw [hθ]
    ring

#print axioms EndogenousHumanCapital.return_incidence

/-- **NEGATIVE: positive education does not imply rising
skill.** Below the maintenance threshold, education time
is strictly positive, next skill is strictly below current
skill, and next earnings are strictly below current
earnings. Investment below the replacement rate is decline
at a slower speed, not growth: what matters is education
time against depreciation, not education time alone. -/
theorem depreciation_outruns_NEGATIVE
    {e : HumanCapitalEconomy} {ed : ℝ}
    (hh : 0 < e.skill) (hB : 0 < e.learningRate)
    (hw : 0 < e.wagePerSkill)
    (hed : 0 < ed) (hbelow : ed < maintenanceTime e) :
    0 < ed ∧
    nextSkill e ed < e.skill ∧
    earningsOf e (nextSkill e ed) < earnings e ∧
    ed < maintenanceTime e := by
  have hlt : e.learningRate * ed < e.depreciation := by
    unfold maintenanceTime at hbelow
    have h := (lt_div_iff₀ hB).mp hbelow
    nlinarith [h]
  have hskill : nextSkill e ed < e.skill := by
    have hdiff : nextSkill e ed - e.skill
        = (e.learningRate * ed - e.depreciation)
          * e.skill := by
      unfold nextSkill growthFactor
      ring
    have hneg : (e.learningRate * ed - e.depreciation)
        * e.skill < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hh
    linarith [hdiff, hneg]
  refine ⟨hed, hskill, by
    unfold earningsOf earnings
    exact mul_lt_mul_of_pos_left hskill hw, hbelow⟩

#print axioms EndogenousHumanCapital.depreciation_outruns_NEGATIVE

/-- **NEGATIVE: skill that only others are paid for is
skill nobody builds.** At full capture the private gross
return is zero, the private net return is exactly `-1` per
unit, the unconstrained private optimum is strictly
negative, and every positive investment strictly loses
money -- while the social net return is positive and the
socially optimal investment is strictly positive. Positive
social returns to education do not imply private investment
in it; who is paid for the skill decides whether it is
built. -/
theorem capture_NEGATIVE {e : HumanCapitalEconomy}
    (hτ : e.capture = 1)
    (hb : 1 < socialGrossReturn e)
    (hc : 0 < e.investmentCost) :
    privateGrossReturn e = 0 ∧
    privateNetReturn e = -1 ∧
    optimalInvestment e < 0 ∧
    (∀ i : ℝ, 0 < i → investmentProfit e i < 0) ∧
    0 < socialNetReturn e ∧
    0 < socialOptimalInvestment e := by
  have hpriv : privateGrossReturn e = 0 := by
    unfold privateGrossReturn
    rw [hτ]
    ring
  have hnet : privateNetReturn e = -1 := by
    unfold privateNetReturn
    rw [hpriv]
    ring
  refine ⟨hpriv, hnet, by
    unfold optimalInvestment
    rw [hnet]
    exact div_neg_of_neg_of_pos (by norm_num) hc,
    fun i : ℝ => fun hi : 0 < i => by
    unfold investmentProfit
    rw [hnet]
    nlinarith [mul_pos hc (sq_pos_of_pos hi), hi], by
    unfold socialNetReturn
    linarith, by
    unfold socialOptimalInvestment socialNetReturn
    exact div_pos (by linarith) hc⟩

#print axioms EndogenousHumanCapital.capture_NEGATIVE

/-- **NEGATIVE: human-capital investment does not raise
ownership.** A household with ownership share zero
receives zero ownership income before and after a
skill-driven revenue gain, its ownership share is
unchanged at zero, and its entire income gain is the wage
channel -- strictly less than the revenue gain itself when
the wage channel captures only part of it. Becoming more
productive is not becoming an owner: skill accumulation
and ownership accumulation are separate processes, and
the first does not perform the second. -/
theorem ownership_unchanged_NEGATIVE
    {e : HumanCapitalEconomy}
    {H : Type*} (wsh : H → ℝ) (θ : H → ℝ) (h : H)
    {R : ℝ} {ΔR : ℝ}
    (hθ : θ h = 0) (hΔ : 0 < ΔR)
    (hchan : e.wageShare * wsh h < 1) :
    (1 - e.wageShare) * θ h * R = 0 ∧
    (1 - e.wageShare) * θ h * (R + ΔR) = 0 ∧
    θ h = 0 ∧
    AutomationOwnership.income wsh θ (R + ΔR)
        e.wageShare h
      - AutomationOwnership.income wsh θ R e.wageShare h
      = e.wageShare * wsh h * ΔR ∧
    AutomationOwnership.income wsh θ (R + ΔR)
        e.wageShare h
      - AutomationOwnership.income wsh θ R e.wageShare h
      < ΔR := by
  have hgain : AutomationOwnership.income wsh θ (R + ΔR)
        e.wageShare h
      - AutomationOwnership.income wsh θ R e.wageShare h
      = e.wageShare * wsh h * ΔR := by
    unfold AutomationOwnership.income
    rw [hθ]
    ring
  refine ⟨by rw [hθ]; ring, by rw [hθ]; ring, hθ, hgain, by
    rw [hgain]
    nlinarith [mul_lt_mul_of_pos_right hchan hΔ]⟩

#print axioms EndogenousHumanCapital.ownership_unchanged_NEGATIVE

/-- **The cited legs, whole.** Landed balanced growth:
the technology path multiplies by `1 + g` each period,
stays positive, and starts at one -- the path form the
derived skill path takes. Landed automation incidence:
household incomes sum to revenue at every wage share, an
assetless household receives only its wage channel, and as
the labour share vanishes income converges to the ownership
share of revenue. Landed production in effective labour:
output at capital `k * L` and labour `L` is `L` times
output per unit of labour at ratio `k`, and is paid out
exactly as capital income plus wages -- skill enters
production as effective labour `L`, and its return is the
wage leg of that exhaustion. Landed wage exhaustion:
capital income plus the wage is all of output, and the
wage is positive. These are cited as proved in their
stages. -/
theorem cited_human_capital_legs :
    (∀ g : ℝ, ∀ t : ℕ, 0 < 1 + g →
      BalancedGrowthPath.tech g (t + 1)
          = BalancedGrowthPath.tech g t * (1 + g) ∧
      0 < BalancedGrowthPath.tech g t ∧
      BalancedGrowthPath.tech g 0 = 1) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (lam : ℝ),
      (∑ h : H, wsh h = 1) → (∑ h : H, θ h = 1) →
      (∑ h : H, AutomationOwnership.income wsh θ R lam h)
          = R ∧
      ∀ h : H, θ h = 0 →
        AutomationOwnership.income wsh θ R lam h
          = lam * wsh h * R) ∧
    (∀ {H : Type*} [Fintype H] (wsh : H → ℝ) (θ : H → ℝ)
        (R : ℝ) (h : H),
      Filter.Tendsto
        (fun lam : ℝ =>
          AutomationOwnership.income wsh θ R lam h)
        (nhds 0) (nhds (θ h * R))) ∧
    (∀ α : ℝ, ∀ A : ℝ, ∀ k : ℝ, ∀ L : ℝ,
      0 < k → 0 < L →
      LabourCapitalCRS.out α A (k * L) L
          = L * (A * k ^ α) ∧
      LabourCapitalCRS.out α A (k * L) L
        = ModifiedGoldenRule.mpk α A k * (k * L)
          + WageGrant.wage α A k * L) ∧
    (∀ α : ℝ, ∀ A : ℝ, ∀ K : ℝ, 0 < K →
      ModifiedGoldenRule.mpk α A K * K
          + WageGrant.wage α A K = A * K ^ α ∧
      (α < 1 → 0 < A → 0 < WageGrant.wage α A K)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g t hg
    exact ⟨BalancedGrowthPath.tech_succ g t,
      BalancedGrowthPath.tech_pos hg t,
      BalancedGrowthPath.tech_zero g⟩
  · intro H _ wsh θ R lam hw hθ
    exact ⟨AutomationOwnership.income_total wsh θ R lam hw hθ,
      fun h : H => fun h0 : θ h = 0 =>
        AutomationOwnership.assetless_income wsh θ R lam h h0⟩
  · intro H _ wsh θ R h
    exact AutomationOwnership.income_tendsto wsh θ R h
  · intro α A k L hk hL
    exact ⟨LabourCapitalCRS.scale α A k L hk hL,
      LabourCapitalCRS.exhaust α A k L hk hL⟩
  · intro α A K hK
    exact ⟨WageGrant.euler_exhaust α A K hK,
      fun hα : α < 1 => fun hA : 0 < A =>
        WageGrant.wage_pos α A K hα hA hK⟩

#print axioms EndogenousHumanCapital.cited_human_capital_legs

/-- The witness economy: skill `4`, learning rate `1 / 2`,
depreciation `1 / 10`, wage per skill `3`, discount
`4 / 5`, learning efficiency `1 / 2`, investment-cost
curvature `2`, capture `1 / 10`, fixed training cost
`6 / 5`, wage share `3 / 5`. -/
noncomputable def witnessEconomy : HumanCapitalEconomy where
  skill := 4
  learningRate := 1 / 2
  depreciation := 1 / 10
  wagePerSkill := 3
  discount := 4 / 5
  learningEfficiency := 1 / 2
  investmentCost := 2
  capture := 1 / 10
  fixedTrainingCost := 6 / 5
  wageShare := 3 / 5

#print axioms EndogenousHumanCapital.witnessEconomy

/-- The full-capture witness economy: the witness economy
with capture `1`, for the capture NEGATIVE at numbers. -/
noncomputable def witnessCaptureEconomy : HumanCapitalEconomy where
  skill := 4
  learningRate := 1 / 2
  depreciation := 1 / 10
  wagePerSkill := 3
  discount := 4 / 5
  learningEfficiency := 1 / 2
  investmentCost := 2
  capture := 1
  fixedTrainingCost := 6 / 5
  wageShare := 3 / 5

#print axioms EndogenousHumanCapital.witnessCaptureEconomy

/-- **Non-vacuity witness.** Every headline quantity at the
witness numbers: maintenance time `1 / 5`; education time
`3 / 10` growing skill `4` to `21 / 5` and earnings `12` to
`63 / 5`, with earnings while training `42 / 5` and the
skill path reaching `441 / 100` after two periods;
education time `1 / 10` letting skill fall to `19 / 5`
despite positive education; skill premium over skill `2`
of `6` at earnings ratio `2`; social gross return `6 / 5`
against private `27 / 25`, optimal investment `1 / 25`
against social optimum `1 / 10`, maximised investment
profit `1 / 625`; a credit cap of `1 / 50` binding with
constrained profit `3 / 2500`, exactly `1 / 2500` below
the unconstrained optimum; training threshold skill gain
`1 / 2` with a unit gain worth `6 / 5` net; a quarter of
skill obsoleted cutting skill to `3` and earnings to `9`,
restored by recovery investment `2`; payback of cost `3`
at annual return `3 / 2` exactly at horizon `2` and short
at horizon `1`; and full capture driving the private net
return to `-1` and the private optimum to `-1 / 2` while
the social optimum stays `1 / 10`. -/
theorem witness_concrete :
    maintenanceTime witnessEconomy = 1 / 5 ∧
    growthFactor witnessEconomy (3 / 10) = 21 / 20 ∧
    nextSkill witnessEconomy (3 / 10) = 21 / 5 ∧
    earnings witnessEconomy = 12 ∧
    earningsOf witnessEconomy
        (nextSkill witnessEconomy (3 / 10)) = 63 / 5 ∧
    earningsWhileTraining witnessEconomy (3 / 10) = 42 / 5 ∧
    skillPath witnessEconomy (3 / 10) 2 = 441 / 100 ∧
    skillPath witnessEconomy (1 / 5) 3 = 4 ∧
    nextSkill witnessEconomy (1 / 10) = 19 / 5 ∧
    nextSkill witnessEconomy (1 / 10)
      < witnessEconomy.skill ∧
    earningsOf witnessEconomy 4
      - earningsOf witnessEconomy 2 = 6 ∧
    earningsOf witnessEconomy 4
      / earningsOf witnessEconomy 2 = 2 ∧
    socialGrossReturn witnessEconomy = 6 / 5 ∧
    privateGrossReturn witnessEconomy = 27 / 25 ∧
    privateNetReturn witnessEconomy = 2 / 25 ∧
    optimalInvestment witnessEconomy = 1 / 25 ∧
    socialOptimalInvestment witnessEconomy = 1 / 10 ∧
    optimalInvestment witnessEconomy
      < socialOptimalInvestment witnessEconomy ∧
    investmentProfit witnessEconomy
        (optimalInvestment witnessEconomy) = 1 / 625 ∧
    constrainedInvestment witnessEconomy (1 / 50)
      = 1 / 50 ∧
    investmentProfit witnessEconomy (1 / 50) = 3 / 2500 ∧
    investmentProfit witnessEconomy
          (optimalInvestment witnessEconomy)
        - investmentProfit witnessEconomy (1 / 50)
      = 1 / 2500 ∧
    witnessEconomy.fixedTrainingCost
        / (witnessEconomy.discount
          * witnessEconomy.wagePerSkill) = 1 / 2 ∧
    trainingGain witnessEconomy 1 = 6 / 5 ∧
    obsoleteSkill witnessEconomy (1 / 4) = 3 ∧
    earningsOf witnessEconomy
        (obsoleteSkill witnessEconomy (1 / 4)) = 9 ∧
    recoveryInvestment witnessEconomy (1 / 4) = 2 ∧
    restoredSkill witnessEconomy (1 / 4) 2 = 4 ∧
    cumulativeReturn 2 (3 / 2) = 3 ∧
    cumulativeReturn 1 (3 / 2) < 3 ∧
    privateNetReturn witnessCaptureEconomy = -1 ∧
    optimalInvestment witnessCaptureEconomy = -1 / 2 ∧
    socialOptimalInvestment witnessCaptureEconomy
      = 1 / 10 ∧
    investmentProfit witnessCaptureEconomy (1 / 10)
      = -11 / 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [witnessEconomy, witnessCaptureEconomy,
      maintenanceTime, growthFactor, nextSkill, earnings,
      earningsOf, earningsWhileTraining, skillPath,
      BalancedGrowthPath.tech, socialGrossReturn,
      privateGrossReturn, privateNetReturn,
      socialNetReturn, optimalInvestment,
      socialOptimalInvestment, investmentProfit,
      constrainedInvestment, trainingGain, obsoleteSkill,
      restoredSkill, recoveryInvestment, cumulativeReturn]

#print axioms EndogenousHumanCapital.witness_concrete

/-- **Headline.** This joins the main human capital legs.
Investment optimum, capture wedge, skill path and the wage
link hold together.
PARTIAL. OPEN derivation: education time chosen against
production labour in general equilibrium. -/
theorem human_capital_headline {e : HumanCapitalEconomy}
    (hc : 0 < e.investmentCost) (hτ0 : 0 < e.capture)
    (hτ1 : e.capture < 1) (hb : 0 < socialGrossReturn e)
    (hh : 0 < e.skill) (hB : 0 < e.learningRate)
    (hw : 0 < e.wagePerSkill) :
    optimalInvestment e < socialOptimalInvestment e ∧
    (∀ i : ℝ, investmentProfit e i
      ≤ investmentProfit e (optimalInvestment e)) ∧
    (∀ t : ℕ, skillPath e (maintenanceTime e) t = e.skill) ∧
    (∀ x : ℝ, ∀ y : ℝ, x < y →
      earningsOf e x < earningsOf e y) :=
  ⟨(capture_wedge (e := e) hτ0 hτ1 hb hc).2,
    (investment_optimum (e := e) hc).1,
    (skill_path (e := e) hh hB).2.2.1,
    (wage_productivity_link (e := e) hw).2.2.2.2.2⟩

#print axioms EndogenousHumanCapital.human_capital_headline

/-- **Headline witness.** The witness economy satisfies every
headline hypothesis. -/
theorem headline_witness :
    optimalInvestment witnessEconomy
        < socialOptimalInvestment witnessEconomy ∧
    (∀ t : ℕ, skillPath witnessEconomy
      (maintenanceTime witnessEconomy) t
        = witnessEconomy.skill) :=
  let h := human_capital_headline (e := witnessEconomy)
    (by norm_num [witnessEconomy])
    (by norm_num [witnessEconomy])
    (by norm_num [witnessEconomy])
    (by norm_num [socialGrossReturn, witnessEconomy])
    (by norm_num [witnessEconomy])
    (by norm_num [witnessEconomy])
    (by norm_num [witnessEconomy])
  ⟨h.1, h.2.2.1⟩

#print axioms EndogenousHumanCapital.headline_witness

/-- **NEGATIVE.** Drop `0 < capture`. With negative capture
private investment exceeds the social optimum. -/
theorem headline_NEGATIVE :
    ¬ optimalInvestment { witnessEconomy with capture := -1 / 10 }
      < socialOptimalInvestment
          { witnessEconomy with capture := -1 / 10 } := by
  norm_num [optimalInvestment, socialOptimalInvestment,
    privateNetReturn, privateGrossReturn, socialGrossReturn,
    socialNetReturn, witnessEconomy]

#print axioms EndogenousHumanCapital.headline_NEGATIVE

end EndogenousHumanCapital
