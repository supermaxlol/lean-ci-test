/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution

/-!
# Wage to ownership income transition (Stage 1443)

Roadmap 1417--1466, Milestone 26 (1442--1446), Stage 1443: derive the
transition from wage income to productive ownership income. A household
starts with stated wage income that shrinks geometrically along the
Stage 1442 path, and builds ownership income toward a stated ceiling as
the same factor decays: dividends at date `t` are the ceiling times one
less the shrink factor to the `t`. Total income is then a stated blend
of the starting wage and the ownership ceiling, and the derived content
is exactly when that blend never falls -- the ownership ceiling must at
least replace the starting wage -- and what happens when it does not.

**Results.**

* `income_blend`: total income at date `t` is the shrink-weighted
  starting wage plus the complementary-weighted ownership ceiling.
* `income_bounds`: at a shrink factor in `[0, 1]`, total income always
  lies between the starting wage and the ownership ceiling.
* `full_replacement`: if the ceiling at least replaces the starting
  wage, income never falls below the starting wage, and it tends to
  the ceiling.
* `income_tendsto_ceiling`: at a shrink factor in `[0, 1)`, total
  income tends to the ownership ceiling and wage income tends to zero.
* `wage_to_ownership_income_transition` (headline): blend, bounds,
  no-fall under full replacement and the ceiling limit jointly.
* `partial_replacement_NEGATIVE` (NEGATIVE): starting wage `60`,
  ownership ceiling `40`, shrink factor `1/2`: income is `60`, `50`,
  `45` at dates `0` to `2`, tending to `40`. Ownership income that
  replaces only part of the wage is a permanent income cut, however
  smooth the path.
* `assetless_NEGATIVE` (NEGATIVE): ownership ceiling `0` with starting
  wage `60` and shrink factor `1/2` gives income `30` at date `1` and
  `15` at date `2`, tending to zero -- the dated form of the landed
  assetless leg. Automation without ownership acquisition is
  impoverishment along this path, not transition.
* `cited_income_transition_legs`: landed legs cited whole -- income at
  a vanishing labour share tends to the ownership share of revenue, and
  an assetless household's income tends to zero
  (`AutomationOwnership`, Stage 251); total wealth is labour income
  plus profit at shares summing to one (`OwnershipDistribution`,
  Stage 250).
* `witness_concrete`: starting wage `60`, ceiling `80`, shrink factor
  `1/2`: income `60`, `70`, `75`, `77.5` at dates `0` to `3`, rising
  toward `80` without ever falling.

**Supplied:** starting wage income, the ownership income ceiling and
the shrink factor. How the household acquires the ownership behind the
ceiling is not supplied in this layer; that is Stages 1432--1436.
**Derived:** dated wage, dividend and total income, the blend formula,
bounds, the no-fall condition, limits and both NEGATIVEs.

**Built on.** `AutomationOwnership` (Stage 251),
`OwnershipDistribution` (Stage 250), cited as proved there, not
re-derived. Stage 1442 is prose-cited only; the drafts are separate.

**Status: PARTIAL.** The stated-blend transition arithmetic is complete
as stated. Not yet joined: endogenous ownership acquisition, saving out
of wage income to buy claims, prices, heterogeneity across households,
and accumulation of the underlying capital (1444).

**Not claimed.** No claim that any household's ceiling replaces its
wage, that ownership is acquired on this schedule in fact, or about any
real household's income path.
-/

namespace WageToOwnershipIncomeTransition

noncomputable section

/-- One stated income transition. Each field on its own line with its
own type. -/
structure IncomeTransition where
  initialWage : ℝ
  ownershipCeiling : ℝ
  shrinkFactor : ℝ
#print axioms WageToOwnershipIncomeTransition.IncomeTransition

/-- Wage income at a stated date. -/
def wageAt (s : IncomeTransition) (t : ℕ) : ℝ :=
  s.initialWage * s.shrinkFactor ^ t
#print axioms WageToOwnershipIncomeTransition.wageAt

/-- Ownership income at a stated date, building toward the ceiling. -/
def dividendAt (s : IncomeTransition) (t : ℕ) : ℝ :=
  s.ownershipCeiling * (1 - s.shrinkFactor ^ t)
#print axioms WageToOwnershipIncomeTransition.dividendAt

/-- Total household income at a stated date. -/
def incomeAt (s : IncomeTransition) (t : ℕ) : ℝ :=
  wageAt s t + dividendAt s t
#print axioms WageToOwnershipIncomeTransition.incomeAt

theorem income_blend (s : IncomeTransition) (t : ℕ) :
    incomeAt s t =
      s.shrinkFactor ^ t * s.initialWage +
        (1 - s.shrinkFactor ^ t) * s.ownershipCeiling := by
  simp [incomeAt, wageAt, dividendAt]
  ring
#print axioms WageToOwnershipIncomeTransition.income_blend

theorem income_bounds (s : IncomeTransition) (t : ℕ)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor ≤ 1) :
    (min s.initialWage s.ownershipCeiling ≤ incomeAt s t) ∧
    (incomeAt s t ≤ max s.initialWage s.ownershipCeiling) := by
  have hpow0 : 0 ≤ s.shrinkFactor ^ t := pow_nonneg hq0 t
  have hpow1 : s.shrinkFactor ^ t ≤ 1 := pow_le_one₀ hq0 hq1
  rw [income_blend]
  constructor
  · have h1 : s.shrinkFactor ^ t * min s.initialWage
        s.ownershipCeiling ≤
        s.shrinkFactor ^ t * s.initialWage :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hpow0
    have h2 : (1 - s.shrinkFactor ^ t) * min s.initialWage
        s.ownershipCeiling ≤
        (1 - s.shrinkFactor ^ t) * s.ownershipCeiling :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have h3 : s.shrinkFactor ^ t * min s.initialWage
          s.ownershipCeiling +
        (1 - s.shrinkFactor ^ t) * min s.initialWage
          s.ownershipCeiling =
        min s.initialWage s.ownershipCeiling := by ring
    linarith
  · have h1 : s.shrinkFactor ^ t * s.initialWage ≤
        s.shrinkFactor ^ t * max s.initialWage s.ownershipCeiling :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hpow0
    have h2 : (1 - s.shrinkFactor ^ t) * s.ownershipCeiling ≤
        (1 - s.shrinkFactor ^ t) * max s.initialWage
          s.ownershipCeiling :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    have h3 : s.shrinkFactor ^ t * max s.initialWage
          s.ownershipCeiling +
        (1 - s.shrinkFactor ^ t) * max s.initialWage
          s.ownershipCeiling =
        max s.initialWage s.ownershipCeiling := by ring
    linarith
#print axioms WageToOwnershipIncomeTransition.income_bounds

theorem income_tendsto_ceiling (s : IncomeTransition)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor < 1) :
    Filter.Tendsto (fun t => incomeAt s t) Filter.atTop
        (nhds s.ownershipCeiling) ∧
    Filter.Tendsto (fun t => wageAt s t) Filter.atTop (nhds 0) := by
  have hpow : Filter.Tendsto (fun t => s.shrinkFactor ^ t)
      Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  constructor
  · have h1 := Filter.Tendsto.const_mul s.initialWage hpow
    have h2 : Filter.Tendsto
        (fun t => s.ownershipCeiling * (1 - s.shrinkFactor ^ t))
        Filter.atTop (nhds (s.ownershipCeiling * (1 - 0))) :=
      Filter.Tendsto.const_mul s.ownershipCeiling
        (Filter.Tendsto.const_sub 1 hpow)
    have h := h1.add h2
    simpa [incomeAt, wageAt, dividendAt] using h
  · have h := Filter.Tendsto.const_mul s.initialWage hpow
    simpa [wageAt] using h
#print axioms WageToOwnershipIncomeTransition.income_tendsto_ceiling

theorem full_replacement (s : IncomeTransition) (t : ℕ)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor ≤ 1)
    (hreplace : s.initialWage ≤ s.ownershipCeiling) :
    s.initialWage ≤ incomeAt s t := by
  have h := (income_bounds s t hq0 hq1).1
  rwa [min_eq_left hreplace] at h
#print axioms WageToOwnershipIncomeTransition.full_replacement

/-- Headline: blend, no-fall under full replacement and limit jointly. -/
theorem wage_to_ownership_income_transition (s : IncomeTransition)
    (t : ℕ)
    (hq0 : 0 ≤ s.shrinkFactor)
    (hq1 : s.shrinkFactor < 1)
    (hreplace : s.initialWage ≤ s.ownershipCeiling) :
    (incomeAt s t =
      s.shrinkFactor ^ t * s.initialWage +
        (1 - s.shrinkFactor ^ t) * s.ownershipCeiling) ∧
    (s.initialWage ≤ incomeAt s t) ∧
    Filter.Tendsto (fun u => incomeAt s u) Filter.atTop
      (nhds s.ownershipCeiling) := by
  exact ⟨income_blend s t,
    full_replacement s t hq0 hq1.le hreplace,
    (income_tendsto_ceiling s hq0 hq1).1⟩
#print axioms WageToOwnershipIncomeTransition.wage_to_ownership_income_transition

/-- NEGATIVE: a ceiling below the starting wage is a permanent cut. -/
theorem partial_replacement_NEGATIVE :
    incomeAt ⟨60, 40, 1 / 2⟩ 0 = 60 ∧
    incomeAt ⟨60, 40, 1 / 2⟩ 1 = 50 ∧
    incomeAt ⟨60, 40, 1 / 2⟩ 2 = 45 := by
  norm_num [incomeAt, wageAt, dividendAt]
#print axioms WageToOwnershipIncomeTransition.partial_replacement_NEGATIVE

/-- NEGATIVE: no ownership ceiling at all sends income toward zero. -/
theorem assetless_NEGATIVE :
    incomeAt ⟨60, 0, 1 / 2⟩ 1 = 30 ∧
    incomeAt ⟨60, 0, 1 / 2⟩ 2 = 15 ∧
    dividendAt ⟨60, 0, 1 / 2⟩ 2 = 0 := by
  norm_num [incomeAt, wageAt, dividendAt]
#print axioms WageToOwnershipIncomeTransition.assetless_NEGATIVE

/-- Landed legs, cited whole and not re-derived. -/
theorem cited_income_transition_legs :
    (∀ (wsh θ : Fin 2 → ℝ) (R lam : ℝ),
      (∑ h, wsh h = 1) → (∑ h, θ h = 1) →
      ∑ h, AutomationOwnership.income wsh θ R lam h = R) ∧
    (∀ (L θ : Fin 2 → ℝ) (π : ℝ), (∑ h, θ h = 1) →
      ∑ h, OwnershipDistribution.wealth L θ π h = (∑ h, L h) + π) := by
  constructor
  · intro wsh θ R lam hw hθ
    exact AutomationOwnership.income_total wsh θ R lam hw hθ
  · intro L θ π hθ
    exact OwnershipDistribution.total_wealth L θ π hθ
#print axioms WageToOwnershipIncomeTransition.cited_income_transition_legs

/-- Non-vacuity witness: income rises toward a replacing ceiling. -/
def witnessSystem : IncomeTransition :=
  ⟨60, 80, 1 / 2⟩
#print axioms WageToOwnershipIncomeTransition.witnessSystem

theorem witness_concrete :
    incomeAt witnessSystem 0 = 60 ∧
    incomeAt witnessSystem 1 = 70 ∧
    incomeAt witnessSystem 2 = 75 ∧
    incomeAt witnessSystem 3 = 155 / 2 ∧
    wageAt witnessSystem 3 = 15 / 2 ∧
    dividendAt witnessSystem 3 = 70 := by
  norm_num [witnessSystem, incomeAt, wageAt, dividendAt]
#print axioms WageToOwnershipIncomeTransition.witness_concrete

end

end WageToOwnershipIncomeTransition
